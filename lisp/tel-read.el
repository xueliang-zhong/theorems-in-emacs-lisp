;;; tel-read.el --- From a source file to a Lean file -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Reads a source file without evaluating it, and turns its tel forms
;; into Lean source plus a map from Lean lines to Elisp positions.

;;; Code:

(require 'tel-proof)
(require 'tel-assign)

;;;; Reading a file

(cl-defstruct tel-item
  kind                                  ; theorem, declare, type or lean
  name                                  ; bare symbol
  form                                  ; bare top-level form
  pos lean-name
  head                                  ; Lean text before the proof
  proof                                 ; theorem: lines, see tel-proof.el
  text                                  ; lean: the string
  text-pos                              ; lean: position of its opening quote
  sides
  function                              ; for declare: a `tel-function'
  definition                            ; for declare: (ARGLIST BODY), bare
  definition-pos
  termination                           ; proof lines or nil
  calls                                 ; declared functions it uses
  group                                 ; mutually recursive items, or nil
  using                                 ; for declare: Lean lines from :using
  using-facts                           ; for declare: source forms from :using
  parameters)                           ; for declare: Lean names of arguments

(cl-defstruct tel-program
  file buffer items errors warnings
  types)                                ; the value of `tel--named-types'

(defun tel--line-col (program pos)
  "Return (LINE . COLUMN) of POS in PROGRAM, both counted from 1."
  (with-current-buffer (tel-program-buffer program)
    (save-excursion
      (goto-char (min (max pos (point-min)) (point-max)))
      (cons (line-number-at-pos) (1+ (- (point) (line-beginning-position)))))))

(defun tel--read-forms ()
  "Return the forms of the current buffer as (POS . FORM), with positions."
  (let (forms pos)
    (goto-char (point-min))
    (condition-case err
        (while (progn (forward-comment (point-max)) (setq pos (point)) (not (eobp)))
          (push (cons pos (read-positioning-symbols (current-buffer))) forms))
      ((invalid-read-syntax end-of-file scan-error)
       (signal 'tel-untranslatable
               (list (format "cannot read this form: %s" (error-message-string err))
                     pos))))
    (nreverse forms)))
(defun tel--define-name (symbol form)
  "Reserve the Lean name of SYMBOL for FORM and return it."
  (let ((name (tel-lean-name symbol)))
    (when (member name tel--global-names)
      (tel--fail form "%s becomes the Lean name %s, which is already used"
                 (tel--show symbol) name))
    (push name tel--global-names)
    name))

(defun tel--theorem (form pos)
  "Translate the tel-theorem FORM at POS to an item."
  (tel--proper-list form)
  (unless (and (>= (length form) 5) (symbolp (nth 1 form)) (nth 1 form))
    (tel--fail form "expected (tel-theorem NAME ARGS :prop STATEMENT :by PROOF)"))
  (let* ((tel--in-statement t) (tel--sides nil)
         (symbol (bare-symbol (nth 1 form)))
         (options (tel--options form (nthcdr 3 form)
                                '(:prop :by :by-lean :types) '(:by)))
         (tel--named-types tel--named-types)
         (params (tel--declare-params (cddr (assq :types options))))
         (prop (or (assq :prop options)
                   (tel--fail form "the statement is missing: add :prop")))
         (by (cdr (assq :by options)))
         (by-lean (cdr (assq :by-lean options)))
         (name (tel--define-name (nth 1 form) form))
         (env (tel--bind-args (nth 2 form) nil t))
         (binders (append (tel--param-binders (mapcar #'tel--lean-type params)) (cdr env)))
         (tel--context (list (tel--binder-context binders)))
         (statement (tel--prop (cddr prop) (car env))))
    (when (and by by-lean)
      (tel--fail (car by-lean) "give either :by or :by-lean, not both"))
    (when (stringp (cdr by))
      (tel--fail (car by) ":by takes tactic forms; Lean text goes in :by-lean"))
    (when (and by-lean (not (stringp (cdr by-lean))))
      (tel--fail (car by-lean) ":by-lean needs a string of Lean tactics"))
    (prog1
        (make-tel-item
         :kind 'theorem :name symbol :form (tel--bare form)
         :pos pos :lean-name name
         :head (format "theorem %s%s :\n    %s := by" name
                       (mapconcat (lambda (b) (concat " " b)) binders "")
                       (tel--at statement 0))
         :proof (cond (by (setq tel--current-statement (cddr prop))
                          (tel--proof (cdr by) (car env) (car by)))
                      (by-lean (tel--lean-lines (cdr by-lean) (car by-lean) 2)))
         :sides (reverse tel--sides))
      ;; Later proofs can use it; its own proof cannot.
      (push (cons symbol (cons name (unless params (nreverse (mapcar #'cadr (car env))))))
            tel--theorem-facts))))

(defvar tel--loop-bodies nil
  "Alist of (NAME POS . DEFUN) for functions whose named-let loops became
functions of their own; DEFUN is the defun that calls them instead.")

(defun tel--find-defun (name forms where &optional original)
  "Return (POS ARGLIST . BODY-FORM) for the defun of NAME in FORMS.
Blame WHERE on failure.  Unless ORIGINAL, a defun with named-let loops
comes as `tel--expand-loops' left it."
  (let ((found (if-let* (((not original))
                         (rewritten (cdr (assq name tel--loop-bodies))))
                   (list rewritten)
                 (cl-loop for (pos . form) in forms
                        when (and (eq (car-safe form) 'defun)
                                  (symbolp (car-safe (cdr form)))
                                  (eq (bare-symbol (cadr form)) name))
                        collect (cons pos form)))))
    (unless (= (length found) 1 (cl-count name tel--file-functions))
      (tel--fail where (if found "%s is defined more than once"
                         "no defun of %s in this file")
                 name))
    (pcase-let ((`(,pos ,_ ,_ ,arglist . ,body) (car found)))
      (when (and (stringp (car body)) (cdr body)) (pop body))
      (while (memq (car-safe (car body)) '(declare interactive)) (pop body))
      ;; Several forms are statements, which only the defun as written,
      ;; run in Emacs, keeps.
      (unless (if original body (= (length body) 1))
        (tel--fail (cdar found) "the body of %s must be a single expression" name))
      (cons pos (cons arglist (if (cdr body) `(progn ,@body) (car body)))))))

(defconst tel--decreasing-tactic
  "first
      | omega
      | exact Nat.mod_lt _ (by omega)
      | exact Nat.div_lt_self (by omega) (by omega)
      | grind [List.length_eq_zero_iff]
      | decreasing_tactic"
  "Lean text that proves that a recursive call is smaller.")

(defun tel--defun-ftypes (name forms)
  "Return the inline ftype declarations of the defun of NAME in FORMS."
  (let ((found (cl-loop for (_ . form) in forms
                        when (and (eq (car-safe form) 'defun)
                                  (symbolp (car-safe (cdr form)))
                                  (eq (bare-symbol (cadr form)) name))
                        return form)))
    (when found
      (let ((body (cdddr found)))
        (when (and (stringp (car body)) (cdr body)) (pop body))
        (cl-loop for clause in body
                 while (let ((head (car-safe clause)))
                         (and (symbolp head)
                              (memq (bare-symbol head) '(declare interactive))))
                 when (and (symbolp (car-safe clause))
                           (eq (bare-symbol (car-safe clause)) 'declare))
                 append (cl-loop for spec in (cdr clause)
                                 when (and (proper-list-p spec)
                                           (symbolp (car-safe spec))
                                           (eq (bare-symbol (car-safe spec)) 'ftype))
                                 collect spec))))))

(defun tel--using-lines (facts)
  "Return Lean lines that put FACT texts in a proof's context."
  (mapcar (lambda (f) (concat "have := " f)) facts))
(tel-declare tel--using-lines ((facts (list string))) :returns (list string))

(tel-theorem using-lines-example ()
  :prop (equal (tel--using-lines (list "foo")) (list "have := foo"))
  :by (simp tel--using-lines))

(tel-theorem using-lines-empty ()
  :prop (null (tel--using-lines nil))
  :by (simp tel--using-lines))

(defun tel--signature (form pos forms)
  "Read the types in the tel-declare FORM at POS; its defun is among FORMS.
Make the function known, and return a function of no arguments that
translates its body to an item.  Mutually recursive functions need all
their types before any of their bodies."
  (tel--proper-list form)
  (unless (and (>= (length form) 5) (symbolp (nth 1 form)) (nth 1 form))
    (tel--fail form "expected (tel-declare NAME ARGS :returns TYPE [:types (A...)] [:requires P] \
[:termination-by T] [:using (FACT...)])"))
  (let* ((name (bare-symbol (nth 1 form)))
         (tel--sides nil)
         (options (tel--options form (nthcdr 3 form)
                                '(:returns :requires :termination-by :using :types)))
         (returns (assq :returns options))
         (tel--named-types tel--named-types)
         (type-params (tel--declare-params (cddr (assq :types options))))
         (named-types tel--named-types)
         (requires (cddr (assq :requires options)))
         (decreasing (cddr (assq :termination-by options)))
         (helping (assq :using options))
         (definition (tel--find-defun name forms form))
         (original (tel--find-defun name forms form t))
         (ftypes (tel--defun-ftypes name forms)))
    (unless returns
      (tel--fail form "expected (tel-declare NAME ARGS :returns TYPE [:types (A...)] [:requires P] \
[:termination-by T] [:using (FACT...)])"))
    (when (or (memq name tel--operators) (tel--struct-function name))
      (tel--fail form "%s is built in" name))
    (pcase-let* ((`(,def-pos ,arglist . ,body) definition)
                 (type (tel--parse-type (cddr returns)))
                 (lean-name (tel--define-name (nth 1 form) form))
                 (`(,env . ,value-binders) (tel--bind-args (nth 2 form) nil nil))
                 (binders (append (tel--param-binders (mapcar #'tel--lean-type type-params)) value-binders))
                 (params (reverse env)))
      (unless (equal (tel--bare arglist) (mapcar #'car params))
        (tel--fail (nth 2 form) "the arguments differ from the defun: %s"
                   (tel--show arglist)))
      (unless (= (length params) (length (delete-dups (mapcar #'car params))))
        (tel--fail (nth 2 form) "an argument name is repeated"))
      (dolist (ftype ftypes)
        (tel--check-ftype name ftype (mapcar #'cadr params) type form))
      (let* ((tel--context (list (tel--binder-context binders)))
             (tel--context (if requires
                               (cons (tel--hyp (let ((tel--in-requires t)) (tel--prop requires env)))
                                     tel--context)
                             tel--context))
             (context tel--context)
             (sides tel--sides)
             (fn (make-tel-function
                  :name name :lean-name lean-name :type type :requires requires
                  :types type-params :group (list name)
                  :args (mapcar (lambda (p) (cons (car p) (cadr p))) params))))
        (push (cons name fn) tel--functions)
        (lambda ()
          (let* ((tel--form-pos pos) (tel--named-types named-types)
                 (tel--context context) (tel--sides sides) (tel--calls nil)
                 (term (tel--term body env type))
                 (recursive (cl-some (lambda (f) (memq f tel--calls)) (tel-function-group fn)))
                 (measure (and decreasing (tel--term decreasing env 'nat)))
                 (simp (and (not recursive)
                            (tel--selector-simp-line definition fn lean-name params))))
            (setf (tel-function-recursive fn) (and recursive t))
            (when (and decreasing (not recursive))
              (tel--fail form "%s is not recursive, so :termination-by has no use" name))
            (unless (or (null helping) (and (proper-list-p (cddr helping)) (cddr helping)))
              (tel--fail (cadr helping) ":using needs a list of facts"))
            (make-tel-item
             :kind 'declare :name name :form (tel--bare form)
             :pos pos :lean-name lean-name
             :head (concat (format "def %s%s : %s :=\n  %s" lean-name
                                   (mapconcat (lambda (b) (concat " " b)) binders "")
                                   (tel--lean-type type) (tel--at term 0))
                           (if simp (concat "\n" simp) ""))
             :termination
             (and measure
                  (append
                   (list (list (format "termination_by %s" (tel--at measure 0))
                               (tel--find-pos decreasing) nil nil nil)
                         (list "decreasing_by" pos nil nil nil)
                         (list "  all_goals" pos nil nil nil))
                   ;; Lean leaves the arguments that recursion does not change out
                   ;; of the goals, so a fact about them may not be stated there.
                   (mapcar (lambda (text) (list (concat "    try " text) (tel--find-pos (cddr helping))
                                                nil nil nil))
                           (tel--using-lines (mapcar (lambda (f) (tel--fact f env)) (cddr helping))))
                   (list (list (concat "    " tel--decreasing-tactic) pos nil nil nil))))
             :using (and helping (tel--using-lines (mapcar (lambda (f) (tel--fact f env)) (cddr helping))))
             :using-facts (and helping (tel--bare (cddr helping)))
             :parameters (append (cl-loop for p in type-params
                                             append (list (tel-lean-name p) "_" "_"))
                                    (mapcar #'cddr params))
             :function fn :definition (tel--bare (list (cadr original) (cddr original)))
             :definition-pos def-pos :calls tel--calls
             :sides (reverse tel--sides))))))))

(defun tel--calls-in (form names)
  "Return those of NAMES that FORM calls or passes as functions."
  (let (found)
    (cl-labels ((walk (x)
                  (when (consp x)
                    (let ((f (pcase x
                               (`(,(or 'function 'quote) ,(and (pred symbolp) f)) f)
                               (_ (car x)))))
                      (when (and f (symbolp f) (memq f names))
                        (cl-pushnew (bare-symbol f) found)))
                    (while (consp x) (walk (pop x))))))
      (walk form))
    found))

(defun tel--group (name forms)
  "Return the functions that NAME is mutually recursive with, itself included.
They are the names of tel-declare forms among FORMS, in their order."
  (let* ((declared (cl-loop for (_ . form) in forms
                            when (and (eq (car-safe form) 'tel-declare)
                                      (symbolp (car-safe (cdr form))) (cadr form))
                            collect (bare-symbol (cadr form))))
         (graph (cl-loop for (_ . form) in forms
                         when (and (eq (car-safe form) 'defun) (symbolp (car-safe (cdr form)))
                                   (memq (cadr form) declared))
                         collect (cons (bare-symbol (cadr form))
                                       (tel--calls-in (nthcdr 3 form) declared)))))
    (cl-flet ((reachable (from)
                (let ((todo (copy-sequence (cdr (assq from graph)))) seen)
                  (while todo
                    (let ((f (pop todo)))
                      (unless (memq f seen)
                        (push f seen)
                        (setq todo (append (cdr (assq f graph)) todo)))))
                  seen)))
      (let ((mine (reachable name)))
        (delete-dups
         (cl-remove-if-not (lambda (f) (or (eq f name)
                                           (and (memq f mine) (memq name (reachable f)))))
                           declared))))))

(defun tel--selector-field (body arg)
  "Return (CTOR FIELDS INDEX) when BODY is a one-case pcase selector on ARG.
FIELDS are the pattern's field forms and INDEX is the index of the field
returned by BODY."
  (when (and (consp body) (eq (car body) 'pcase) (= (length body) 3))
    (let ((scrutinee (nth 1 body))
          (clause (nth 2 body)))
      (when (and (symbolp scrutinee) (eq (bare-symbol scrutinee) (bare-symbol arg))
                 (proper-list-p clause) (= (length clause) 2))
        (let* ((pattern (car clause))
               (result (cadr clause)))
          (when (and (consp pattern) (symbolp (car pattern))
                     (equal (symbol-name (car pattern)) "`")
                     (equal (length pattern) 2)
                     (symbolp result))
            (let* ((quoted (cadr pattern))
                   (fields (cdr-safe quoted)))
              (when (and (consp quoted) (symbolp (car quoted))
                         (proper-list-p fields))
                (let* ((vars (mapcar
                              (lambda (field)
                                (and (consp field) (symbolp (car field))
                                     (equal (symbol-name (car field)) ",")
                                     (symbolp (cadr field))
                                     (let ((v (bare-symbol (cadr field))))
                                       (and (not (eq v '_)) v))))
                              fields))
                       (index (cl-position (bare-symbol result) vars :test #'eq)))
                  (and index (list (bare-symbol (car quoted)) fields index)))))))))))

(defun tel--selector-clause (clause named)
  "Parse one pcase CLAUSE of a unary selector on NAMED.
Return (CTOR FIELDS . RHS), where FIELDS is a list of field names or nil
and RHS is either an index into FIELDS or a Lean constant text; return nil
when the clause is not a simple constructor case."
  (when (and (proper-list-p clause) (= (length clause) 2))
    (let ((pattern (car clause))
          (result (cadr clause)))
      (when (and (consp pattern) (symbolp (car pattern)))
        (let* ((backquote (equal (symbol-name (car pattern)) "`"))
               (quoted (cadr pattern))
               (ctor (cond
                      (backquote (if (consp quoted) (car quoted) quoted))
                      ((and (eq (bare-symbol (car pattern)) 'quote)
                            (symbolp quoted) (not (eq quoted nil)))
                       (bare-symbol quoted))))
               (fields (if (and backquote (consp quoted)) (cdr quoted) nil))
               (c (and ctor (symbolp ctor) ctor
                       (assq (bare-symbol ctor)
                             (tel-named-constructors named)))))
          (when (and c (proper-list-p fields)
                     (= (length fields) (length (cddr c))))
            (let* ((vars (mapcar
                          (lambda (field)
                            (and (consp field) (symbolp (car field))
                                 (equal (symbol-name (car field)) ",")
                                 (symbolp (cadr field))
                                 (let ((v (bare-symbol (cadr field))))
                                   (and (not (eq v '_)) v))))
                          fields))
                   (field-index (and result (symbolp result)
                                     (not (eq result t))
                                     (cl-position (bare-symbol result)
                                                  vars :test #'eq)))
                   (constant
                    (cond
                     (field-index (cons 'field field-index))
                     ((and (consp result)
                           (eq (bare-symbol (car result)) 'quote))
                      (cons 'constant (bare-symbol (cadr result))))
                     ((or (integerp result) (stringp result)
                          (memq result '(t nil)))
                      (cons 'constant result)))))
              (when constant
                (list (bare-symbol (car c)) vars constant)))))))))

(defun tel--selector-simp-line (definition fn lean-name params)
  "Return specialized simp theorems for a simple pcase selector DEFUN, or nil.
DEFINITION is (POS ARGLIST . BODY), FN the declared function, LEAN-NAME its
Lean name, and PARAMS its argument list.  The theorems only rewrite the
function applied to constructors, not the function on general values."
  (when (and (null (tel-function-recursive fn))
             (proper-list-p params) (= (length params) 1))
    (pcase-let* ((`(,_ ,arglist . ,body) definition))
      (when (and (proper-list-p arglist) (= (length arglist) 1)
                 (consp (tel--bare body))
                 (eq (car (tel--bare body)) 'pcase))
        (let* ((argtype (cadr (car params)))
               (named (and (tel--variant-p argtype) (tel--named argtype)))
               (clauses (cddr (tel--bare body)))
               (rettype (tel-function-type fn)))
          (when named
            (let (lines)
              (dolist (clause clauses)
                (let ((parsed (tel--selector-clause clause named)))
                  (when parsed
                    (pcase-let* ((`(,ctor ,_fields ,rhs) parsed)
                                 (c (assq ctor (tel-named-constructors named)))
                                 (types (cddr c))
                                 (binders (cl-loop for ty in types for i from 0
                                                   collect (format "(tel_a%d : %s)" i
                                                                   (tel--lean-type ty))))
                                 (args (cl-loop for _ in types for i from 0
                                                collect (format "tel_a%d" i)))
                                 (lhs (format "%s (%s.%s%s)" lean-name
                                              (tel-named-lean-name named) (cadr c)
                                              (if args
                                                  (concat " " (string-join args " "))
                                                "")))
                                 (rhs-text
                                  (pcase rhs
                                    (`(field . ,i) (format "tel_a%d" i))
                                    (`(constant . ,value)
                                     (tel--at (tel--data value rettype clause) 0))))
                                 (tname (format "«tel-simp:%s:%s»" lean-name (cadr c))))
                      (push (format "@[simp] theorem %s %s :\n    %s = %s := by\n  rfl"
                                    tname (string-join binders " ") lhs rhs-text)
                            lines)))))
              (when lines (string-join (nreverse lines) "\n")))))))))

(defun tel--declare (form pos forms)
  "Translate the tel-declare FORM at POS; its defun is among FORMS.
Return a list of items.  Mutually recursive functions are translated
together, when the last of them is declared; before that, return nil."
  (let* ((name (and (symbolp (car-safe (cdr form))) (bare-symbol (cadr form))))
         (group (or (and name (tel--group name forms)) (list name)))
         (known tel--functions))
    (when (eq name (car (last group)))
      (condition-case err
          (let* ((members
                  (if (null (cdr group)) (list (cons pos form))
                    (cl-loop for f in group
                             collect (cl-find-if
                                      (lambda (entry)
                                        (and (eq (car-safe (cdr entry)) 'tel-declare)
                                             (symbolp (car-safe (cddr entry)))
                                             (eq (bare-symbol (caddr entry)) f)))
                                      forms))))
                 (bodies (cl-loop for (p . f) in members
                                  collect (let ((tel--form-pos p)) (tel--signature f p forms)))))
            (dolist (f group)
              (setf (tel-function-group (cdr (assq f tel--functions))) group))
            (let ((items (mapcar #'funcall bodies)))
              (when (cdr group)
                (let ((without (cl-remove-if #'tel-item-termination items)))
                  (when (and without (/= (length without) (length items)))
                    (let ((tel--form-pos (tel-item-pos (car without))))
                      (tel--fail nil "%s needs :termination-by, since %s has it"
                                 (tel-item-name (car without))
                                 (tel-item-name (cl-find-if #'tel-item-termination items))))))
                (dolist (item items) (setf (tel-item-group item) items)))
              items))
        (tel-untranslatable
         (setq tel--functions known)
         (signal (car err) (cdr err)))))))

(defun tel--lean-form (form pos)
  "Turn the top-level tel-lean FORM at POS into an item."
  (unless (and (proper-list-p form) (= (length form) 2) (stringp (cadr form)))
    (tel--fail form "tel-lean needs one string"))
  (make-tel-item :kind 'lean :form (tel--bare form) :pos pos
                 :text (cadr form)
                 :text-pos (save-excursion
                              (goto-char pos)
                              (search-forward "\"") (1- (point)))))

(defun tel--import-form (form pos)
  "Turn the top-level tel-import FORM at POS into import items."
  (unless (and (proper-list-p form) (cdr form))
    (tel--fail form "tel-import needs at least one Lean module"))
  (mapcar (lambda (module)
            (unless (and (symbolp module) module
                         (string-match-p "\\`[A-Za-z_][A-Za-z0-9_'.]*\\'"
                                         (symbol-name (bare-symbol module))))
              (tel--fail (if (symbolp module) module form)
                         "not a Lean module name: %s" (tel--show module)))
            (let ((name (symbol-name (bare-symbol module))))
              (make-tel-item :kind 'import :name (bare-symbol module)
                             :form (tel--bare form) :pos pos :text name)))
          (cdr form)))

(defun tel--external-form (form pos)
  "Turn the top-level tel-external FORM at POS into an external function item."
  (tel--proper-list form)
  (unless (and (>= (length form) 5) (symbolp (nth 1 form)) (nth 1 form)
               (proper-list-p (nth 2 form)))
    (tel--fail form "expected (tel-external NAME ARGS :returns TYPE :lean \"TERM\")"))
  (let* ((name (bare-symbol (nth 1 form)))
         (options (tel--options form (nthcdr 3 form) '(:returns :lean)))
         (returns (assq :returns options))
         (lean (assq :lean options))
         (tel--named-types tel--named-types))
    (unless returns
      (tel--fail form "tel-external needs :returns"))
    (unless (and lean (stringp (cddr lean)) (not (string-empty-p (cddr lean))))
      (tel--fail form "tel-external needs a nonempty :lean \"TERM\""))
    (when (or (memq name tel--operators) (cdr (assq name tel--functions))
              (tel--struct-function name))
      (tel--fail form "%s is already defined" name))
    (let* ((type (tel--parse-type (cddr returns))))
      (pcase-let* ((`(,env . ,_binders) (tel--bind-args (nth 2 form) nil nil))
                   (params (reverse env))
                   (lean-name (format "(%s)" (cddr lean))))
        (tel--define-name name form)
        (let ((fn (make-tel-function
                   :name name :lean-name lean-name :type type :requires nil
                   :types nil :group (list name) :lean-only t
                   :args (mapcar (lambda (p) (cons (car p) (cadr p))) params))))
          (push (cons name fn) tel--functions)
          (make-tel-item
           :kind 'external :name name :form (tel--bare form) :pos pos
           :lean-name lean-name :function fn
           :definition (tel--bare (list (nth 2 form) nil))))))))

;;;; named-let

;; (named-let NAME ((VAR INIT)...) BODY) is a loop in Emacs: a call of NAME
;; in tail position jumps back instead of going deeper.  A loop declared
;; in :loops becomes a function of its own, FUNCTION/NAME, of the
;; function's arguments and the loop's variables, so that theorems can be
;; about it.

(defun tel--loop-symbol (function loop)
  "Return the name of the LOOP of FUNCTION."
  (concat function "/" loop))
(tel-declare tel--loop-symbol ((function string) (loop string)) :returns string)

(tel-theorem loop-symbol-example ()
  :prop (equal (tel--loop-symbol "f" "next") "f/next")
  :by (decide))

(defun tel--find-named-let (tree name)
  "Return the named-let forms of NAME in TREE, outside quoted data."
  (let (found)
    (cl-labels ((walk (x)
                  (when (consp x)
                    (cond ((memq (car x) '(quote function)) nil)
                          ((and (eq (car x) 'named-let) (consp (cdr x)) (symbolp (cadr x))
                                (cadr x) (eq (bare-symbol (cadr x)) name))
                           (push x found))
                          (t (while (consp x) (walk (pop x))))))))
      (walk tree))
    (nreverse found)))

(defun tel--call-loop (tree name symbol outer)
  "Return TREE with each call (NAME ARG...) made (SYMBOL OUTER... ARG...)."
  (cond ((not (consp tree)) tree)
        ((memq (car tree) '(quote function)) tree)
        ((and (symbolp (car tree)) (car tree) (eq (bare-symbol (car tree)) name))
         (append (list symbol) outer (mapcar (lambda (x) (tel--call-loop x name symbol outer))
                                             (cdr tree))))
        (t (let (out)
             (while (consp tree) (push (tel--call-loop (pop tree) name symbol outer) out))
             (nconc (nreverse out) tree)))))

(defun tel--expand-loops (forms)
  "Return FORMS with each loop declared in :loops made a function of its own.
Set `tel--loop-bodies' for the functions that use them."
  (let (out clobbers)
    (pcase-dolist (`(,pos . ,form) forms)
      (let* ((declare (and (eq (car-safe form) 'tel-declare) (proper-list-p form)
                           (symbolp (nth 1 form)) (nth 1 form)))
             (found (and declare
                         (cl-find-if (lambda (e) (and (eq (car-safe (cdr e)) 'defun)
                                                      (symbolp (car-safe (cddr e)))
                                                      (eq (bare-symbol (caddr e))
                                                          (bare-symbol (nth 1 form)))))
                                     forms)))
             (expanded (and found (tel--expand-statements
                                   form (cdr found)
                                   (or clobbers
                                       (setq clobbers (tel--match-clobbering-functions forms))))))
             (loops (and declare (or (plist-member (nthcdr 3 form) :loops) expanded))))
        (if (not loops) (push (cons pos form) out)
          (let* ((name (bare-symbol (nth 1 form)))
                 (args (nth 2 form))
                 (outer (mapcar (lambda (a) (car-safe a)) (and (proper-list-p args) args)))
                 (written (plist-get (nthcdr 3 form) :loops))
                 ;; (NAME OPTION...) gives the options of a loop that
                 ;; tel--expand-statements made.
                 (short (cl-remove-if-not (lambda (s) (and (consp s) (keywordp (car-safe (cdr s)))))
                                          (and (proper-list-p written) written)))
                 (specs (append (cdr expanded)
                                (if (proper-list-p written)
                                    (cl-set-difference written short)
                                  written)))
                 (options (let ((o (nthcdr 3 form)) kept)
                            (while o
                              (unless (memq (car o) '(:loops :locals))
                                (push (car o) kept) (push (cadr o) kept))
                              (setq o (cddr o)))
                            (nreverse kept)))
                 (entry (cl-find-if (lambda (e) (and (eq (car-safe (cdr e)) 'defun)
                                                     (symbolp (car-safe (cddr e)))
                                                     (eq (bare-symbol (caddr e)) name)))
                                    forms))
                 (body (if expanded (list (car expanded)) (and entry (nthcdr 3 (cdr entry)))))
                 (generated nil))
            (dolist (s short)
              (unless (assq (bare-symbol (car s)) (cdr expanded))
                (tel--fail s "%s is not a loop of %s" (tel--show (car s)) name)))
            (unless (and (proper-list-p specs) (or specs expanded))
              (tel--fail form ":loops needs a list of (NAME ((VAR TYPE)...) TYPE OPTION...)"))
            (when entry
              (dolist (spec specs)
                (pcase spec
                  (`(,(and (pred symbolp) (pred identity) loop) ,vars ,type . ,loop-options)
                   (let* ((symbol (intern (tel--loop-symbol (symbol-name name)
                                                      (symbol-name (bare-symbol loop)))))
                          (sites (tel--find-named-let body (bare-symbol loop))))
                     (unless (= (length sites) 1)
                       (tel--fail spec (if sites "there are several named-let %s in %s"
                                         "%s has no named-let %s")
                                  (if sites (bare-symbol loop) name)
                                  (if sites name (bare-symbol loop))))
                     (pcase-let ((`(,_ ,_ ,bindings . ,loop-body) (car sites)))
                       (unless (and (proper-list-p bindings) (proper-list-p vars)
                                    (equal (mapcar (lambda (b) (tel--bare (car-safe b))) bindings)
                                           (mapcar (lambda (v) (tel--bare (car-safe v))) vars))
                                    (cl-every (lambda (b) (eql (proper-list-p b) 2)) bindings))
                         (tel--fail (car sites) "the variables of named-let %s differ from :loops"
                                    (bare-symbol loop)))
                       (unless (= (length loop-body) 1)
                         (tel--fail (car sites) "the body of named-let %s must be one expression"
                                    (bare-symbol loop)))
                       (let* ((own (mapcar (lambda (b) (tel--bare (car b))) bindings))
                              ;; A loop variable of the name of an argument
                              ;; stands for it in the loop.
                              (outer (cl-remove-if (lambda (o) (memq (tel--bare o) own)) outer))
                              (args (cl-remove-if (lambda (a) (memq (tel--bare (car-safe a)) own))
                                                  args)))
                       (push (cons pos `(defun ,symbol (,@outer ,@(mapcar #'car bindings))
                                          ,(tel--call-loop (car loop-body) (bare-symbol loop)
                                                           symbol outer)))
                             generated)
                       ;; A loop has the type parameters of its function.
                       (push (cons pos `(tel-declare ,symbol (,@args ,@vars) :returns ,type
                                                     ,@loop-options
                                                     ,@(and (plist-member options :types)
                                                            (not (plist-member loop-options :types))
                                                            (list :types (plist-get options :types)))))
                             generated)
                       (setq body (tel--replace body (car sites)
                                                `(,symbol ,@outer ,@(mapcar #'cadr bindings))))))))
                  (_ (tel--fail (or spec form)
                                ":loops needs a list of (NAME ((VAR TYPE)...) TYPE OPTION...)"))))
              (push (cons name (cons (car entry) (append (seq-take (cdr entry) 3) body)))
                    tel--loop-bodies))
            ;; The loops first, in their order, then the function.
            (setq out (append (seq-filter (lambda (e) (eq (cadr e) 'tel-declare)) generated) out))
            (setq out (append (seq-filter (lambda (e) (eq (cadr e) 'defun)) generated) out))
            (push (cons pos `(,@(seq-take form 3) ,@options)) out)))))
    (nreverse out)))

(defun tel--defined-constants (forms)
  "Return an alist of (SYMBOL . DATUM) for the defconsts in FORMS with a
literal value: a quoted datum, a number or a string."
  (cl-loop for (_ . form) in forms
           when (and (eq (car-safe form) 'defconst) (consp (cdr form)) (consp (cddr form))
                     (symbolp (cadr form)))
           append (pcase (caddr form)
                    (`(quote ,datum) (list (cons (bare-symbol (cadr form)) (tel--bare datum))))
                    ((and value (or (pred integerp) (pred floatp) (pred stringp)))
                     (list (cons (bare-symbol (cadr form)) value))))))

(defun tel--defined-names (forms)
  "Return the functions and macros that FORMS define at top level."
  (cl-loop for (_ . form) in forms
           when (and (consp form) (consp (cdr form)))
           append (pcase (car form)
                    ((or 'defun 'defmacro 'defsubst 'cl-defun 'cl-defmacro
                         'cl-defsubst 'define-inline 'cl-defgeneric)
                     (and (symbolp (cadr form)) (list (bare-symbol (cadr form)))))
                    ((or 'defalias 'fset)
                     (pcase (cadr form)
                       (`(quote ,(and (pred symbolp) s)) (list (bare-symbol s))))))))

(defun tel--check-defstruct (name slots forms where)
  "Fail unless FORMS define the structure NAME with SLOTS, a list of names.
Return the default values of the slots.  Blame WHERE."
  (let ((found (cl-loop for (_ . form) in forms
                        for head = (and (eq (car-safe form) 'cl-defstruct) (cadr form))
                        when (eq (bare-symbol (or (car-safe head) head)) name)
                        collect (cdr form))))
    (unless (= (length found) 1)
      (tel--fail where "expected one cl-defstruct of %s in this file" name))
    (pcase-let ((`(,head . ,fields) (car found)))
      (dolist (option (cdr-safe head))
        (unless (memq (car-safe option) '(:copier :documentation))
          (tel--fail where "cl-defstruct option %s is not supported" (tel--show option))))
      (when (stringp (car fields)) (pop fields))
      (unless (equal (mapcar (lambda (f) (tel--bare (or (car-safe f) f))) fields) slots)
        (tel--fail where "the slots differ from the cl-defstruct"))
      (mapcar (lambda (f) (car (cdr-safe f))) fields))))

(defun tel--type-form (form pos forms)
  "Translate the tel-type FORM at POS; FORMS are all forms of the file."
  (pcase form
    (`(,_ ,(and (pred symbolp) (pred identity) name) (member . ,(and symbols (pred identity))))
     (let* ((lean (tel--define-name name form))
            (constructors
             (cl-loop for s in symbols
                      do (unless (and s (symbolp s) (not (keywordp (bare-symbol s))))
                           (tel--fail form "expected a symbol other than nil, got %s"
                                      (tel--show s)))
                      collect (cons (bare-symbol s) (tel-lean-name (bare-symbol s)))))
            (names (mapcar #'cdr constructors)))
       (unless (= (length names) (length (delete-dups (copy-sequence names))))
         (tel--fail form "two of the symbols have the same Lean name"))
       (push (cons (bare-symbol name)
                   (make-tel-named :name (bare-symbol name) :lean-name lean :kind 'enum
                                   :constructors constructors))
             tel--named-types)
       (make-tel-item
        :kind 'type :name (bare-symbol name) :form (tel--bare form) :pos pos
        :lean-name lean
        :head (format "inductive %s where\n%s\n  deriving DecidableEq, Repr, Inhabited" lean
                      (mapconcat (lambda (n) (concat "  | " n)) names "\n")))))
    (`(,_ ,(and (pred symbolp) (pred identity) name) (struct . ,(and slots (pred identity))))
     (let* ((parsed (cl-loop for s in slots
                             collect (pcase s
                                       (`(,(and (pred symbolp) (pred identity) slot) ,type)
                                        (list (bare-symbol slot) (tel--parse-type type)))
                                       (_ (tel--fail form "expected (SLOT TYPE), got %s"
                                                     (tel--show s))))))
            (defaults (tel--check-defstruct (bare-symbol name) (mapcar #'car parsed)
                                            forms form))
            (lean (tel--define-name name form)))
       (push (cons (bare-symbol name)
                   (make-tel-named :name (bare-symbol name) :lean-name lean :kind 'struct
                                   :opaque (cl-some (lambda (s) (tel--opaque-type-p (cadr s)))
                                                    parsed)
                                   :slots (cl-mapcar (lambda (s d) (append s (list d)))
                                                     parsed defaults)))
             tel--named-types)
       (make-tel-item
        :kind 'type :name (bare-symbol name) :form (tel--bare form) :pos pos
        :lean-name lean
        :head (format "structure %s where\n%s\n  deriving %sRepr, Inhabited" lean
                      (mapconcat (lambda (s) (format "  %s : %s" (tel-lean-name (car s))
                                                     (tel--lean-type (cadr s))))
                                 parsed "\n")
                      (if (tel--opaque-type-p (bare-symbol name)) "" "DecidableEq, ")))))
    (`(,_ ,(and (pred symbolp) (pred identity) name) (or . ,(and cases (pred identity))))
     (let* ((lean (tel--define-name name form))
            (named (make-tel-named :name (bare-symbol name) :lean-name lean :kind 'variant))
            (_ (push (cons (bare-symbol name) named) tel--named-types))
            (constructors
             ;; The type is known by now, since it can be recursive.
             (cl-loop for c in cases
                      for tag = (if (consp c) (car c) c)
                      if (and (symbolp c) (eq (bare-symbol c) :other))
                      ;; Any other symbol, such as the name of a type.
                      collect (list :other "other" 'string)
                      else
                      do (unless (and tag (symbolp tag) (not (keywordp (bare-symbol tag)))
                                      (or (symbolp c) (and (proper-list-p c) (cdr c))))
                           (tel--fail form "expected SYMBOL, (SYMBOL TYPE...) or :other, got %s"
                                      (tel--show c)))
                      and collect (cl-list* (bare-symbol tag) (tel-lean-name (bare-symbol tag))
                                            (mapcar #'tel--parse-type (cdr-safe c)))))
            (names (mapcar #'cadr constructors)))
       (unless (= (length names) (length (delete-dups (copy-sequence names))))
         (tel--fail form "two of the symbols have the same Lean name"))
       (setf (tel-named-constructors named) constructors)
       (setf (tel-named-opaque named)
             (cl-some (lambda (c) (cl-some (lambda (ty) (and (consp ty) (tel--mentions-type-p ty named)))
                                           (cddr c)))
                      constructors))
       (cl-loop for c in constructors
                when (cl-some #'tel--opaque-type-p (cddr c))
                do (setf (tel-named-opaque named) t))
       (make-tel-item
        :kind 'type :name (bare-symbol name) :form (tel--bare form) :pos pos
        :lean-name lean
        :head (format "inductive %s where\n%s\n  deriving %sRepr, Inhabited" lean
                      (mapconcat
                       (lambda (c)
                         (concat "  | " (cadr c)
                                 (mapconcat (lambda (ty) (format " (_ : %s)" (tel--lean-type ty)))
                                            (cddr c) "")))
                       constructors "\n")
                      (if (tel-named-opaque named) "" "DecidableEq, ")))))
    (`(,_ ,(and (pred symbolp) (pred identity) name) (lean ,(and (pred stringp) text)))
     (when (string-empty-p (string-trim text))
       (tel--fail form "tel-type needs a nonempty Lean type"))
     (when (tel--named (bare-symbol name))
       (tel--fail form "type %s is already defined" (bare-symbol name)))
     (tel--define-name name form)
     (let ((lean (format "(%s)" (string-trim text))))
       (push (cons (bare-symbol name)
                   (make-tel-named :name (bare-symbol name) :lean-name lean
                                   :kind 'lean :opaque t))
             tel--named-types)
       (make-tel-item
        :kind 'type :name (bare-symbol name) :form (tel--bare form) :pos pos
        :lean-name lean :head "")))
    (_ (tel--fail form "expected (tel-type NAME (member SYMBOL...)), \
(tel-type NAME (struct (SLOT TYPE)...)), (tel-type NAME (or CASE...)) or \
(tel-type NAME (lean \"TYPE\"))"))))

(defun tel--relation-form (form pos)
  "Translate the tel-relation FORM at POS to an item.

\(tel-relation NAME ((ARG TYPE)...) [:types (A...)] RULE...)

A rule is (RULE-NAME ((VAR TYPE)...) PREMISE... CONCLUSION), where the
conclusion is (NAME TERM...); :then before it marks it.
NAME holds of exactly what the rules
give, so a proof can go through the rules with cases and induction."
  (tel--proper-list form)
  (pcase-let* ((`(,_ ,name ,args . ,rest) form)
               (tel--named-types tel--named-types)
               (types (when (and (symbolp (car rest)) (eq (bare-symbol (car rest)) :types))
                        (prog1 (tel--declare-params (cadr rest)) (setq rest (cddr rest)))))
               (tel--in-statement t))
    (unless (and name (symbolp name) (proper-list-p args) rest)
      (tel--fail form "expected (tel-relation NAME ((ARG TYPE)...) RULE...)"))
    (let* ((symbol (bare-symbol name))
           (lean (tel--define-name name form))
           (params (mapcar (lambda (a)
                             (unless (eql (proper-list-p a) 2)
                               (tel--fail a "expected (ARG TYPE), got %s" (tel--show a)))
                             (cons (tel--check-local (car a)) (tel--parse-type (cadr a) t)))
                           args))
           (relation (make-tel-relation :name symbol :lean-name lean :args params :types types))
           (signature (string-join
                       (append (mapcar (lambda (p) (let ((text (tel--lean-type (cdr p))))
                                                     (if (eq (car-safe (cdr p)) 'function)
                                                         (format "(%s)" text) text)))
                                   params)
                           '("Prop"))
                       " → ")))
      (when (or (memq symbol tel--operators) (tel--property symbol))
        (tel--fail form "%s is built in" symbol))
      ;; Visible in its own rules.
      (push (cons symbol relation) tel--relations)
      (condition-case err
          (let ((rules
                 (cl-loop
                  for rule in rest
                  collect
                  (pcase rule
                    (`(,(and (pred symbolp) (pred identity) rule-name) ,vars . ,(and props (pred identity)))
                     (pcase-let* ((`(,env . ,binders) (tel--bind-args vars nil t))
                                  (props (tel--then-parts props rule "a rule"))
                                  (conclusion (car (last props))))
                       (unless (and (consp conclusion) (eq (car conclusion) name))
                         (tel--fail rule "the last part of a rule must be (%s ...)" symbol))
                       (let ((tel--context nil))
                         (list (bare-symbol rule-name) (tel-lean-name (bare-symbol rule-name))
                               (format "  | %s : %s%s" (tel-lean-name (bare-symbol rule-name))
                                       (tel--binder-context binders)
                                       (mapconcat (lambda (p) (concat (tel--at (tel--prop p env) 26) " → "))
                                                  (butlast props) ""))
                               (tel--at (tel--prop conclusion env) 25)
                               (mapcar (lambda (v) (cadr (assq (car v) env))) (reverse env))))))
                    (_ (tel--fail (if rule rule form)
                                  "expected (RULE-NAME ((VAR TYPE)...) PREMISE... CONCLUSION)"))))))
            (let ((names (mapcar #'cadr rules)))
              (unless (= (length names) (length (delete-dups (copy-sequence names))))
                (tel--fail form "two rules have the same Lean name")))
            (setf (tel-relation-rules relation)
                  (mapcar (lambda (r) (cl-list* (car r) (cadr r) (nth 4 r))) rules))
            (make-tel-item
             :kind 'type :name symbol :form (tel--bare form) :pos pos :lean-name lean
             :head (format "inductive %s%s : %s where\n%s" lean
                           (mapconcat (lambda (b) (concat " " b)) (tel--param-binders (mapcar #'tel--lean-type types)) "")
                           signature
                           (mapconcat (lambda (r) (concat (nth 2 r) (nth 3 r))) rules "\n"))))
        (tel-untranslatable
         (setq tel--relations (assq-delete-all symbol tel--relations))
         (signal (car err) (cdr err)))))))

(defun tel--check-unknown (form)
  "Fail if FORM looks like one of ours but is not.
Otherwise a misspelt theorem would be skipped without a word.  Names
that the file defines itself are left alone."
  (when-let* ((head (car-safe form))
              (symbol (bare-symbol head))
              ((string-prefix-p "tel-" (symbol-name symbol)))
              ((not (memq symbol tel--file-functions))))
    (tel--fail form "%s is not a tel form; %s" symbol
               (if (eq symbol 'tel-deftheorem) "it is now called tel-theorem"
                 "expected tel-declare, tel-theorem, tel-type, tel-relation, tel-import, tel-external or tel-lean"))))

(defun tel--lint-occurred-p (name form)
  "Return non-nil when symbol NAME occurs in FORM outside quoted data."
  (cond
   ((symbolp form) (eq (bare-symbol form) name))
   ((consp form)
    (if (and (symbolp (car form))
             (memq (bare-symbol (car form)) '(quote function)))
        nil
      (cl-some (lambda (x) (tel--lint-occurred-p name x)) form)))
   (t nil)))

(defun tel--lint-automation-p (forms)
  "Return non-nil when FORMS contains anywhere a tactic that may use hypotheses."
  (cl-labels ((walk (x)
                (cond
                 ((not (consp x)) nil)
                 ((and (symbolp (car x))
                       (memq (bare-symbol (car x))
                             '(grind omega simp simp-only simpa simp-all norm)))
                  t)
                 ((memq (car x) '(quote function)) nil)
                 (t (cl-some #'walk x)))))
    (walk forms)))

(defun tel--lint-proof (proof)
  "Return warning entries (POS NAME . MESSAGE) for the proof form PROOF."
  (when (consp proof)
    (tel--lint-tactics
     (if (consp (car proof)) proof (list proof)))))

(defun tel--lint-tactics (tactics)
  "Return warning entries for the tactic sequence TACTICS."
  (let ((seen nil) (warnings nil))
    (cl-loop for tail on tactics
             for tactic = (car tail)
             when (and (consp tactic) (symbolp (car tactic)))
             do
             (let ((head (bare-symbol (car tactic))))
               (pcase head
                 ('have
                  (let* ((parts (condition-case nil
                                    (tel--split-options (cdr tactic) '(:by :from))
                                  (error nil)))
                         (args (car parts))
                         (options (cdr parts))
                         (by (cdr (assq :by options)))
                         (from (cddr (assq :from options)))
                         (name (cond ((and (consp (car args))
                                           (symbolp (car (car args))))
                                      (car (car args)))
                                     ((car args) (car args))))
                         (prop (cond ((and (consp (car args))
                                           (proper-list-p (cdr (car args)))
                                           (cdr args))
                                      (cadr args))
                                     (from nil)
                                     ((and (cdr args) (null from))
                                      (cadr args))
                                     (t (car args))))
                         (key (if from (list 'from (tel--bare from))
                                (tel--bare prop))))
                    (when seen
                      (let ((first (assoc key seen)))
                        (when first
                          (push (cons (or (tel--find-pos tactic) tel--form-pos)
                                      (cons 'lint
                                            (format "duplicate have%s: repeats %s"
                                                    (if name
                                                        (format " %s" name)
                                                      "")
                                                    (if (cdr first)
                                                        (format "have %s" (cdr first))
                                                      "an earlier have"))))
                                warnings))))
                    (push (cons key (and (symbolp name) (bare-symbol name))) seen)
                    (when (and (symbolp name) name
                               (not (eq (bare-symbol name) '_))
                               (not (tel--lint-occurred-p (bare-symbol name) (cdr tail)))
                               (not (tel--lint-automation-p (cdr tail))))
                      (push (cons (or (tel--find-pos tactic) tel--form-pos)
                                  (cons 'lint
                                        (format "have %s is never used by name in the rest of this proof"
                                                (bare-symbol name))))
                            warnings))
                    (when by (setq warnings (append (tel--lint-proof by) warnings)))))
                 ((or 'induction 'cases)
                  (dolist (c (cddr tactic))
                    (when (and (consp c) (consp (cdr c)))
                      (setq warnings (append (tel--lint-proof (cdr c)) warnings)))))
                 ('by-cases
                  (dolist (c (cdddr tactic))
                    (when (consp c)
                      (setq warnings (append (tel--lint-proof (cdr c)) warnings)))))
                 ('split
                  (dolist (c (cdr tactic))
                    (when (and (consp c) (consp (cdr c)))
                      (setq warnings (append (tel--lint-proof (cdr c)) warnings)))))
                 ((or 'all-goals 'goal)
                  (setq warnings (append (tel--lint-proof (cdr tactic)) warnings)))
                 ('let
                  (setq warnings (append (tel--lint-proof (cddr tactic)) warnings)))
                 ('abbrev
                  (setq warnings (append (tel--lint-proof (cdddr tactic)) warnings))))))
    (nreverse warnings)))

(defun tel--lint-forms (forms)
  "Return warning entries (POS NAME . MESSAGE) for the top-level FORMS."
  (let (warnings)
    (pcase-dolist (`(,pos . ,form) forms)
      (when (and (consp form)
                 (eq (car form) 'tel-theorem))
        (let* ((options (condition-case nil
                            (tel--options form (nthcdr 3 form)
                                          '(:prop :by :by-lean :types) '(:by))
                          (error nil)))
               (by (and options (cdr (assq :by options)))))
          (when by
            (let ((found (tel--lint-proof (cdr by))))
              (dolist (w found)
                (push (list (or (car w) pos) 'lint (cddr w)) warnings)))))))
    (nreverse warnings)))

(defun tel--dispatch (form pos forms)
  "Translate the top-level FORM at POS to a list of items.
Return nil if it is not ours or not complete yet.
FORMS are all forms of the file."
  (pcase (car-safe form)
    ('tel-declare (tel--declare form pos forms))
    ('tel-type (list (tel--type-form form pos forms)))
    ('tel-relation (list (tel--relation-form form pos)))
    ('tel-theorem (list (tel--theorem form pos)))
    ('tel-import (tel--import-form form pos))
    ('tel-external (list (tel--external-form form pos)))
    ('tel-lean (list (tel--lean-form form pos)))
    ((pred symbolp) (tel--check-unknown form))))

(defun tel-read-buffer (file)
  "Translate the current buffer, which holds the contents of FILE."
  (let ((program (make-tel-program :file file :buffer (current-buffer)))
        (symbols-with-pos-enabled t)
        (tel--global-names nil)
        (tel--functions nil)
        (tel--named-types nil)
        (tel--relations nil)
        (tel--loop-bodies nil)
        (tel--theorem-facts nil)
        (tel--uses-division nil))
    (set-syntax-table emacs-lisp-mode-syntax-table)
    (setq-local comment-start ";" parse-sexp-ignore-comments t)
    (cl-flet ((note (err)
                (push (cons (or (nth 2 err) (point-min)) (nth 1 err))
                      (tel-program-errors program))))
      (condition-case err
          (let* ((tel--file-functions nil)
                 (raw (tel--read-forms))
                 (warnings (tel--lint-forms raw))
                 (forms (tel--expand-loops raw))
                 (tel--file-functions (tel--defined-names forms))
                 (tel--file-constants (tel--defined-constants forms)))
            (setf (tel-program-warnings program) warnings)
            (pcase-dolist (`(,pos . ,form) forms)
              (let ((tel--form-pos pos))
                (condition-case err
                    (dolist (item (tel--dispatch form pos forms))
                      (push item (tel-program-items program)))
                  (tel-untranslatable (note err))))))
        (tel-untranslatable (note err))))
    (setf (tel-program-types program) tel--named-types)
    (cl-callf nreverse (tel-program-items program))
    (cl-callf nreverse (tel-program-errors program))
    program))

(defun tel-read-file (file)
  "Translate FILE.  Nothing in FILE is evaluated."
  (with-current-buffer (generate-new-buffer " *tel source*" t)
    (let ((coding-system-for-read 'utf-8))
      (insert-file-contents file))
    (tel-read-buffer file)))

;;;; Generating Lean

;; An origin tells where a Lean line comes from: (ITEM POS EXACT MESSAGE HINT).
;; EXACT is the Lean column that corresponds to POS, or nil if only POS
;; is known.  MESSAGE replaces Lean's own error message, and HINT is
;; added if Lean gives up for lack of time.

(defun tel-side-name (name n)
  "Return the Elisp-level name of side condition N of function NAME."
  (format "tel-side:%s:%d" name n))
(tel-declare tel-side-name ((name string) (n nat)) :returns string)

(tel-theorem side-name-example ()
  :prop (equal (tel-side-name "f" 2) "tel-side:f:2")
  :by (decide))

(defconst tel--side-proof
  "by\n  intros\n  first | omega | grind [List.length_eq_zero_iff] | (simp_all; done)"
  "Lean proof tried for side conditions.")

(defun tel--side-proof-of (using parameters)
  "Return the Lean proof tried for the side conditions of USING and PARAMETERS.
The facts of :using are about the arguments, so these are named first."
  (if (null using) tel--side-proof
    (concat "by\n"
            (if parameters
                (format "  intro %s\n" (string-join parameters " "))
              "")
            "  intros\n"
            (mapconcat (lambda (l) (concat "  " l "\n")) using "")
            "  first | omega | grind [List.length_eq_zero_iff] | (simp_all; done)")))
(tel-declare tel--side-proof-of
  ((using (list string)) (parameters (list string))) :returns string)

(tel-theorem side-proof-no-using ((parameters (list string)))
  :prop (equal (tel--side-proof-of nil parameters) tel--side-proof)
  :by (simp tel--side-proof-of))

(tel-theorem side-proof-using-prefix ((using (list string)) (parameters (list string)))
  :prop (implies (consp using)
                 :then (string-prefix-p "by\n" (tel--side-proof-of using parameters)))
  :by ((intro h) (unfold tel--side-proof-of) (simp h)))

(defun tel--item-texts (head is-theorem is-declare proof termination using)
  "Return the pieces of Lean text that an item produces.
HEAD is its head; IS-THEOREM and IS-DECLARE say its kind; PROOF,
TERMINATION and USING are its line texts and facts."
  (append (list (or head ""))
          (if is-theorem proof nil)
          (if is-declare termination nil)
          (if is-declare using nil)))
(tel-declare tel--item-texts
  ((head (or null string)) (is-theorem bool) (is-declare bool)
   (proof (list string)) (termination (list string)) (using (list string)))
  :returns (list string))

(tel-theorem item-texts-empty ()
  :prop (equal (tel--item-texts nil nil nil nil nil nil) (list ""))
  :by (simp tel--item-texts))

(defun tel--text-mentions-p (marks texts)
  "Return non-nil when one of MARKS occurs in one of TEXTS."
  (cl-some (lambda (text)
             (cl-some (lambda (mark) (and (string-search mark text) t)) marks))
           texts))
(tel-declare tel--text-mentions-p ((marks (list string)) (texts (list string))) :returns bool)

(tel-theorem mentions-text-no-marks ((texts (list string)))
  :prop (not (tel--text-mentions-p nil texts))
  :by ((unfold tel--text-mentions-p) (simp)))

(tel-theorem mentions-text-no-texts ((marks (list string)))
  :prop (not (tel--text-mentions-p marks nil))
  :by ((unfold tel--text-mentions-p) (simp)))

(tel-theorem mentions-text-found
    ((marks (list string)) (texts (list string))
     (mark string) (text string))
  :prop (implies (and (member mark marks) (member text texts)
                      (string-search mark text))
                 :then (tel--text-mentions-p marks texts))
  :by ((intro h) (obtain (hm ht hs) h) (unfold tel--text-mentions-p)
       (grind)))

(tel-theorem mentions-text-exact
    ((marks (list string)) (texts (list string)))
  :prop (iff (tel--text-mentions-p marks texts)
             (exists ((mark string)) (exists ((text string))
               (and (member mark marks) (member text texts)
                    (string-search mark text)))))
  :by ((unfold tel--text-mentions-p) (grind)))

(tel-theorem mentions-text-single ((mark string) (text string))
  :prop (iff (tel--text-mentions-p (list mark) (list text))
             (not (null (string-search mark text))))
  :by ((unfold tel--text-mentions-p) (grind)))

(tel-theorem mentions-text-append ((marks (list string))
                                   (xs (list string)) (ys (list string)))
  :prop (iff (tel--text-mentions-p marks (append xs ys))
             (or (tel--text-mentions-p marks xs)
                 (tel--text-mentions-p marks ys)))
  :by ((induction xs
         (nil (simp tel--text-mentions-p))
         ((cons x xs ih)
          (simp tel--text-mentions-p ih) (grind)))))

(tel-theorem mentions-text-text-cons
    ((marks (list string)) (text string) (texts (list string)))
  :prop (iff (tel--text-mentions-p marks (cons text texts))
             (or (tel--text-mentions-p marks (list text))
                 (tel--text-mentions-p marks texts)))
  :by ((unfold tel--text-mentions-p) (simp)))

(tel-theorem mentions-text-mark-cons
    ((mark string) (marks (list string)) (texts (list string)))
  :prop (iff (tel--text-mentions-p (cons mark marks) texts)
             (or (tel--text-mentions-p (list mark) texts)
                 (tel--text-mentions-p marks texts)))
  :by ((unfold tel--text-mentions-p) (simp) (grind)))

(defun tel-imports (program)
  "Return the import lines that PROGRAM needs."
  (delete-dups
   (append
    (cl-loop for item in (tel-program-items program)
             when (eq (tel-item-kind item) 'import)
             collect (concat "import " (tel-item-text item)))
    ;; Tel.Arith also tells grind the bounds of Elisp's mod on integers.
    (cl-loop for (module . marks) in '(("Tel.Lisp" "Tel.Lisp.") ("Tel.Arith" "Tel.Arith." "Int.fmod")
                                          ("Tel.Str" "Tel.Str." "isPrefixOf" "isSuffixOf") ("Tel.Match" "Tel.Match."))
             when (cl-some (lambda (item)
                             (tel--text-mentions-p
                              marks
                              (tel--item-texts
                               (tel-item-head item)
                               (eq (tel-item-kind item) 'theorem)
                               (eq (tel-item-kind item) 'declare)
                               (mapcar (lambda (l) (car l)) (tel-item-proof item))
                               (mapcar (lambda (l) (car l)) (tel-item-termination item))
                               (tel-item-using item))))
                           (tel-program-items program))
             collect (concat "import " module))
    (cl-loop for item in (tel-program-items program)
            when (eq (tel-item-kind item) 'lean)
            append (cl-remove-if-not
                    (lambda (l) (string-match-p "\\`\\s-*import\\s-" l))
                    (split-string (tel-item-text item) "\n"))))))

(defconst tel-namespace "Elisp"
  "The Lean namespace of everything a file defines.")

(defconst tel--list-facts "\
/-- What `car' and `cdr' mean together, for `grind'. -/
theorem «tel:car-cdr» {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l = l.headD d :: l.tail := by
  cases l <;> simp_all
grind_pattern «tel:car-cdr» => l.headD d
grind_pattern List.mem_of_mem_tail => a ∈ l.tail
"
  "Lean text for files that take lists apart.
Lisp functions recurse with car and cdr, Lean's automation expects
patterns.")

(defun tel--affix-count (chars)
  "Count the quoted characters in CHARS."
  (let ((count 0) (i 0))
    (while (string-match "'\\(?:\\\\.\\|[^'\\\\]\\)'" chars i)
      (setq count (1+ count) i (or (match-end 0) i)))
    count))
(tel-declare tel--affix-count ((chars string)) :returns nat
  :loops ((while :requires (<= i (length chars))
                :termination-by (max 0 (- (length chars) i)))))

(defun tel--affix-text (text seen out n)
  "Collect affix facts in TEXT, extending SEEN, OUT and N.
Return (OUT SEEN . N)."
  (let ((start 0))
    (while (string-match "\\(\\[\\(?:'\\(?:\\\\.\\|[^'\\\\]\\)'\\(?:, \\)?\\)*\\]\\)\\.is\\(Prefix\\|Suffix\\)Of"
                         text start)
      (let ((chars (or (match-string 1 text) ""))
            (kind (or (match-string 2 text) "")))
        (setq start (or (match-end 0) start))
        (unless (member (cons chars kind) seen)
          (push (cons chars kind) seen)
          (setq n (1+ n))
          (let ((count (tel--affix-count chars)))
            (push (format "theorem «tel:affix:%d» (s : String) (h : %s.is%sOf s.toList = true) :
    %d ≤ s.length := by
  have := Tel.Str.is%sOf_string_length h
  simpa using this
grind_pattern «tel:affix:%d» => %s.is%sOf s.toList
" n chars kind count kind n chars kind)
                  out)))))
    (cons out (cons seen n))))
(tel-declare tel--affix-text
  ((text string) (seen (list (cons (or null string) (or null string))))
   (out (list string)) (n nat))
  :returns (cons (list string) (cons (list (cons (or null string) (or null string))) nat))
  :loops ((while :requires (<= start (length text))
                :termination-by (max 0 (- (length text) start)))))

(defun tel--affix-texts (texts seen out n)
  "Collect affix facts from TEXTS, starting from SEEN, OUT and N.
Return (OUT SEEN . N)."
  (if (null texts)
      (cons out (cons seen n))
    (let ((state (tel--affix-text (car texts) seen out n)))
      (tel--affix-texts (cdr texts) (cadr state) (car state) (cddr state)))))
(tel-declare tel--affix-texts
  ((texts (list string)) (seen (list (cons (or null string) (or null string))))
   (out (list string)) (n nat))
  :returns (cons (list string) (cons (list (cons (or null string) (or null string))) nat))
  :termination-by (length texts))

(defun tel--affix-facts (texts)
  "Return Lean text for affix literals found in declaration TEXTS."
  (let ((state (tel--affix-texts texts nil nil 0)))
    (string-join (reverse (car state)) "\n")))
(tel-declare tel--affix-facts ((texts (list string))) :returns string)

(tel-theorem affix-facts-empty ()
  :prop (equal (tel--affix-facts nil) "")
  :by ((unfold tel--affix-facts) (simp tel--affix-texts)))

(defun tel--regexp-min-length (re)
  "Return the fewest characters a match of the regexp RE takes, or less.
Anything not known here counts as 0."
  (let ((i 0) (n (length re)))
    (cl-labels
        ((alts ()
           ;; Alternatives up to \\) or the end.
           (let ((best (seq-min)))
             (while (and (< (1+ i) n) (eq (aref re i) ?\\) (eq (aref re (1+ i)) ?|))
               (setq i (+ i 2))
               (setq best (min best (seq-min))))
             best))
         (seq-min ()
           (let ((total 0))
             (while (and (< i n)
                         (not (and (eq (aref re i) ?\\) (< (1+ i) n)
                                   (memq (aref re (1+ i)) '(?| ?\))))))
               (let ((atom (atom-min)))
                 ;; What repeats it.
                 (cond ((and (< i n) (memq (aref re i) '(?* ??)))
                        (setq i (1+ i) atom 0)
                        (when (and (< i n) (eq (aref re i) ??)) (setq i (1+ i))))
                       ((and (< i n) (eq (aref re i) ?+))
                        (setq i (1+ i))
                        (when (and (< i n) (eq (aref re i) ??)) (setq i (1+ i))))
                       ((and (< (1+ i) n) (eq (aref re i) ?\\) (eq (aref re (1+ i)) ?{))
                        (let ((close (string-search "\\}" re i)))
                          (setq atom (if (and close (eql (string-match "\\\\{\\([0-9]+\\)" re i) i))
                                         (* atom (string-to-number (match-string 1 re)))
                                       0)
                                i (if close (+ close 2) n)))))
                 (setq total (+ total atom))))
             total))
         (atom-min ()
           (let ((c (aref re i)))
             (cond
              ((eq c ?\[)
               (let ((j (+ i 1)))
                 (when (and (< j n) (eq (aref re j) ?^)) (setq j (1+ j)))
                 (when (and (< j n) (eq (aref re j) ?\])) (setq j (1+ j)))
                 (while (and (< j n) (not (eq (aref re j) ?\])))
                   (if (and (eq (aref re j) ?\[) (< (1+ j) n) (eq (aref re (1+ j)) ?:))
                       (setq j (+ (or (string-search ":]" re j) n) 2))
                     (setq j (1+ j))))
                 (setq i (1+ j))
                 1))
              ((memq c '(?^ ?$)) (setq i (1+ i)) 0)
              ((eq c ?.) (setq i (1+ i)) 1)
              ((and (eq c ?\\) (< (1+ i) n))
               (let ((d (aref re (1+ i))))
                 (setq i (+ i 2))
                 (cond
                  ((eq d ?\()
                   (when (and (< i n) (eq (aref re i) ??))
                     (setq i (1+ i))
                     (while (and (< i n) (<= ?0 (aref re i) ?9)) (setq i (1+ i)))
                     (setq i (1+ i)))
                   (let ((inner (alts)))
                     (setq i (+ i 2))
                     inner))
                  ((memq d '(?w ?W)) 1)
                  ((memq d '(?s ?S ?c ?C)) (setq i (1+ i)) 1)
                  ((eq d ?_) (setq i (1+ i)) 0)
                  ((memq d '(?` ?' ?= ?b ?B ?< ?>)) 0)
                  ((<= ?1 d ?9) 0)
                  (t 1))))
              (t (setq i (1+ i)) 1)))))
      (condition-case nil (alts) (error 0)))))

(defun tel--regexp-matches-1 (text out start fuel)
  "Scan TEXT for Tel.Match.data calls, extending OUT from START.
Try at most FUEL matches."
  (if (= fuel 0)
      out
    (if (string-match "Tel\\.Match\\.data \\(\"\\(?:\\\\.\\|[^\"\\\\]\\)*\"\\) \\(true\\|false\\)"
                      text start)
        (let ((lit (or (match-string 1 text) ""))
              (fold (or (match-string 2 text) "")))
          (tel--regexp-matches-1
           text (cons (cons lit fold) out)
           (or (match-end 0) start) (1- fuel)))
      out)))
(tel-declare tel--regexp-matches-1
  ((text string) (out (list (cons (or null string) (or null string))))
   (start nat) (fuel nat))
  :returns (list (cons (or null string) (or null string)))
  :requires (<= start (length text))
  :termination-by fuel)

(defun tel--regexp-matches (text)
  "Return (LITERAL . FOLD) pairs of Tel.Match.data calls in TEXT."
  (reverse (tel--regexp-matches-1 text nil 0 (1+ (length text)))))
(tel-declare tel--regexp-matches ((text string))
  :returns (list (cons (or null string) (or null string))))

(tel-theorem regexp-matches-empty ()
  :prop (null (tel--regexp-matches ""))
  :by (decide))

(defun tel--regexp-fact-text (n lit fold)
  "Return the Lean regexp progress fact numbered N for LIT and FOLD."
  (format "theorem «tel:regexp:%d» (s : String) (start : Nat) :
    Tel.Match.start (Tel.Match.data %s %s s start) ≠ none →
      start < (Tel.Match.bound (Tel.Match.data %s %s s start) 0 true).getD 0 :=
  Tel.Match.progress (by decide) s start
grind_pattern «tel:regexp:%d» => Tel.Match.data %s %s s start
" n lit fold lit fold n lit fold))
(tel-declare tel--regexp-fact-text
  ((n nat) (lit string) (fold string)) :returns string)

(defun tel--texts-match-p (texts head-tail)
  "Return non-nil if one of TEXTS matches the selected literal pattern.
When HEAD-TAIL is non-nil, match `headD` or `tail`; otherwise match `match `."
  (if (null texts) nil
    (if (if head-tail
            (string-match-p "\\.headD\\|\\.tail" (car texts))
          (string-match-p "match " (car texts)))
        t
      (tel--texts-match-p (cdr texts) head-tail))))
(tel-declare tel--texts-match-p
  ((texts (list string)) (head-tail bool)) :returns bool
  :termination-by (length texts))

(tel-theorem texts-match-p-empty ((head-tail bool))
  :prop (not (tel--texts-match-p nil head-tail))
  :by (simp tel--texts-match-p))

(defun tel-generate (program &optional omit)
  "Return (TEXT . ORIGINS), the Lean source for PROGRAM.
ORIGINS is a vector with an origin for each line.  OMIT is t or a list
of items; their proofs, side conditions included, are replaced by sorry."
  (let (lines)
    (cl-labels
        ((omit-p (item) (or (eq omit t) (memq item omit)))
         (out (text origin)
           (dolist (l (split-string text "\n")) (push (cons l origin) lines)))
         (raw (item)
           (pcase-dolist (`(,text . ,pos)
                          (tel--string-lines
                           (tel-item-text item) (tel-item-text-pos item)
                           (buffer-substring-no-properties
                            (1+ (tel-item-text-pos item)) (point-max))))
             (out (if (string-match-p "\\`\\s-*import\\s-" text) "" text)
                  (list item (or pos (tel-item-text-pos item)) (and pos 0)))))
         (sides (item)
           (cl-loop for side in (tel-item-sides item) for n from 1 do
                    (out (format "theorem «%s» : %s := %s" (tel-side-name (symbol-name (tel-item-name item)) n)
                                 (tel-side-statement side)
                                 (if (omit-p item) "by sorry" (tel--side-proof-of (tel-item-using item) (tel-item-parameters item))))
                         (list item (tel-side-pos side) nil
                               (tel-side-message side)))
                    (out "" nil))))
      (dolist (i (tel-imports program)) (out (string-trim i) nil))
      (out "set_option autoImplicit false" nil)
      (out "" nil)
      (when (tel--texts-match-p
             (cl-loop for item in (tel-program-items program)
                      when (eq (tel-item-kind item) 'declare)
                      collect (or (tel-item-head item) ""))
             nil)
        ;; A last _ clause is good style in Lisp even if nothing is left.
        (out "set_option match.ignoreUnusedAlts true" nil)
        (out "" nil))
      ;; Lean has definitions of its own called insert, id and so on.
      (out (concat "namespace " tel-namespace) nil)
      (out "" nil)
      (when (tel--texts-match-p
             (cl-loop for item in (tel-program-items program)
                      when (eq (tel-item-kind item) 'declare)
                      collect (or (tel-item-head item) ""))
             t)
        (out tel--list-facts nil))
      (let ((affixes
             (tel--affix-facts
              (cl-loop for item in (tel-program-items program)
                       when (eq (tel-item-kind item) 'declare)
                       collect (mapconcat #'identity
                                          (cons (tel-item-head item)
                                                (mapcar #'tel-side-statement
                                                        (tel-item-sides item)))
                                          "\n")))))
        (unless (string-empty-p affixes) (out affixes nil)))
      (let ((seen nil) (out nil) (n 0))
        (dolist (match
                 (cl-loop for item in (tel-program-items program)
                          when (eq (tel-item-kind item) 'declare)
                          append (tel--regexp-matches (tel-item-head item))))
          (unless (member match seen)
            (push match seen)
            (when (> (tel--regexp-min-length
                      (car (read-from-string (or (car match) "")))) 0)
              (setq n (1+ n))
              (push (tel--regexp-fact-text n (or (car match) "") (or (cdr match) ""))
                    out))))
        (let ((regexps (string-join (nreverse out) "\n")))
          (unless (string-empty-p regexps) (out regexps nil))))
      (with-current-buffer (tel-program-buffer program)
        (dolist (item (tel-program-items program))
          (let ((origin (list item (tel-item-pos item) nil nil)))
            (pcase (tel-item-kind item)
              ('lean (raw item) (out "" nil))
              ('import nil)
              ('external nil)
              ('type
               (unless (string-empty-p (tel-item-head item))
                 (out (tel-item-head item) origin) (out "" nil)))
              ('declare
               (when (eq item (car (tel-item-group item))) (out "mutual" nil))
               (out (tel-item-head item)
                    (list item (tel-item-definition-pos item) nil nil))
               (pcase-dolist (`(,text . ,at) (tel-item-termination item))
                 (out text (cons item at)))
               (cond ((null (tel-item-group item)) (out "" nil) (sides item))
                     ((eq item (car (last (tel-item-group item))))
                      (out "end" nil)
                      (out "" nil)
                      (mapc #'sides (tel-item-group item)))))
              ('theorem
               (sides item)
               (out (tel-item-head item) origin)
               (if (or (null (tel-item-proof item)) (omit-p item))
                   (out "  sorry" origin)
                 (pcase-dolist (`(,text . ,at) (tel-item-proof item))
                   (out text (cons item at))))
               (out "" nil)))))
        (out (concat "end " tel-namespace) nil)))
    (setq lines (nreverse lines))
    (cons (concat (mapconcat #'car lines "\n") "\n")
          (vconcat (mapcar #'cdr lines)))))

(defun tel-origin-position (program origin column)
  "Return (LINE . COLUMN) in PROGRAM for ORIGIN and Lean COLUMN."
  (pcase-let ((`(,_ ,pos ,exact . ,_) origin))
    (tel--line-col
     program
     (if (null exact) pos
       (with-current-buffer (tel-program-buffer program)
         (save-excursion
           (goto-char pos)
           (min (+ pos (max 0 (- column exact))) (line-end-position))))))))

(provide 'tel-read)
;;; tel-read.el ends here
