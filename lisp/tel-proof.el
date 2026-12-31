;;; tel-proof.el --- Proofs as s-expressions -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; A proof is one tactic, such as (omega), or a list of tactics.  Names
;; in a tactic are Lisp names: of declared functions, of earlier
;; theorems, and of what the proof itself has introduced.  Everything
;; else of Lean is reached through (lean "...").
;;
;; Nothing here is trusted; the kernel checks whatever comes out.

;;; Code:

(require 'tel-translate)

(defvar tel--current-statement nil "The :prop of the theorem being proved.")
(defvar tel--theorem-facts nil
  "Theorems so far, as an alist of (SYMBOL LEAN-NAME . ARG-TYPES).")

;;;; Lines

;; A proof line is (TEXT POS EXACT MESSAGE HINT): text with indentation,
;; followed by the end of an origin as in tel-read.el.

(defun tel--line-text (indent text)
  "Return TEXT indented by INDENT spaces."
  (concat (make-string indent ?\s) text))
(tel-declare tel--line-text ((indent nat) (text string)) :returns string)

(tel-theorem line-text-zero ()
  :prop (equal (tel--line-text 0 "x") "x")
  :by (simp tel--line-text))

(tel-theorem line-text-two ()
  :prop (equal (tel--line-text 2 "x") "  x")
  :by (decide))

(defmacro tel--line (form indent text &optional hint)
  "Return a proof line with TEXT at INDENT that comes from FORM."
  `(list (tel--line-text ,indent ,text)
         (or (tel--find-pos ,form) tel--form-pos) nil nil ,hint))

(defun tel--string-lines-1 (lines offset pos source clear)
  "Map LINES at OFFSET in SOURCE after POS, while CLEAR holds."
  (if (null lines) nil
    (let* ((line (car lines))
           (line-chars (string-to-list line))
           (here (+ pos 1 offset))
           (prefix (take (length line-chars) (nthcdr offset source)))
           (matched (and clear (equal prefix line-chars)))
           (next (if matched (+ offset (length line-chars)) offset))
           (next-clear
            (if matched
                (if (< next (length source))
                    (equal (nth next source) 10)
                  nil)
              nil))
           (next-offset (if next-clear (+ next 1) next)))
      (cons (cons line (and matched here))
            (tel--string-lines-1 (cdr lines) next-offset pos source next-clear)))))
(tel-declare tel--string-lines-1
  ((lines (list string)) (offset nat) (pos nat) (source (list nat)) (clear bool))
  :returns (list (cons string (or null nat)))
  :termination-by (length lines))

(tel-theorem string-lines-1-nil
    ((offset nat) (pos nat) (source (list nat)) (clear bool))
  :prop (null (tel--string-lines-1 nil offset pos source clear))
  :by (simp tel--string-lines-1))

(defun tel--string-lines (string pos source)
  "Split STRING, whose opening quote is at POS, into source lines.
SOURCE is the source text after POS as characters.  Return a list of
(TEXT . POSITION).  The position is that of the first character of TEXT,
or nil if escapes make it unclear."
  (tel--string-lines-1 (split-string string "\n") 0 pos (string-to-list source) t))
(tel-declare tel--string-lines
  ((string string) (pos nat) (source string))
  :returns (list (cons string (or null nat))))

(defun tel--dedent-width (text)
  "Return the number of leading blanks in TEXT."
  (- (length text) (length (string-trim-left text))))
(tel-declare tel--dedent-width ((text string)) :returns nat)

(tel-theorem dedent-width-within ((text string))
  :prop (<= (tel--dedent-width text) (length text))
  :by ((unfold tel--dedent-width)
       (have h :from (apply-fact Tel.Str.trimLeft_length text))
       (omega)))

(tel-theorem dedent-width-nonnegative ((text string))
  :prop (<= 0 (tel--dedent-width text))
  :by ((unfold tel--dedent-width)
       (have h :from (apply-fact Tel.Str.trimLeft_length text))
       (omega)))

(tel-theorem dedent-width-empty ()
  :prop (equal (tel--dedent-width "") 0)
  :by ((unfold tel--dedent-width) (simp)))

(tel-theorem dedent-width-examples ()
  :prop (and (equal (tel--dedent-width "abc") 0)
             (equal (tel--dedent-width "  abc") 2)
             (equal (tel--dedent-width " \tabc") 2)
             (equal (tel--dedent-width "   ") 3))
  :by (decide))

(defun tel--dedent-common (lines)
  "Return the smallest indentation width of non-blank LINES, or nil."
  (if (null lines) nil
    (let* ((text (car (car lines)))
           (rest (tel--dedent-common (cdr lines)))
           (width (tel--dedent-width text)))
      (if (string-empty-p (string-trim text))
          rest
        (if (null rest) width (min rest width))))))
(tel-declare tel--dedent-common
  ((lines (list (cons string (or null nat))))) :returns (or null nat)
  :termination-by (length lines))

(defun tel--dedent-line (line common)
  "Remove up to COMMON spaces from LINE."
  (let* ((text (car line))
         (pos (cdr line))
         (n (min (or common 0) (length text))))
    (cons (substring text n) (and pos (+ pos n)))))
(tel-declare tel--dedent-line
  ((line (cons string (or null nat))) (common (or null nat)))
  :returns (cons string (or null nat)))

(defun tel--dedent-lines (lines common)
  "Remove up to COMMON spaces from each of LINES."
  (if (null lines) nil
    (cons (tel--dedent-line (car lines) common)
          (tel--dedent-lines (cdr lines) common))))
(tel-declare tel--dedent-lines
  ((lines (list (cons string (or null nat)))) (common (or null nat)))
  :returns (list (cons string (or null nat)))
  :termination-by (length lines))

(defun tel--dedent (lines)
  "Remove the indentation that LINES share, not counting the first line."
  (if (null lines) nil
    (let* ((line (car lines))
           (first (tel--dedent-width (car line)))
           (rest (tel--dedent-lines (cdr lines)
                                    (tel--dedent-common (cdr lines)))))
      (cons (tel--dedent-line line first) rest))))
(tel-declare tel--dedent
  ((lines (list (cons string (or null nat)))))
  :returns (list (cons string (or null nat))))

(tel-theorem dedent-common-nil ()
  :prop (null (tel--dedent-common nil))
  :by (simp tel--dedent-common))

(tel-theorem dedent-lines-nil ((common (or null nat)))
  :prop (null (tel--dedent-lines nil common))
  :by (simp tel--dedent-lines))

(tel-theorem dedent-empty ()
  :prop (null (tel--dedent nil))
  :by (simp tel--dedent))

(tel-theorem dedent-lines-length
    ((lines (list (cons string (or null nat)))) (common (or null nat)))
  :prop (equal (length (tel--dedent-lines lines common)) (length lines))
  :by ((induction lines
         (nil (simp tel--dedent-lines))
         ((cons line rest ih)
          (simp)
          (rw (tel--dedent-lines (cons line rest) common))
          (simp)
          (rw ih)))))

(tel-theorem dedent-line-length
    ((line (cons string (or null nat))) (common (or null nat)))
  :prop (<= (length (car (tel--dedent-line line common))) (length (car line)))
  :by ((unfold tel--dedent-line) (simp) (omega)))

(tel-theorem dedent-line-empty ((common (or null nat)))
  :prop (equal (tel--dedent-line (cons "" nil) common)
               (cons "" nil))
  :by ((unfold tel--dedent-line) (simp)))

(tel-theorem dedent-length ((lines (list (cons string (or null nat)))))
  :prop (equal (length (tel--dedent lines)) (length lines))
  :by ((cases lines
         (nil (simp tel--dedent))
         ((cons line rest)
          (unfold tel--dedent)
          (simp)
          (rw (dedent-lines-length rest (tel--dedent-common rest)))))))

(defun tel--lean-lines (string after indent)
  "Return STRING, Lean tactics, as proof lines at INDENT.
AFTER is the symbol that comes before the string in the source."
  (when (string-blank-p string) (tel--fail after "there is no Lean text here"))
  (let ((quote-pos (save-excursion
                     (goto-char (+ (symbol-with-pos-pos after)
                                   (length (symbol-name (bare-symbol after)))))
                     (forward-comment (point-max))
                     (point))))
    (cl-loop for (text . pos) in
             (tel--dedent
              (tel--string-lines string quote-pos
                                 (buffer-substring-no-properties (1+ quote-pos)
                                                                 (point-max))))
             collect (list (if (string-blank-p text) ""
                             (concat (make-string indent ?\s) text))
                           (or pos quote-pos) (and pos indent) nil nil))))

;;;; Facts

;; What a proof introduces is in the environment like any variable;
;; hypotheses have the type `proof'.

(defun tel--lookup-fact (form env)
  "Return (KIND LEAN-NAME . DATA) for the symbol FORM in ENV, or nil.
KIND is hypothesis, variable, function, theorem or rule.  A rule of a
relation is used as a theorem that takes the rule's variables."
  (when-let* (((and form (symbolp form)))
              (symbol (bare-symbol form)))
    (if-let* ((local (cdr (assq symbol env))))
        (cond
         ((eq (car local) 'proof) (list 'hypothesis (cdr local)))
         ((and (consp (car local)) (eq (car (car local)) 'local-theorem))
          (cl-list* 'theorem (cdr local) (cdr (car local))))
         (t (list 'variable (cdr local))))
      (if-let* ((fn (cdr (assq symbol tel--functions))))
          (cons 'function (cons (tel-function-lean-name fn) fn))
        (if-let* ((theorem (cdr (assq symbol tel--theorem-facts))))
            (cons 'theorem theorem)
          (cl-loop for (_ . r) in tel--relations
                   for rule = (assq symbol (tel-relation-rules r))
                   when rule
                   return (cl-list* 'theorem
                                    (format "%s.%s" (tel-relation-lean-name r) (cadr rule))
                                    (unless (tel-relation-types r) (cddr rule)))))))))

(defun tel--unknown-fact-message (shown)
  "Return the error message for unknown fact text SHOWN."
  (format "%s is not a declared function, an earlier theorem or a hypothesis; \
for a name in Lean write (lean \"...\")" shown))
(tel-declare tel--unknown-fact-message ((shown string)) :returns string)

(tel-theorem unknown-fact-message-prefix ((shown string))
  :prop (string-prefix-p shown (tel--unknown-fact-message shown))
  :by ((unfold tel--unknown-fact-message) (simp)))

(defun tel--fact-argument (arg type env)
  "Translate ARG, given to a theorem that wants TYPE there, in ENV.
TYPE is nil if it is not known."
  (cond
   ((eq arg '_) "_")
   ((eq type 'prop) (tel--at (tel--prop arg env) 1024))
   ((eq (car-safe type) 'function)
    (tel--at (tel--function arg env (nth 1 type) (nth 2 type)) 1024))
   (type (tel--at (tel--ascribe (tel--term arg env type)) 1024))
   ((or (memq (car-safe arg) '(lean apply-fact use-lean if-pos if-neg))
        (memq (car (tel--lookup-fact (or (car-safe arg) arg) env)) '(hypothesis theorem)))
    (tel--fact arg env t))
   (t (tel--at (tel--ascribe (tel--term arg env nil)) 1024))))

(defun tel--fact (form env &optional nested)
  "Return the Lean text of the fact FORM in ENV.
A fact is a name, a theorem or hypothesis applied to arguments, a call of
a declared function, which stands for the definition at that call, or raw
Lean.  If NESTED, the text can be used as an argument."
  (cl-flet ((wrap (text) (if nested (format "(%s)" text) text)))
    (pcase form
      ((pred symbolp)
       (pcase (tel--lookup-fact form env)
         ('nil (tel--fail form (tel--unknown-fact-message (tel--show form))))
         (`(variable . ,_)
          (tel--fail form "%s is a variable, not a fact" (tel--show form)))
         (`(,_ ,name . ,_) name)))
      (`(lean ,(and (pred stringp) text)) (wrap text))
      (`(,(or 'apply-fact 'use-lean)
        ,(and (or (pred symbolp) (pred stringp)) name) . ,args)
       (let ((text (if (stringp name) name (symbol-name (bare-symbol name)))))
         (unless (string-match-p "\\`[^ \t\n()]+\\'" text)
           (tel--fail (or (and (consp form) (cadr form)) form) "not a Lean name: %s" text))
         (wrap (string-join
                (cons text (cl-loop for a in args
                                    collect (tel--fact-argument a nil env)))
                " "))))
      (`(literal-length ,(and (pred stringp) literal))
       (tel--proper-list form)
       (tel--nargs form 1 1)
       (wrap (format "show String.length %s = %d from by decide"
                     (tel--lean-string literal form) (length literal))))
      (`(,(and op (or 'if-pos 'if-neg)) ,h)
       (wrap (format "(if_%s %s)"
                     (if (eq (bare-symbol op) 'if-pos) "pos" "neg")
                     (tel--fact-argument h nil env))))
      (`(,(and (pred symbolp) head) . ,args)
       (tel--proper-list form)
       (pcase (tel--lookup-fact head env)
         (`(function ,name . ,fn)
          (tel--nargs form (length (tel-function-args fn)) (length (tel-function-args fn)))
          (wrap (string-join
                 (cons (concat name ".eq_def")
                       (cl-loop for a in args for (_ . type) in (tel-function-args fn)
                                collect (tel--fact-argument a type env)))
                 " ")))
         (`(,(and kind (or 'theorem 'hypothesis)) ,name . ,types)
          (wrap (string-join
                 (cons name (cl-loop for a in args for i from 0
                                     collect (tel--fact-argument
                                              a (and (eq kind 'theorem) (nth i types)) env)))
                 " ")))
         (_ (tel--fail head (tel--unknown-fact-message (tel--show head))))))
      (_ (tel--fail form "not a fact: %s" (tel--show form))))))

(defconst tel--fact-bundles
  '((mod (Tel.Arith.emod_bounds Tel.Arith.fmod_emod) (Tel.Arith.fmod_emod))
    (* (Tel.Arith.mul_le_mul_of_le_left Tel.Arith.mul_le_mul_of_le_right Tel.Arith.mul_pos
        Tel.Arith.int_mul_nonneg Tel.Arith.int_mul_nonneg_of_nonpos
        Tel.Arith.int_mul_pos Tel.Arith.int_sq_nonneg
        Tel.Arith.int_mul_le_mul_of_le_left Tel.Arith.int_mul_le_mul_of_le_right
        Tel.Arith.int_sq_le_sq Tel.Arith.int_le_nat_mul
        Tel.Arith.int_natCast_nonneg Tel.Arith.int_natCast_one Tel.Arith.int_natCast_le
        Tel.Arith.mul_add Tel.Arith.add_mul Tel.Arith.mul_sub_left_distrib)
       nil)
    (abs (Tel.Arith.int_natAbs_nonneg Tel.Arith.int_natAbs_of_nonneg
          Tel.Arith.int_natAbs_of_nonpos)
         (Tel.Arith.int_natAbs_of_nonneg Tel.Arith.int_natAbs_of_nonpos))
    (/ (Tel.Arith.mul_div_left Tel.Arith.mul_div_right Tel.Arith.div_lt Tel.Arith.div_le
        Tel.Arith.div_mul_le Tel.Arith.div_lt_of_lt_mul Tel.Arith.le_div_iff_mul_le
        Tel.Arith.div_le_of_le_mul Tel.Arith.div_le_of_le_mul_comm)
       (Tel.Arith.mul_div_left Tel.Arith.mul_div_right))
    (min (Tel.Arith.min_le_left Tel.Arith.min_le_right Tel.Arith.le_min
          Tel.Arith.min_eq_left Tel.Arith.min_eq_right)
         (Tel.Arith.min_eq_left Tel.Arith.min_eq_right))
    (max (Tel.Arith.le_max_left Tel.Arith.le_max_right Tel.Arith.max_le)
         nil)
    (- (Tel.Arith.sub_le Tel.Arith.sub_add_cancel Tel.Arith.le_sub_iff_add_le
        Tel.Arith.sub_eq_zero_of_le)
       (Tel.Arith.sub_le Tel.Arith.sub_add_cancel Tel.Arith.sub_eq_zero_of_le))
    (% (Tel.Arith.dvd_iff_mod Nat.mod_lt)
       (Nat.mod_self Nat.zero_mod Nat.mod_one))
    (divides (Tel.Arith.dvd_trans Tel.Arith.dvd_mul_left Tel.Arith.dvd_mul_right
              Tel.Arith.le_of_dvd Tel.Arith.euclid Nat.dvd_refl Nat.dvd_zero)
             (Nat.dvd_mul_left Nat.dvd_mul_right Nat.dvd_refl Nat.dvd_zero))
    (nth (Tel.Arith.getD_mem) nil)
    (seq-filter (List.mem_filter List.filter_eq_nil_iff) (List.mem_filter List.filter_eq_nil_iff))
    (seq-remove (List.mem_filter List.filter_eq_nil_iff) (List.mem_filter List.filter_eq_nil_iff))
    (cl-gcd (Tel.Arith.gcd_facts Tel.Arith.dvd_gcd Tel.Arith.euclid)
            (Nat.gcd_self Nat.gcd_zero_left Nat.gcd_zero_right)))
  "What Lean knows of operations, as (NAME GRIND-FACTS SIMP-FACTS).
In grind and simp, the name of the operation stands for these.")

(defun tel--bundle-facts (fact op)
  "Return Lean text for what is known of the operation FACT, or nil.
OP is the tactic that uses it."
  (when-let* ((bundle (and (symbolp fact) fact
                           (not (memq (bare-symbol fact) tel--file-functions))
                           (assq (bare-symbol fact) tel--fact-bundles))))
    (string-join
     (mapcar #'symbol-name
             (or (if (memq op '(grind grind-more)) (nth 1 bundle) (nth 2 bundle))
                 (tel--fail fact "simp cannot use %s; try grind" (tel--show fact))))
     ", ")))

(defun tel--property-facts (fact op)
  "Return Lean text for all that Lean knows of the property FACT.
Return nil if FACT is not a property.  OP is the tactic that uses it;
`grind-more' stands for grind with everything there is."
  (if-let* ((text (tel--bundle-facts fact op))) text
  (when-let* ((property (and (symbolp fact) (tel--property fact))))
    (string-join
     (mapcar #'symbol-name
             (or (pcase op
                   ('grind (nth 3 property))
                   ('grind-more (append (nth 3 property) (nth 4 property)))
                   (_ (nth 5 property)))
                 (tel--fail fact "simp cannot use %s; try grind" (tel--show fact))))
     ", "))))

(defconst tel--omega-bundles '(* / min max -)
  "Arithmetic facts that `omega` falls back to `grind` with.")

(defun tel--join-facts (facts)
  "Return the Lean fact names FACTS joined for a tactic."
  (string-join facts ", "))
(tel-declare tel--join-facts ((facts (list string))) :returns string)

(tel-theorem join-facts-empty ()
  :prop (equal (tel--join-facts nil) "")
  :by (simp tel--join-facts))

(tel-theorem join-facts-single ((fact string))
  :prop (equal (tel--join-facts (list fact)) fact)
  :by (simp tel--join-facts))

(tel-theorem join-facts-two ((a string) (b string))
  :prop (equal (tel--join-facts (list a b)) (concat a ", " b))
  :by ((unfold tel--join-facts) (simp)))

(tel-theorem join-facts-three ((a string) (b string) (c string))
  :prop (equal (tel--join-facts (list a b c)) (concat a ", " (concat b ", " c)))
  :by ((unfold tel--join-facts) (simp)))

(defun tel--fact-list (facts env &optional rewrite op)
  "Return the Lean text for the list FACTS in ENV; it is empty for none.
If REWRITE, an entry (<- FACT) uses FACT from right to left.  OP is the
tactic if it can use a list property as a fact."
  (if (null facts) ""
    (format " [%s]"
            (mapconcat
             (lambda (f)
               (pcase f
                 ((pred vectorp)
                  (tel--fail f "facts take no square brackets; write %s"
                             (mapconcat #'tel--show f " ")))
                 ((and `(<- ,g) (guard rewrite)) (concat "← " (tel--fact g env)))
                 ((and (guard op) (guard (not (tel--lookup-fact f env)))
                       (let (and text (pred identity)) (tel--property-facts f op)))
                  text)
                 (_ (tel--fact f env))))
             facts ", "))))

;;;; Tactics

(defconst tel--plain-tactics
  '((rfl . "rfl") (trivial . "trivial") (assumption . "assumption")
    (contradiction . "contradiction") (exfalso . "exfalso") (decide . "first | decide | decide +kernel")
    (constructor . "constructor") (left . "left") (right . "right")
    (split . "split") (congr . "congr") (same-eval . "same_eval"))
  "Tactics without arguments.")

(defconst tel--compound-tactics
  '(intro induction cases simp simp-only grind omega rw unfold exact apply exists
    have all-goals goal lean by-cases split obtain subst revert funext show simpa
    simp-all fun-induction fun-cases mutual-induction generalize hole
    if-true if-false inject change norm no-unfold loop-induction let abbrev unfold-calls)
  "Tactics that `tel--tactic' treats one by one.")

(defun tel--proof (form env where)
  "Return proof lines for the proof FORM in ENV; blame WHERE if it is empty."
  (tel--tactics (tel--tactic-list form where) env 2))

(defun tel--tactic-list (form where)
  "Return FORM, one tactic or a list of them, as a list.
Blame WHERE if there is none."
  (unless (and (consp form) (proper-list-p form))
    (tel--fail where "expected a tactic such as (omega), or a list of them"))
  (if (consp (car form)) form (list form)))

(defun tel--tactics (forms env indent)
  "Return proof lines at INDENT for the tactics FORMS, starting in ENV."
  (let ((tel--sides nil) (tel--context nil) (tel--in-statement t))
    (cl-loop for form in forms
             append (pcase-let ((`(,lines . ,after) (tel--tactic form env indent)))
                      (setq env after)
                      lines))))

(defun tel--introduce (form type env)
  "Bind the name in FORM as a TYPE in ENV.
Return (ENV . LEAN-NAME).  An underscore binds nothing."
  (if (and (symbolp form) form (eq (bare-symbol form) '_)) (cons env "_")
    (let* ((symbol (tel--check-local form))
           (name (tel--fresh symbol env)))
      (cons (cons (cons symbol (cons type name)) env) name))))

(defun tel--statement-variables (statement)
  "Return an alist of (SYMBOL . TYPE) for the variables that STATEMENT binds.
A name bound with two different types is left out."
  (let (found)
    (cl-labels ((walk (x)
                  (when (consp x)
                    (pcase x
                      (`(,(or 'forall 'exists '∀ '∃) ,(and vars (pred proper-list-p)) . ,_)
                       (dolist (v vars)
                         (when (and (eql (proper-list-p v) 2) (symbolp (car v)) (car v))
                           (let ((type (ignore-errors (tel--parse-type (cadr v) t)))
                                 (symbol (bare-symbol (car v))))
                             (push (cons symbol type) found))))))
                    (while (consp x) (walk (pop x))))))
      (walk statement))
    (cl-loop for (symbol . type) in found
             when (and type (cl-every (lambda (f) (or (not (eq (car f) symbol))
                                                     (equal (cdr f) type)))
                                      found))
             collect (cons symbol type))))

(defun tel--typed-name (form)
  "Return (NAME . TYPE) for FORM, which is NAME or (NAME TYPE).
A plain name takes the type of the variable of that name in the theorem's
statement; otherwise it stands for a hypothesis."
  (pcase form
    (`(,name ,type) (cons name (tel--parse-type type t)))
    (_ (cons form (or (and form (symbolp form)
                           (cdr (assq (bare-symbol form)
                                      (tel--statement-variables tel--current-statement))))
                      'proof)))))

(defun tel--introduce-all (forms env)
  "Bind the names in FORMS in ENV; return (ENV . LEAN-NAMES)."
  (let (names)
    (dolist (f forms)
      (pcase-let* ((`(,name . ,type) (tel--typed-name f))
                   ;; A plain name of a variable that is known keeps its type.
                   (type (or (and (eq type 'proof) (symbolp f) f
                                  (let ((known (cadr (assq (bare-symbol f) env))))
                                    (and known (not (eq known 'proof)) known)))
                             type))
                   (`(,inner . ,lean) (tel--introduce name type env)))
        (setq env inner)
        (push lean names)))
    (cons env (nreverse names))))

(defun tel--pattern (form env)
  "Bind the names in the pattern FORM in ENV; return (ENV . LEAN-TEXT).
A pattern is a name, a typed name (NAME TYPE), or a list of patterns for
the parts of a value."
  (if (or (not (consp form))
          (and (eql (proper-list-p form) 2) (symbolp (car form))
               (ignore-errors (tel--parse-type (cadr form) t))))
      (pcase-let ((`(,inner . ,names) (tel--introduce-all (list form) env)))
        (cons inner (car names)))
    (let ((parts (cl-loop for f in (tel--proper-list form)
                          collect (pcase-let ((`(,inner . ,text) (tel--pattern f env)))
                                    (setq env inner)
                                    text))))
      (cons env (format "⟨%s⟩" (string-join parts ", "))))))

(defun tel--split-options (args allowed)
  "Return (POSITIONAL . OPTIONS) for the tactic arguments ARGS.
OPTIONS is as for `tel--options'; it can only use the keys ALLOWED."
  (let ((positional (cl-loop while (and args (not (and (symbolp (car args)) (car args)
                                                       (keywordp (bare-symbol (car args))))))
                             collect (pop args))))
    (cons positional (tel--options (car args) args allowed))))

(defun tel--location (options env)
  "Return the Lean text for :at in OPTIONS, which names hypotheses in ENV."
  (pcase (cdr (assq :at options))
    ('nil "")
    (`(,key . ,where)
     (cond
      ((and (symbolp where) (eq (bare-symbol where) '*)) " at *")
      (t (concat " at "
                 (mapconcat (lambda (h)
                              (pcase (tel--lookup-fact h env)
                                (`(hypothesis ,name) name)
                                (_ (tel--fail (if h h key) "%s is not a hypothesis"
                                              (tel--show h)))))
                            (if (listp where) where (list where)) " ")))))))

(defun tel--simp-hint (facts)
  "Return advice about FACTS, a list, in case simp runs out of time."
  (when-let* ((f (cl-find-if (lambda (f)
                               (when-let* (((symbolp f))
                                           (fn (cdr (assq (bare-symbol f) tel--functions))))
                                 (tel-function-recursive fn)))
                             facts)))
    (format "simp can unfold the recursive %s without end; name the call to unfold, \
as in (simp (%s ...)), or use grind" (tel--show f) (tel--show f))))

(defun tel--case (form type env indent induction)
  "Translate the case FORM for a value of TYPE at INDENT.
ENV no longer holds that value.  TYPE is nil for a hypothesis.
INDUCTION permits an induction hypothesis after the fields."
  (unless (and (consp form) (proper-list-p form) (cdr form))
    (tel--fail form "a case needs a constructor and a tactic: %s" (tel--show form)))
  (let* ((head (car form))
         (names (and (consp head) (cdr (tel--proper-list head))))
         (symbol (if (consp head) (car head) head))
         (known (tel--constructors type))
         (constructor
          (cond ((not (symbolp symbol)) nil)
                (type (cdr (assq (and symbol (bare-symbol symbol)) known)))
                (symbol (list (tel-lean-name (bare-symbol symbol)))))))
    (unless constructor
      (tel--fail form "%s is not a constructor here%s" (tel--show symbol)
                 (if known (format "; expected %s"
                                   (mapconcat (lambda (c) (symbol-name (car c))) known " or "))
                   "")))
    (when (and type (> (length names)
                       (+ (length (cdr constructor))
                          ;; One hypothesis for each part of the same type.
                          (if induction (cl-count type (cdr constructor) :test #'equal) 0))))
      (tel--fail form "too many names in %s" (tel--show head)))
    (let ((lean-names
           (cl-loop for n in names for i from 0
                    collect (pcase-let ((`(,inner . ,name)
                                         (tel--introduce n (or (nth i (cdr constructor)) 'proof)
                                                         env)))
                              (setq env inner)
                              name))))
      (cons (tel--line form indent
                       (format "| %s =>" (string-join (cons (car constructor) lean-names) " ")))
            (tel--tactics (cdr form) env (+ indent 2))))))

(defun tel--cases-on-term (form env indent)
  "Translate (cases TERM [:as NAME] CASE...) in ENV at INDENT.
NAME is the equation between TERM and the constructor of each case."
  (pcase-let* ((`(,_ ,term . ,rest) form)
               (type (tel--infer term env))
               (name (and (symbolp (car rest)) (car rest)
                          (eq (bare-symbol (car rest)) :as)
                          (progn (pop rest) (list (pop rest)))))
               (`(,inner . ,names) (tel--introduce-all name env)))
    (unless (tel--constructors type)
      (tel--fail form "no cases are known for the type %s" (tel--type-name type)))
    (unless rest (tel--fail form "cases needs its cases"))
    (cons (cons (tel--line form indent
                           (format "cases %s%s with"
                                   (if names (concat (car names) " : ") "")
                                   (tel--at (tel--term term env type) 0)))
                (cl-loop for c in rest append (tel--case c type inner indent nil)))
          env)))

(defun tel--branches (form cases env indent)
  "Return lines for CASES of FORM, each (NAMES TACTIC...), one per goal.
NAMES is a name or a list of names for what the goal has gained."
  (cl-loop for c in cases
           append (progn
                    (unless (and (consp c) (proper-list-p c) (cdr c))
                      (tel--fail (if c c form) "expected (NAMES TACTIC...), got %s"
                                 (tel--show c)))
                    (pcase-let ((`(,inner . ,names)
                                 (tel--introduce-all
                                  (if (listp (car c)) (car c) (list (car c))) env)))
                      (cons (tel--line c indent
                                       (string-join `("next" ,@names "=>") " "))
                            (tel--tactics (cdr c) inner (+ indent 2)))))))

(defun tel--by-cases-on-prop (form env indent)
  "Translate (by-cases NAME PROP (t TACTIC...) (nil TACTIC...))."
  (pcase form
    (`(,_ ,name ,prop . ,(and cases (or `((t . ,_) (nil . ,_)) `((nil . ,_) (t . ,_)))))
     (pcase-let ((`(,inner . ,lean) (tel--introduce name 'proof env))
                 (text (tel--at (tel--prop prop env) 0)))
       (cons (cons (tel--line form indent (format "by_cases %s : %s" lean text))
                   (cl-loop for key in '(t nil)
                            for c = (assq key cases)
                            do (unless (cdr c) (tel--fail form "a case needs a tactic"))
                            collect (tel--line c indent "·")
                            append (tel--tactics (cdr c) inner (+ indent 2))))
             env)))
    (_ (tel--fail form "expected (by-cases NAME PROP (t TACTIC...) (nil TACTIC...))"))))

(defun tel--rule-case (form relation env indent induction)
  "Translate the case FORM for a rule of RELATION at INDENT, in ENV.
A case is (RULE TACTIC...) or ((RULE NAME...) TACTIC...).  The names are
those of the rule's variables, then of its premises; with INDUCTION, an
induction hypothesis follows each premise about RELATION."
  (let* ((head (car-safe form))
         (symbol (if (consp head) (car head) head))
         (rule (and (symbolp symbol) symbol
                    (assq (bare-symbol symbol) (tel-relation-rules relation)))))
    (unless (and rule (proper-list-p form) (cdr form))
      (tel--fail (if (consp form) form relation)
                 "%s is not a rule of %s; expected %s" (tel--show symbol) (tel-relation-name relation)
                 (mapconcat (lambda (r) (symbol-name (car r))) (tel-relation-rules relation) " or ")))
    (ignore induction)
    (let ((names (cl-loop for n in (cdr-safe head) for i from 0
                          collect (pcase-let ((`(,inner . ,lean)
                                               (tel--introduce n (or (nth i (cddr rule)) 'proof) env)))
                                    (setq env inner)
                                    lean))))
      (cons (tel--line form indent (format "| %s =>" (string-join (cons (cadr rule) names) " ")))
            (tel--tactics (cdr form) env (+ indent 2))))))

(defun tel--case-relation (case)
  "Return the relation whose rule CASE names, or nil."
  (let ((symbol (if (consp (car-safe case)) (caar case) (car-safe case))))
    (and (symbolp symbol) symbol
         (cl-loop for (_ . r) in tel--relations
                  when (assq (bare-symbol symbol) (tel-relation-rules r)) return r))))

(defun tel--by-cases (form env indent)
  "Translate the induction or cases FORM in ENV at INDENT."
  (pcase-let* ((`(,op ,target . ,rest) form)
               (induction (eq op 'induction))
               (`(,kind ,name) (seq-take (tel--lookup-fact target env) 2))
               (generalizing nil))
    (when (and induction (symbolp (car rest)) (eq (bare-symbol (car rest)) :generalizing))
      (setq generalizing
            (mapcar (lambda (v)
                      (pcase (tel--lookup-fact v env)
                        (`(,(or 'variable 'hypothesis) ,n) n)
                        (_ (tel--fail v "%s is not a variable here" (tel--show v)))))
                    (tel--proper-list (cadr rest)))
            rest (cddr rest)))
    (unless (memq kind '(variable hypothesis))
      (tel--fail form "%s is not a variable or a hypothesis here" (tel--show target)))
    (unless (or rest (and (eq kind 'hypothesis) (not induction)))
      (tel--fail form "%s needs its cases" (tel--show op)))
    (let ((type (and (eq kind 'variable) (cadr (assq (bare-symbol target) env))))
          (inner (assq-delete-all (bare-symbol target) (copy-sequence env))))
      (when (and (eq kind 'variable) (not (tel--constructors type)))
        (tel--fail form "no cases are known for the type %s" (tel--type-name type)))
      (if (null rest)
          ;; No rule gives this hypothesis, so there is nothing to prove.
          (cons (list (tel--line form indent (format "cases %s" name))) env)
        (cons (cons (tel--line form indent
                               (format "%s %s%s with" (bare-symbol op) name
                                       (if generalizing
                                           (concat " generalizing "
                                                   (string-join generalizing " "))
                                         "")))
                    (let ((relation (and (eq kind 'hypothesis)
                                         (cl-some #'tel--case-relation rest))))
                      (cl-loop for c in rest
                               append (if relation
                                          (tel--rule-case c relation inner indent induction)
                                        (tel--case c type inner indent induction)))))
              env)))))

(cl-defun tel--have (form env indent)
  "Translate the have FORM in ENV at INDENT.
Besides (have [NAME] PROP :by PROOF) and (have [NAME] :from FACT),
\(have (NAME (VAR TYPE)...) PROP :by PROOF) makes a local theorem."
  (pcase-let* ((`(,args . ,options) (tel--split-options (cdr form) '(:by :from)))
               (by (cdr (assq :by options)))
               (from (cddr (assq :from options)))
               (name (if (cdr args) (car args) nil))
               (prop (car (last args))))
    (when (and from (not by) (null (cdr args)))
      (pcase-let ((`(,inner . ,bound) (tel--introduce (or (car args) 'this) 'proof env)))
        (cl-return-from tel--have
          (cons (list (tel--line form indent
                                 (format "have %s := %s" bound (tel--fact from env))))
                inner))))
    ;; A local theorem with parameters: (have (aux (n nat)...) PROP :by PROOF).
    (when (and (consp (car-safe args)) (symbolp (car (car args)))
               (proper-list-p (cdr (car args)))
               (cl-every (lambda (b)
                           (and (consp b) (proper-list-p b) (= (length b) 2)
                                (symbolp (car b))))
                         (cdr (car args))))
      (pcase-let* ((head (car args))
                   (symbol (tel--check-local (car head)))
                   (bindings (cdr head))
                   (prop (cadr args)))
        (unless (and (proper-list-p bindings) (proper-list-p args)
                     (= (length args) 2) by (not from))
          (tel--fail form "expected (have (NAME (VAR TYPE)...) PROP :by PROOF)"))
        (pcase-let* ((`(,inner . ,binders) (tel--bind-args bindings env t))
                     (arg-types (cl-loop for b in bindings
                                         collect (car (cdr (assq (bare-symbol (car b)) inner)))))
                     (names (cl-loop for b in bindings
                                     collect (cddr (assq (bare-symbol (car b)) inner))))
                     (text (tel--at (tel--prop prop inner) 0))
                     (body (tel--tactics (tel--tactic-list (cdr by) (car by))
                                         inner (+ indent 2)))
                     (lean (tel--fresh symbol env))
                     (outer (cons (cons symbol (cons (cons 'local-theorem arg-types) lean)) env)))
          (cl-return-from tel--have
            (cons (append
                   (list (tel--line form indent
                                    (format "have %s : %s%s := by"
                                            lean (tel--binder-context binders) text)))
                   (when names
                     (list (tel--line form indent
                                      (concat "  intro " (string-join names " ")))))
                   body)
                  outer)))))
    (unless (and (<= 1 (length args) 2) by (not from))
      (tel--fail form "expected (have [NAME] PROP :by PROOF) or (have [NAME] :from FACT)"))
    (let ((text (tel--at (tel--prop prop env) 0))
          (body (tel--tactics (tel--tactic-list (cdr by) (car by)) env (+ indent 2)))
          (bound (tel--introduce (or name 'this) 'proof env)))
      (cons (cons (tel--line form indent
                             (format "have %s : %s := by" (cdr bound) text))
                  body)
            (car bound)))))

(defun tel--fun-induction-lines (form op name fn args cases env indent)
  "Return proof lines for OP of the function NAME, whose struct is FN.
ARGS are the call arguments, CASES its branches, at INDENT in ENV."
  (let ((text (string-join
               (cons (if (eq op 'fun-cases) "fun_cases" "fun_induction")
                     (cons name (cl-loop for a in args for (_ . type) in (tel-function-args fn)
                                         collect (tel--fact-argument a type env))))
               " ")))
    (if (null cases)
        (list (tel--line form indent text))
      ;; Lean calls the cases case1, case2 ..., in the order of the branches.
      ;; Each names the arguments that change, then the conditions of its
      ;; branch, then its induction hypotheses.
      (cons (tel--line form indent (concat text " with"))
            (cl-loop
             for c in cases for i from 1
             append (progn
                      (unless (and (consp c) (proper-list-p c) (listp (car c)) (cdr c))
                        (tel--fail (if c c form) "expected ((NAME...) TACTIC...), got %s"
                                   (tel--show c)))
                      (pcase-let ((`(,inner . ,names) (tel--introduce-all (car c) env)))
                        (cons (tel--line c indent
                                         (string-join `("|" ,(format "case%d" i) ,@names "=>")
                                                      " "))
                              (tel--tactics (cdr c) inner (+ indent 2))))))))))

(defun tel--loop-induction (form env indent)
  "Translate (loop-induction (F ARG...) :invariant (lambda PARAMS PROP) CASES...).
It proves the invariant by functional induction on all arguments as variables
of the theorem, then applies it to the actual initial arguments ARG, which
are not generalized away."
  (pcase form
    (`(,_ ,(and call (pred consp)) :invariant (lambda ,params ,body) . ,cases)
     (pcase-let* ((`(,f . ,args) call)
                  (found (tel--lookup-fact f env))
                  (fn (pcase found
                        (`(function ,_ . ,fn) fn)
                        (_ (tel--fail form "%s is not a declared function" (tel--show f))))))
       (when (cdr (tel-function-group fn))
         (tel--fail form "%s is mutually recursive; use (mutual-induction %s)"
                    (tel--show f) (tel--show f)))
       (unless (and (proper-list-p params) (proper-list-p args)
                    (= (length params) (length (tel-function-args fn)))
                    (= (length args) (length (tel-function-args fn))))
         (tel--fail form "the invariant takes %d parameters and the call has %d arguments, but %s takes %d"
                    (if (proper-list-p params) (length params) 0)
                    (if (proper-list-p args) (length args) 0)
                    (tel--show f) (length (tel-function-args fn))))
       (when cases
         (unless (proper-list-p cases)
           (tel--fail form "expected cases after :invariant")))
       (unless (cl-every (lambda (p) (and (symbolp p) p (not (keywordp (bare-symbol p)))))
                         params)
         (tel--fail form "the invariant parameters must be names"))
       (when (/= (length params) (length (delete-dups (mapcar #'bare-symbol params))))
         (tel--fail form "the invariant repeats a parameter name"))
       ;; Bind fresh variables for all arguments, so `fun_induction` never
       ;; generalizes a literal or an expression that occurs in the goal.
       (let (inner names binders)
         (cl-loop for p in params for (_ . type) in (tel-function-args fn)
                  do (let* ((symbol (tel--check-local p))
                            (lean (tel--fresh symbol inner)))
                       (push (cons symbol (cons type lean)) inner)
                       (push lean names)
                       (push (format "(%s : %s)" lean (tel--lean-type type)) binders)))
         (setq names (nreverse names) binders (nreverse binders))
         (let* ((prop (tel--at (tel--prop body inner) 0))
                (this (tel--fresh 'this env))
                (line (lambda (text) (tel--line form indent text)))
                (cases-lines (tel--fun-induction-lines
                              form 'fun-induction (tel-function-lean-name fn) fn
                              params cases inner indent))
                (apply-args (cl-loop for a in args for (_ . type) in (tel-function-args fn)
                                     collect (tel--fact-argument a type env))))
           (cons (append
                  (list (funcall line (format "have %s : %s%s := by"
                                              this (tel--binder-context binders) prop))
                        (funcall line (concat "  intro " (string-join names " "))))
                  (mapcar (lambda (l)
                            (pcase-let ((`(,text ,pos ,exact ,message ,hint) l))
                              (list (concat "  " text) pos exact message hint)))
                          cases-lines)
                  (list (funcall line (format "apply %s %s" this (string-join apply-args " ")))))
                 env)))))
    (_ (tel--fail form
                  "expected (loop-induction (F ARG...) :invariant (lambda PARAMS PROP) CASES...)"))))

(defun tel--mutual-induction (form env indent)
  "Translate (mutual-induction F) in ENV at INDENT.
The statement of the theorem must be (and (forall ARGS P)...), with one
part for each function that F is mutually recursive with, itself included."
  (let* ((f (nth 1 form))
         (fn (cdr (assq (and (symbolp f) f (bare-symbol f)) tel--functions)))
         (group (and fn (tel-function-group fn)))
         (parts (pcase tel--current-statement (`(and . ,ps) ps))))
    (unless (and (cdr group) (null (cddr form)))
      (tel--fail form "%s is not one of several mutually recursive functions" (tel--show f)))
    (unless (= (length parts) (length group))
      (tel--fail form "the statement must be (and (forall ARGS P)...) for %s, in this order"
                 (mapconcat #'symbol-name group ", ")))
    (let ((motives
           (cl-loop
            for name in group for part in parts
            for types = (mapcar #'cdr (tel-function-args (cdr (assq name tel--functions))))
            collect
            (pcase part
              ((and `(,(or 'forall '∀) ,args ,body)
                    (guard (proper-list-p args))
                    (guard (equal types (mapcar (lambda (a) (tel--parse-type (nth 1 a) t)) args))))
               (tel--at (tel--function `(lambda ,(mapcar #'car args) ,body) env types 'prop)
                        1024))
              (_ (tel--fail form "the part for %s must be (forall ARGS P), with ARGS of the types (%s)"
                            name (mapconcat #'tel--type-name types " "))))))
          (theorem (concat (tel-function-lean-name
                            (cdr (assq (car group) tel--functions)))
                           ".mutual_induct")))
      (cons (list (tel--line form indent
                             (format "apply %s %s" theorem (string-join motives " "))))
            env))))

(defun tel--proof-let (form env indent)
  "Translate (let ((NAME TERM)...) TACTIC...) in ENV at INDENT.
The bindings are pure proof-local abbreviations, translated to Lean `let`."
  (pcase-let* ((`(,_ ,bindings . ,body) form))
    (unless (and (proper-list-p bindings) bindings)
      (tel--fail form "expected (let ((NAME TERM)...) TACTIC...)"))
    (unless body
      (tel--fail form "let needs a tactic body"))
    (let ((seen nil) (lets nil) (binders nil))
      (dolist (b bindings)
        (unless (and (proper-list-p b) (= (length b) 2)
                     (symbolp (car b)) (car b))
          (tel--fail (if b b form) "expected (NAME TERM), got %s" (tel--show b)))
        (let* ((symbol (tel--check-local (car b)))
               (term (cadr b))
               (type (tel--infer term env)))
          (when (memq symbol seen)
            (tel--fail (car b) "let binds %s more than once" (tel--show (car b))))
          (unless (tel--known-type type)
            (tel--fail term "cannot tell the type of %s" (tel--show term)))
          (when (eq type 'prop)
            (tel--fail term "let binds a value, not a proposition"))
          (push symbol seen)
          (push (list symbol type term) lets)))
      (setq lets (nreverse lets))
      ;; Bind all names before emitting lines; terms were translated in ENV.
      (let* ((translated
              (cl-loop for (symbol type term) in lets
                       collect (let ((value (tel--term term env type)))
                                 (unless (eq (tel-term-type value) type)
                                   (tel--fail term "%s has type %s, but %s is needed"
                                              (tel--show term) (tel--type-name (tel-term-type value))
                                              (tel--type-name type)))
                                 (list symbol type value))))
             (inner env)
             (lines nil))
        (dolist (entry translated)
          (pcase-let* ((`(,symbol ,type ,value) entry)
                       (`(,next . ,lean) (tel--introduce symbol type inner)))
            (setq inner next)
            (push (tel--line form indent
                             (format "let %s : %s := %s" lean
                                     (tel--lean-type type)
                                     (tel--at (tel--ascribe value) 0)))
                  lines)
            (push (list symbol type lean) binders)))
        (let ((current inner) (body-lines nil))
          (dolist (tactic body)
            (pcase-let ((`(,more . ,after) (tel--tactic tactic current indent)))
              (setq body-lines (append body-lines more)
                    current after)))
          (cons (append (nreverse lines) body-lines) current))))))

(defun tel--abbrev (form env indent)
  "Translate (abbrev NAME TERM) as a proof-local abbreviation for later tactics."
  (pcase form
    (`(,_ ,name ,term)
     (unless (and (symbolp name) name)
       (tel--fail (if name name form) "abbrev needs a variable name"))
     (let* ((symbol (tel--check-local name))
            (type (tel--infer term env)))
       (unless (tel--known-type type)
         (tel--fail term "cannot tell the type of %s" (tel--show term)))
       (when (eq type 'prop)
         (tel--fail term "abbrev binds a value, not a proposition"))
       (let ((value (tel--term term env type)))
         (pcase-let ((`(,inner . ,lean) (tel--introduce symbol type env)))
           (cons (list (tel--line form indent
                                  (format "let %s : %s := %s" lean
                                          (tel--lean-type type)
                                          (tel--at (tel--ascribe value) 0))))
                 inner)))))
    (_ (tel--fail form "expected (abbrev NAME TERM)"))))

(defun tel--tactic (form env indent)
  "Translate the tactic FORM in ENV at INDENT.
Return (LINES . ENV), with ENV as it is for the next tactic."
  (unless (and (consp form) (proper-list-p form) (symbolp (car form)) (car form))
    (tel--fail form "not a tactic: %s" (tel--show form)))
  (cl-flet ((one (text &optional hint)
              (cons (list (tel--line form indent text hint)) env)))
    (pcase form
      (`(,(and op (guard (assq op tel--plain-tactics))))
       (one (cdr (assq op tel--plain-tactics))))
      ('(omega)
       ;; Lisp division and nonlinear products on Nat are not what omega
       ;; always understands, but grind with the arithmetic facts does.
       ;; The last alternative gives omega's error message.
       (one (format "first | omega | grind [%s] | omega"
                    (tel--join-facts
                     (delete-dups
                      (cl-loop for key in tel--omega-bundles
                               for bundle = (assq key tel--fact-bundles)
                               append (mapcar #'symbol-name (nth 1 bundle))))))))
      (`(intro . ,(and names (pred identity)))
       (pcase-let ((`(,inner . ,lean-names) (tel--introduce-all names env)))
         (setq env inner)
         (one (concat "intro " (string-join lean-names " ")))))
      (`(cases ,(pred consp) . ,_) (tel--cases-on-term form env indent))
      (`(,(or 'induction 'cases) ,_ . ,_) (tel--by-cases form env indent))
      (`(by-cases . ,_) (tel--by-cases-on-prop form env indent))
      (`(mutual-induction ,_) (tel--mutual-induction form env indent))
      ('(hole)
       ;; tel check shows the goal at this point and counts the theorem
       ;; as incomplete.
       (cons (list (tel--line form indent "trace_state" 'hole)
                   (tel--line form indent "sorry"))
             env))
      (`(let ,_ . ,_) (tel--proof-let form env indent))
      (`(abbrev ,_ ,_ . ,_) (tel--abbrev form env indent))
      (`(unfold-calls . ,args)
       (pcase-let* ((`(,calls . ,options) (tel--split-options args '(:at))))
         (unless calls (tel--fail form "unfold-calls needs a function call"))
         (dolist (call calls)
           (unless (and (consp call) (symbolp (car call)) (car call))
             (tel--fail (if call call form) "expected a function call, got %s"
                        (tel--show call)))
           (unless (eq (car (tel--lookup-fact (car call) env)) 'function)
             (tel--fail call "%s is not a declared function" (tel--show (car call)))))
         (one (concat "simp" (tel--fact-list calls env nil nil)
                      (tel--location options env)))))
      (`(generalize ,term ,name . ,rest)
       (pcase-let* ((options (tel--options form rest '(:as)))
                    (type (tel--infer term env))
                    (text (tel--at (tel--term term env type) 0))
                    (eq-name (cddr (assq :as options)))
                    (`(,inner . ,lean) (tel--introduce name type env)))
         (unless (tel--known-type type)
           (tel--fail term "cannot tell the type of %s" (tel--show term)))
         (setq env inner)
         (let ((label (when eq-name
                        (pcase-let ((`(,e2 . ,l) (tel--introduce eq-name 'proof env)))
                          (setq env e2)
                          l))))
           (one (format "generalize %s%s = %s at *" (if label (concat label " : ") "") text lean)))))
      (`(split . ,cases)
       (cons (cons (tel--line form indent "split") (tel--branches form cases env indent))
             env))
      (`(obtain ,pattern . ,rest)
       (let ((fact
              (pcase rest
                (`(:from ,fact) fact)
                (`(,fact) fact)
                (_ (tel--fail form
                              "expected (obtain PATTERN :from FACT) or (obtain PATTERN FACT)")))))
         (pcase-let ((text (tel--fact fact env))
                     (`(,inner . ,left) (tel--pattern pattern env)))
           (setq env inner)
           (one (format "obtain %s := %s" left text)))))
      (`(,(and op (or 'if-true 'if-false)) ,h)
       (one (format "rw [if_%s %s]"
                    (if (eq (bare-symbol op) 'if-true) "pos" "neg")
                    (tel--fact-argument h nil env))))
      (`(inject ,h . ,names)
       (pcase-let* ((hn (pcase (tel--lookup-fact h env)
                          (`(,(or 'hypothesis 'variable) ,name) name)
                          (_ (tel--fail (if h h form) "%s is not known here"
                                        (tel--show h)))))
                    (names (if (eq (car names) 'with) (cdr names) names)))
         (if (null names)
             (one (format "injection %s" hn))
           (pcase-let ((`(,inner . ,leans) (tel--introduce-all names env)))
             (setq env inner)
             (one (format "injection %s with %s" hn (string-join leans " ")))))))
      (`(change ,prop)
       (one (concat "change " (tel--at (tel--prop prop env) 0))))
      (`(,(and op (or 'subst 'revert)) . ,(and names (pred identity)))
       (one (concat (symbol-name (bare-symbol op)) " "
                    (mapconcat (lambda (n)
                                 (pcase (tel--lookup-fact n env)
                                   (`(,(or 'hypothesis 'variable) ,lean) lean)
                                   (_ (tel--fail (if n n form) "%s is not known here"
                                                 (tel--show n)))))
                               names " "))))
      (`(funext . ,(and names (pred identity)))
       (pcase-let ((`(,inner . ,lean-names) (tel--introduce-all names env)))
         (setq env inner)
         (one (concat "funext " (string-join lean-names " ")))))
      (`(show ,prop) (one (concat "show " (tel--at (tel--prop prop env) 0))))
      (`(simpa . ,args)
       (pcase-let* ((`(,facts . ,options) (tel--split-options args '(:using)))
                    (using (cdr (assq :using options))))
         (one (concat "simpa" (tel--fact-list facts env t 'simp)
                      (if using (concat " using " (tel--fact (cdr using) env)) ""))
              (tel--simp-hint facts))))
      (`(simp-all . ,facts) (one (concat "simp_all" (tel--fact-list facts env t 'simp))
                                 (tel--simp-hint facts)))
      (`(,(and op (or 'fun-induction 'fun-cases)) (,f . ,call-args) . ,rest)
       (let (cases)
         (if (and (consp rest) (symbolp (car rest))
                  (eq (bare-symbol (car rest)) :args))
             (let ((more (cadr rest)))
               (setq cases (cddr rest))
               (unless (and (proper-list-p more) (cddr rest))
                 (tel--fail form ":args needs a list of arguments and cases"))
               (setq call-args (append call-args more)))
           (setq cases rest))
         (pcase (tel--lookup-fact f env)
           ((and `(function ,_ . ,fn) (guard (cdr (tel-function-group fn))))
            (tel--fail form "%s is mutually recursive; use (mutual-induction %s)"
                       (tel--show f) (tel--show f)))
           (`(function ,name . ,fn)
            (tel--nargs (cons f call-args) (length (tel-function-args fn))
                        (length (tel-function-args fn)))
            (cons (tel--fun-induction-lines form op name fn call-args cases env indent) env))
           (_ (tel--fail form "%s is not a declared function" (tel--show f))))))
      (`(loop-induction . ,_) (tel--loop-induction form env indent))
      (`(,(and op (or 'simp 'simp-only 'grind)) . ,args)
       (pcase-let* ((`(,facts . ,options)
                     (tel--split-options args (if (eq op 'grind) nil '(:at)))))
         (if (and (eq op 'grind)
                  (cl-some (lambda (f) (and (symbolp f) (not (tel--lookup-fact f env))
                                            (tel--property f)))
                           facts))
             (one (format "first | grind%s | grind%s"
                          (tel--fact-list facts env nil 'grind)
                          (tel--fact-list facts env nil 'grind-more)))
           (one (concat (pcase op ('simp "simp") ('simp-only "simp only") (_ "grind"))
                        (tel--fact-list facts env (not (eq op 'grind)) op)
                        (tel--location options env))
                (and (not (eq op 'grind)) (tel--simp-hint facts))))))
      (`(rw . ,args)
       (pcase-let* ((`(,facts . ,options) (tel--split-options args '(:at :after)))
                    (after (cddr (assq :after options)))
                    (before (when after
                              (tel--tactics (tel--tactic-list after form) env indent))))
         (unless facts (tel--fail form "rw needs a fact"))
         (cons (append before
                       (list (tel--line form indent
                                        (concat "rw" (tel--fact-list facts env t)
                                                (tel--location options env)))))
               env)))
      (`(norm . ,args)
       (pcase-let* ((`(,facts . ,options) (tel--split-options args '(:at))))
         (one (concat "simp only" (tel--fact-list facts env t)
                      (tel--location options env))
              (tel--simp-hint facts))))
      (`(no-unfold . ,args)
       (pcase-let* ((`(,names . ,options) (tel--split-options args '(:at))))
         (unless names (tel--fail form "no-unfold needs a function"))
         (let ((leann (mapcar
                       (lambda (n)
                         (pcase n
                           ((and (pred symbolp) n)
                            (pcase (tel--lookup-fact n env)
                              (`(function ,name . ,_) name)
                              (_ (symbol-name (bare-symbol n)))))
                           ((pred stringp) n)
                           (_ (tel--fail n "expected a function name or string"))))
                       names)))
           (one (format "simp [%s]%s"
                        (string-join (mapcar (lambda (n) (concat "- " n)) leann) ", ")
                        (tel--location options env))))))
      (`(unfold . ,(and args (pred identity)))
       (pcase-let* ((`(,names . ,options) (tel--split-options args '(:at)))
                    (at (tel--location options env)))
         (unless names (tel--fail form "unfold needs a function"))
         (dolist (n names)
           (unless (eq (car (tel--lookup-fact n env)) 'function)
             (tel--fail (if n n form) "%s is not a declared function" (tel--show n))))
         (cons (list (tel--line form indent
                                (concat "unfold " (mapconcat (lambda (n) (tel--fact n env))
                                                             names " ")
                                        at))
                     ;; Get let bindings out of the way.
                     (tel--line form indent (concat "try dsimp only" at)))
               env)))
      (`(,(and op (or 'exact 'apply)) ,fact)
       (one (format "%s %s" (bare-symbol op) (tel--fact fact env))))
      (`(exists ,term)
       (one (format "refine ⟨%s, ?_⟩" (tel--at (tel--term term env nil) 0))))
      (`(have . ,_) (tel--have form env indent))
      (`(all-goals . ,(and body (pred identity)))
       (cons (cons (tel--line form indent "all_goals")
                   (tel--tactics body env (+ indent 2)))
             env))
      (`(goal . ,(and body (pred identity)))
       (cons (cons (tel--line form indent "·") (tel--tactics body env (+ indent 2))) env))
      (`(lean ,(and (pred stringp) text))
       (cons (tel--lean-lines text (car form) indent) env))
      (`(,op . ,_)
       (if (or (memq op tel--compound-tactics) (assq op tel--plain-tactics))
           (tel--fail form "malformed tactic: %s" (tel--show form))
         (tel--fail form "%s is not a known tactic; for Lean's own write (lean \"...\")"
                    (tel--show op)))))))

(provide 'tel-proof)
;;; tel-proof.el ends here
