;;; tel-translate.el --- Translate surface forms to Lean -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Turns expressions, propositions and quoted programs into Lean text.
;; tel-proof.el does the same for proofs, and tel-read.el for files.
;;
;; Translation is directed by types.  Whatever has no faithful Lean
;; counterpart signals `tel-untranslatable'.  Where an operation is only
;; faithful under a condition, such as a subtraction on nat, a side
;; condition is emitted as a Lean theorem of its own.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'tel-type)

;;;; Terms

;; PREC follows Lean: 1024 atom, 1023 application, 75 negation, 70 `*',
;; 65 `+' and `++', 67 `::', 50 relations, 40 `¬', 35 `∧', 30 `∨',
;; 25 `→', 20 `↔', 0 for `if', `let' and binders.
;; OPEN means that Lean could not tell the type from TEXT alone.
(cl-defstruct (tel-term (:constructor tel--mk (type prec text &optional open)))
  type prec text open)

(defun tel--at (term prec)
  "Return the text of TERM, in parentheses if it binds weaker than PREC."
  (if (< (tel-term-prec term) prec)
      (format "(%s)" (tel-term-text term))
    (tel-term-text term)))

(defun tel--ascribe (term)
  "Return TERM with its type written out, if Lean could not infer it."
  (if (tel-term-open term)
      (tel--mk (tel-term-type term) 1024
               (format "(%s : %s)" (tel-term-text term)
                       (tel--lean-type (tel-term-type term))))
    term))

;;;; Translation state

(defvar tel--in-statement nil "Non-nil while translating a theorem statement.")
(defvar tel--in-requires nil "Non-nil while translating a :requires condition.")
(defvar tel--context nil
  "Binders and hypotheses in force, innermost first, as Lean text.")
(defvar tel--sides nil "Side conditions collected so far, latest first.")
(defvar tel--global-names nil "Lean names defined by the file.")
(defvar tel--file-constants nil
  "Alist of (SYMBOL . DATUM) for the defconsts of the file with a literal value.
tel takes such a constant to be that value.")
(defvar tel--file-functions nil "Functions and macros defined by the file.")

(cl-defstruct tel-side statement message pos)

(cl-defstruct tel-function
  name lean-name
  args                                  ; alist of (SYMBOL . TYPE)
  type                                  ; return type
  types                                 ; type parameters
  requires                              ; form with positions, or nil
  recursive
  lean-only                             ; non-nil for tel-external functions
  group)                                ; names of a mutually recursive group

(defvar tel--functions nil "Alist of declared functions: (SYMBOL . STRUCT).")

(cl-defstruct tel-relation
  name lean-name
  args                                  ; alist of (SYMBOL . TYPE)
  types                                 ; type parameters
  rules)                                ; alist of (SYMBOL LEAN-NAME . ARG-TYPES)

(defvar tel--relations nil "Alist of relations of the file: (SYMBOL . STRUCT).")
(defvar tel--uses-division nil "Non-nil once the file divides an int.")
(defvar tel--calls nil "Functions called by the item being translated.")

(defmacro tel--with-context (text &rest body)
  "Evaluate BODY with the hypothesis or binder TEXT in force."
  (declare (indent 1))
  `(let ((tel--context (cons ,text tel--context))) ,@body))

(defun tel--hyp (prop)
  "Return the context entry that assumes PROP, a term."
  (concat (tel--at prop 26) " → "))

(defun tel--neg (prop)
  "Return the negation of PROP."
  (tel--mk 'prop 40 (concat "¬ " (tel--at prop 40))))

(defun tel--oblige (form goal fmt &rest args)
  "Require GOAL, Lean text, in the current context for FORM.
FMT and ARGS describe the failure to the user."
  (push (make-tel-side
         :statement (concat (apply #'concat (reverse tel--context)) goal)
         :message (apply #'format fmt args)
         :pos (or (tel--find-pos form) tel--form-pos))
        tel--sides))

;;;; Properties of lists

;; Conditions that become Lean list properties.  Their Emacs Lisp
;; implementations are real functions in tel.el, with the same names.
;; They belong in statements and in :requires.  A function of the file
;; with the same name wins.

(defconst tel--properties
  '((tel-nodup-p 1 "%s.Nodup"
                (List.nodup_cons List.nodup_append List.nodup_nil)
                (List.Nodup.sublist List.filter_sublist)
                (List.nodup_cons List.nodup_append))
    (tel-sorted-p 2 nil
              (List.pairwise_cons List.pairwise_append List.Pairwise.nil)
              (List.Pairwise.sublist List.filter_sublist)
              (List.pairwise_cons List.pairwise_append))
    (tel-permutation-p 2 "%s.Perm %s"
                   (List.Perm.mem_iff List.Perm.length_eq List.Perm.nodup_iff)
                   (List.Perm.trans List.Perm.cons List.Perm.swap List.Perm.refl List.Perm.symm
                    List.perm_append_comm List.reverse_perm))
    (tel-prefix-p 2 "%s <+: %s"
              (List.IsPrefix.length_le List.IsPrefix)
              (List.IsPrefix.trans List.prefix_append List.take_prefix))
    (tel-suffix-p 2 "%s <:+ %s"
              (List.IsSuffix.length_le List.IsSuffix)
              (List.IsSuffix.trans List.suffix_append List.drop_suffix))
    (tel-subsequence-p 2 "%s.Sublist %s"
                   (List.Sublist.length_le)
                   (List.Sublist.trans List.Sublist.refl List.filter_sublist
                    List.take_sublist List.drop_sublist)))
  "List properties as (NAME ARGS LEAN CONSEQUENCES REASONS SIMP-FACTS).
LEAN is a format for the arguments, except for `tel-sorted-p', whose first
argument is a relation.  CONSEQUENCES say what the property implies,
REASONS how it comes about; the latter can lead `grind' far astray.")

(defun tel--property (symbol)
  "Return the entry of SYMBOL in `tel--properties', unless the file defines it."
  (and symbol (symbolp symbol)
       (not (memq (bare-symbol symbol) tel--file-functions))
       (assq (bare-symbol symbol) tel--properties)))

;;;; Environments: alists of SYMBOL -> (TYPE . LEAN-TEXT)

(defun tel--fresh (symbol env)
  "Return a Lean name for the local SYMBOL that shadows nothing in ENV."
  (let* ((base (tel-lean-name symbol)) (name base) (i 0))
    (while (or (member name tel--lean-builtins)
               (member name tel--global-names)
               (cl-find name env :key #'cddr :test #'equal))
      (setq name (if (string-suffix-p "»" base)
                     (format "%s_%d»" (substring base 0 -1) (cl-incf i))
                   (format "%s_%d" base (cl-incf i)))))
    name))

(defun tel--check-local (form)
  "Return the bare local variable name in FORM, or fail."
  (let ((symbol (and (symbolp form) (bare-symbol form))))
    (cond
     ((or (null symbol) (eq symbol t) (keywordp symbol))
      (tel--fail form "not a variable name: %s" (tel--show form)))
     ((string-prefix-p "&" (symbol-name symbol))
      (tel--fail form "%s arguments are not supported" symbol))
     ((special-variable-p symbol)
      (tel--fail form "%s is a dynamically scoped variable" symbol)))
    symbol))

(defun tel--bind-args (args env in-statement)
  "Extend ENV with the typed ARGS; IN-STATEMENT is for `tel--parse-type'.
Return (ENV . BINDERS), where BINDERS is a list of Lean binders."
  (let (binders)
    (dolist (arg (tel--proper-list args))
      (unless (and (proper-list-p arg) (= (length arg) 2))
        (tel--fail arg "expected (NAME TYPE), got %s" (tel--show arg)))
      (let* ((symbol (tel--check-local (car arg)))
             (type (tel--parse-type (cadr arg) in-statement))
             (name (tel--fresh symbol env)))
        (push (cons symbol (cons type name)) env)
        (push (format "(%s : %s)" name (tel--lean-type type)) binders)))
    (cons env (nreverse binders))))

(defun tel--binder-context (binders)
  "Return the context entry for BINDERS."
  (if binders (format "∀ %s, " (string-join binders " ")) ""))
(tel-declare tel--binder-context ((binders (list string))) :returns string)

(tel-theorem binder-context-nil ()
  :prop (equal (tel--binder-context nil) "")
  :by ((unfold tel--binder-context) (simp)))

(tel-theorem binder-context-prefix ((binders (list string)))
  :prop (implies binders :then (string-prefix-p "∀ " (tel--binder-context binders)))
  :by ((intro h) (unfold tel--binder-context) (simp h)))

;;;; Type inference

(defun tel--infer-all (forms env)
  "Return the join of the types of FORMS in ENV."
  (let (type)
    (dolist (f forms type) (setq type (tel--join type (tel--infer f env))))))

(defconst tel--bool-heads
  '(not null and or = /= < <= > >= equal eql eq consp zerop natnump member memq)
  "Operators whose result is a truth value.")

(defconst tel--predicates
  '(seq-every-p cl-every seq-some cl-some seq-contains-p seq-empty-p
    string-empty-p string= string-equal string< string-lessp string-prefix-p
    string-suffix-p isnan)
  "Functions that return t or nil, as Lean functions to Bool.")

(defconst tel--math-functions
  '(sin cos tan asin acos atan sqrt exp log)
  "Emacs float functions whose Lean names are Float.OP, except atan2.")

(defconst tel--float-rounding-functions
  '(ffloor fceiling)
  "Emacs rounding functions with exact Float counterparts.")

(defun tel--function-form (form)
  "Return the lambda or the function name that FORM denotes, or nil."
  (pcase form
    (`(,(or 'function 'quote) ,(and (or (pred symbolp) `(lambda . ,_)) f)) f)
    (`(lambda . ,_) form)))

(defun tel--infer-apply (f types env)
  "Return the type of the function form F applied to arguments of TYPES in ENV."
  (pcase (tel--function-form f)
    ('nil (pcase (tel--infer f env) (`(function ,_ ,result) result)))
    (`(lambda ,args ,body)
     (when (proper-list-p args)
       (tel--infer body (append (cl-loop for a in args for ty in types
                                         when (symbolp a)
                                         collect (cons (bare-symbol a) (cons ty "")))
                                env))))
    ((and (pred symbolp) name)
     (let ((names (cl-loop for _ in types for i from 1
                           collect (intern (format "arg-%d" i)))))
       (tel--infer (cons name names)
                   (append (cl-mapcar (lambda (n ty) (cons n (cons ty ""))) names types)
                           env))))))

(defun tel--bind-params (fn args env)
  "Return the values of the type parameters of FN when called on ARGS in ENV."
  (let ((params (tel-function-types fn)) (bindings nil))
    (when params
      (cl-loop for a in args for (_ . type) in (tel-function-args fn)
               unless (eq (car-safe type) 'function)
               do (setq bindings (tel--unify type (tel--infer a env) params bindings)))
      (cl-loop for a in args for (_ . type) in (tel-function-args fn)
               when (eq (car-safe type) 'function)
               do (setq bindings
                        (tel--unify (nth 2 type)
                                    (tel--infer-apply
                                     a (mapcar (lambda (ty) (tel--substitute ty bindings))
                                               (nth 1 type))
                                     env)
                                    params bindings))))
    bindings))

(defun tel--infer-library (form env)
  "Return the type of FORM in ENV if it calls a list or string function."
  (pcase form
    ;; seq-some gives what the function gives, which may be more than t.
    ((and `(,(or 'seq-some 'cl-some) ,f ,l)
          (let (and r (pred tel--option-type-p))
            (tel--infer-apply f (list (tel--elem (tel--infer l env))) env)))
     r)
    (`(,(pred (lambda (h) (memq h tel--predicates))) . ,_) 'bool)
    (`(identity ,x) (tel--infer x env))
    (`(literal-length ,(and (pred stringp) _)) 'nat)
    (`(,(or 'the 'tel--the) ,type ,_) (ignore-errors (tel--parse-type type)))
    (`(funcall ,f . ,args)
     (tel--infer-apply f (mapcar (lambda (a) (tel--infer a env)) args) env))
    (`(mapcar ,f ,l)
     (list 'list (tel--infer-apply f (list (tel--elem (tel--infer l env))) env)))
    (`(,(or 'mapcan 'seq-mapcat) ,f ,l)
     (tel--infer-apply f (list (tel--elem (tel--infer l env))) env))
    (`(,(or 'seq-filter 'seq-remove 'cl-remove-if 'cl-remove-if-not 'seq-take-while
            'seq-drop-while 'remove 'remq)
       ,_ ,l)
     (tel--infer l env))
    (`(,(or 'butlast 'last 'seq-uniq) ,l) (tel--infer l env))
    (`(,(or 'seq-find 'cl-find-if) ,_ ,l)
     (tel--join 'null (tel--elem (tel--infer l env))))
    (`(,(or 'assoc 'assq) ,_ ,l) (tel--join 'null (tel--elem (tel--infer l env))))
    (`(alist-get ,_ ,l) (pcase (tel--elem (tel--infer l env))
                          (`(cons ,_ ,b) (tel--join 'null b))))
    (`(seq-reduce ,f ,l ,init)
     (let ((type (tel--infer init env)))
       (tel--join type (tel--infer-apply f (list type (tel--elem (tel--infer l env))) env))))
    (`(,(or 'cl-count-if 'seq-count 'cl-count 'aref 'string-to-char 'logand 'logior 'logxor) . ,_) 'nat)
    (`(expt ,a ,b)
     (let ((ta (tel--strip (tel--infer a env))) (tb (tel--strip (tel--infer b env))))
       (if (or (eq ta 'float) (eq tb 'float)) 'float ta)))
    (`(ash ,a ,_) (tel--strip (tel--infer a env)))
    (`(float ,_) 'float)
    (`(rat ,_ ,_) 'rat)
    (`(rat-of-int ,_) 'rat)
    (`(rat-num ,_) 'int)
    (`(rat-den ,_) 'nat)
    (`(,(or 'rat-add 'rat-sub 'rat-mul 'rat-div 'rat-neg 'rat-inv
            'rat-abs 'rat-pow) . ,_) 'rat)
    (`(,(or 'rat-lt 'rat-le 'rat-gt 'rat-ge 'rat-eq 'rat-ne) . ,_) 'bool)
    (`(seq-position . ,_) '(or null nat))
    (`(cl-mapcar ,f ,a ,b)
     (list 'list (tel--infer-apply f (list (tel--elem (tel--infer a env))
                                           (tel--elem (tel--infer b env)))
                                   env)))
    (`(make-list ,_ ,x) (list 'list (tel--infer x env)))
    (`(number-sequence . ,_) '(list nat))
    (`(apply ,f ,l) (pcase (tel--function-form f)
                      ((or 'append '+) (tel--elem (tel--infer l env)))
                      ('concat 'string)))
    (`(cl-gcd . ,_) 'nat)
    (`(,(or 'concat 'substring 'number-to-string 'mapconcat 'string-join 'make-string
            'string-replace 'string-trim 'string-trim-left 'string-trim-right 'format 'propertize)
       . ,_)
     'string)
    (`(,(or 'string-search 'string-match 'string-match-p 'tel--regex-start 'tel--regex-bound)
       . ,_)
     '(or null nat))
    (`(tel--regex-group . ,_) '(or null string))
    (`(tel--regex-data . ,_) '(list (or null (cons nat nat))))
    (`(split-string . ,_) '(list string))
    (`(string-to-list ,_) '(list nat))
    (`(,(and (pred symbolp) f) . ,_)
     (let ((name (bare-symbol f)))
       (cond ((memq name tel--math-functions) 'float)
             ((memq name tel--float-rounding-functions) 'float)
             ((eq name 'atan) 'float))))))

(defun tel--cxr (form)
  "Return (car (cdr X)) for the FORM (cadr X), and so on, or nil."
  (when-let* (((and (consp form) (symbolp (car form)) (eql (proper-list-p form) 2)))
              (name (symbol-name (bare-symbol (car form))))
              ((string-match "\\`c\\([ad]\\{2,4\\}\\)r\\'" name)))
    (let ((x (cadr form)))
      (dolist (c (reverse (string-to-list (match-string 1 name))) x)
        (setq x (list (if (eq c ?a) 'car 'cdr) x))))))

(defun tel--infer (form env)
  "Return the natural type of FORM in ENV, or nil if it is not determined.
Errors are left to `tel--term'."
  (pcase form
    ((let (and x (pred identity)) (tel--cxr form)) (tel--infer x env))
    ((pred integerp) (if (< form 0) 'int 'nat))
    ((pred floatp) 'float)
    ((pred stringp) 'string)
    ('nil 'null)
    ('t 'bool)
    ((pred symbolp)
     (if-let* ((entry (assq (bare-symbol form) env))) (cadr entry)
       (cond ((assq (bare-symbol form) tel--file-constants)
              (tel--data-type (cdr (assq (bare-symbol form) tel--file-constants))))
             ((eq (bare-symbol form) 'float-pi) 'float))))
    ((pred (not proper-list-p)) nil)
    (`(quote ,x) (tel--data-type (tel--bare x)))
    (`(,'\` ,x) (tel--infer (tel--expand-backquote x) env))
    ((and `(list (quote ,(and tag (pred symbolp) (pred identity))) . ,_)
          (let (and type (pred identity)) (tel--enum-of (bare-symbol tag) t)))
     type)
    (`(- ,x) (let ((type (tel--strip (tel--infer x env)))) (if (eq type 'float) 'float 'int)))
    (`(,(or '+ '- '* '/ '% 'mod 'max 'min '1+ '1-) . ,args)
     (if (null args) 'nat (tel--strip (tel--infer-all args env))))
    (`(abs ,x)
     (let ((type (tel--strip (tel--infer x env))))
       (if (eq type 'float) 'float 'nat)))
    (`(length ,_) 'nat)
    (`(if ,_ ,then ,else) (tel--infer-all (list then else) env))
    (`(if ,_ ,then) (tel--join 'null (tel--infer then env)))
    (`(pcase ,value . ,clauses)
     (let ((type (tel--infer value env)))
       (if (tel--matched-type-p type)
           (tel--join
            (cl-loop with result = nil with narrowed = nil for c in clauses
                     when (eql (proper-list-p c) 2)
                     do (setq result
                              (tel--join result
                                         (tel--infer (cadr c)
                                                     (append (tel--pattern-types (car c) type
                                                                                 narrowed)
                                                             env))))
                     when (tel--nil-pattern-p (car-safe c)) do (setq narrowed t)
                     finally return result)
            (unless (tel--exhaustive-p clauses type) 'null))
         (tel--infer (tel--expand-pcase form) env))))
    (`(and . ,(and args (pred identity)))
     (let ((type (tel--infer (car (last args)) env)))
       (if (memq type '(nil null bool)) 'bool (tel--join-null type))))
    (`(or . ,(and args (pred identity)))
     (let ((type (tel--infer (car (last args)) env))
           (before (tel--strip (tel--infer-all (butlast args) env))))
       (if (and (memq type '(nil null bool)) (memq before '(nil null bool))) 'bool
         (tel--join before type))))
    (`(,(or 'when 'unless) ,_ ,body) (tel--join 'null (tel--infer body env)))
    (`(progn ,body) (tel--infer body env))
    (`(cond . ,clauses)
     (tel--join
      (tel--infer-all (cl-loop for c in clauses
                               when (and (proper-list-p c) (cdr c))
                               collect (cadr c))
                      env)
      (unless (eq t (car-safe (car (last clauses)))) 'null)))
    (`(,(and op (or 'let 'let*)) ,bindings ,body)
     (let ((inner env))
       (dolist (b (and (proper-list-p bindings) bindings))
         (pcase b
           (`(,(and (pred symbolp) v) ,value)
            (push (cons (bare-symbol v)
                        (cons (tel--infer value (if (eq op 'let*) inner env)) ""))
                  inner))))
       (tel--infer body inner)))
    (`(cons ,a ,b)
     (let ((first (tel--infer a env)) (rest (tel--infer b env)))
       (if (or (memq rest '(nil null)) (tel--list-type-p rest))
           (list 'list (tel--join first (tel--elem rest)))
         (list 'cons first rest))))
    (`(list . ,args) (list 'list (tel--infer-all args env)))
    (`(car ,l) (pcase (tel--strip (tel--infer l env))
                 (`(cons ,a ,_) a)
                 (ty (tel--elem ty))))
    (`(cdr ,l) (pcase (tel--strip (tel--infer l env))
                 (`(cons ,_ ,b) b)
                 (ty ty)))
    ((or `(nth ,_ ,l) `(elt ,l ,_)) (tel--elem (tel--infer l env)))
    (`(reverse ,l) (tel--infer l env))
    (`(,(or 'nthcdr 'take) ,_ ,l) (tel--infer l env))
    (`(,(or 'seq-take 'seq-drop) ,l ,_) (tel--infer l env))
    (`(append . ,args) (tel--infer-all args env))
    (`(,(pred (lambda (h) (memq h tel--bool-heads))) . ,_) 'bool)
    (`(,(and (pred symbolp) f) . ,_)
     (if-let* ((fn (cdr (assq (bare-symbol f) tel--functions))))
         (tel--substitute (tel-function-type fn) (tel--bind-params fn (cdr form) env))
       (pcase (tel--struct-function (bare-symbol f))
         (`(slot ,_ ,slot) (nth 1 slot))
         (`(,_ ,named) (tel-named-name named))
         (_ (tel--infer-library form env)))))))

(defun tel--infer-nilable (form env)
  "Like `tel--infer', for a FORM that is tested for nil in ENV.
There, a missing list element is an answer and not a mistake."
  (let ((type (tel--infer form env)))
    (if (and (memq (car-safe form) '(car nth)) (tel--without-nil-p type)
             (tel--list-type-p (tel--infer (car (last form)) env)))
        (list 'or 'null type)
      type)))

;;;; Expressions

(defconst tel--operators
  (append tel--bool-heads tel--predicates
          '(identity funcall mapcar mapcan seq-mapcat seq-filter seq-remove cl-remove-if
            cl-remove-if-not seq-take-while seq-drop-while remove remq butlast last
            seq-uniq seq-find cl-find-if assoc assq alist-get seq-reduce cl-count-if seq-count
            seq-take seq-drop
            aref string-to-char make-list number-sequence apply concat substring
            number-to-string mapconcat string-join make-string string-to-list
            string-search string-replace string-trim string-trim-left string-trim-right
            split-string format propertize string-match string-match-p
            tel--regex-data tel--regex-start tel--regex-group tel--regex-bound
            sin cos tan asin acos atan sqrt exp log ffloor fceiling float
            rat rat-of-int rat-num rat-den rat-add rat-sub rat-mul rat-div rat-neg rat-inv
            rat-abs rat-pow rat-lt rat-le rat-gt rat-ge rat-eq rat-ne
            elt function lambda the tel--the cl-count logand logior logxor expt ash seq-position cl-mapcar
            cl-gcd)
          '(quote + - * / % mod max min 1+ 1- abs length if when unless cond
            progn let let* cons list car nth cdr reverse nthcdr take append
            pcase implies iff forall exists divides same-eval lean))
  "Everything the translator gives a fixed meaning.")

(defun tel--function (form env types result &optional facts)
  "Translate the function FORM in ENV to a term.
It takes arguments of TYPES and returns RESULT, where nil means whatever
FORM returns, and `truth' means that only nil or non-nil matters.  FACTS
maps the Lean names of the arguments to what is known about them."
  (let ((lean-result (if (eq result 'truth) 'bool result)))
    (pcase (tel--function-form form)
      ('nil
       (let ((type (tel--infer form env)))
         (cond
          ((not (eq (car-safe type) 'function))
           (tel--fail form "not a function: %s" (tel--show form)))
          ((and (equal (nth 1 type) types) (or (null result) (equal (nth 2 type) lean-result)))
           (tel--term form env type))
          ((/= (length types) (length (nth 1 type)))
           (tel--fail form "%s takes %d arguments, not %d" (tel--show form)
                      (length (nth 1 type)) (length types)))
          (t (let ((names (tel--argument-names types)))
               (tel--function `(lambda ,names (funcall ,form ,@names))
                              env types result facts))))))
      (`(lambda ,args ,body)
       (unless (and (proper-list-p args) (= (length args) (length types)))
         (tel--fail form "expected a function of %d arguments" (length types)))
       (let ((inner env) names)
         (cl-loop for a in args for type in types
                  do (let* ((symbol (tel--check-local a)) (name (tel--fresh symbol inner)))
                       (unless (tel--known-type type)
                         (tel--fail form "cannot tell the type of the argument %s" symbol))
                       (push (cons symbol (cons type name)) inner)
                       (push name names)))
         (setq names (nreverse names))
         (tel--with-context
             (concat (tel--binder-context
                      (cl-mapcar (lambda (n ty) (format "(%s : %s)" n (tel--lean-type ty)))
                                 names types))
                     (if facts (apply facts names) ""))
           (let ((term (if (and (eq result 'truth)
                                (or (memq (car-safe body) tel--bool-heads)
                                    (not (eq (tel--infer body inner) 'bool))))
                           (tel--app 'bool "decide" (tel--prop body inner))
                         (tel--term body inner (or lean-result (tel--infer body inner))))))
             (tel--mk (list 'function types (tel-term-type term)) 0
                      (format "fun %s => %s" (string-join names " ")
                              (tel--at (tel--ascribe term) 0)))))))
      (`(lambda . ,_) (tel--fail form "the body of a lambda must be a single expression"))
      (name
       (let ((fn (cdr (assq (bare-symbol name) tel--functions))))
         (if (and fn (null (tel-function-requires fn)) (null (tel-function-types fn))
                  (equal (mapcar #'cdr (tel-function-args fn)) types)
                  (or (null result) (equal (tel-function-type fn) lean-result)))
             (progn (cl-pushnew (tel-function-name fn) tel--calls)
                    (tel--mk (list 'function types (tel-function-type fn)) 1024
                             (tel-function-lean-name fn)))
           (let ((names (tel--argument-names types)))
             (tel--function `(lambda ,names (,name ,@names)) env types result facts))))))))

(tel-type arg-name (member x y z u v w))

(defun tel--argument-names (types)
  "Return up to six argument names, one for each of TYPES."
  (seq-take '(x y z u v w) (length types)))
(tel-declare tel--argument-names ((types (list a))) :returns (list arg-name) :types (a))

(tel-theorem argument-names-length ((types (list a)))
  :types (a)
  :prop (equal (length (tel--argument-names types))
               (min 6 (length types)))
  :by ((unfold tel--argument-names) (grind)))

(tel-theorem argument-names-empty ()
  :prop (equal (tel--argument-names (the (list nat) nil)) nil)
  :by ((unfold tel--argument-names) (simp)))

(tel-theorem argument-names-nonempty ((types (list a)))
  :types (a)
  :prop (implies (consp types) :then (consp (tel--argument-names types)))
  :by ((intro h) (have l :from (argument-names-length types)) (grind)))

(defun tel--on-list (method f l env result form)
  "Translate the list function L.METHOD F in ENV; F returns RESULT.
Return (LIST-TERM . FUNCTION-TERM) and blame FORM."
  (ignore method form)
  (let* ((list (tel--list-arg l env))
         (elem (tel--elem (tel-term-type list))))
    (cons list
          (tel--function f env (list elem) result
                         (lambda (x) (format "%s ∈ %s → " x
                                             (tel--at (tel--ascribe list) 51)))))))

(defun tel--float-arg (form env)
  "Translate FORM as a Float term, converting nat or int as Elisp does."
  (let ((type (tel--strip (tel--infer form env))))
    (unless (memq type '(nat int float))
      (tel--fail form "not a number: %s" (tel--show form)))
    (let ((term (tel--term form env type)))
      (if (eq (tel-term-type term) 'float) term
        (tel--mk 'float 1023
                 (format "%s %s"
                         (if (eq type 'nat) "Nat.toFloat" "Int.toFloat")
                         (tel--at (tel--ascribe term) 1024)))))))

(defun tel--rat-arg (form env)
  "Translate FORM as a Rat term, converting integers as Elisp does."
  (let* ((type (tel--strip (tel--infer form env)))
         (term (tel--term form env type)))
    (cond
     ((eq type 'rat) term)
     ((memq type '(nat int))
      (if (integerp form)
          (tel--mk 'rat 1024 (format "(%d : Rat)" form))
        (tel--app 'rat "Rat.ofInt" (tel--coerce term 'int form))))
     (t (tel--fail form "not a rational number: %s" (tel--show form))))))

(defun tel--int-arg (form env what)
  "Translate the integer FORM in ENV at type Int, or fail naming WHAT."
  (let ((type (tel--strip (tel--infer form env))))
    (unless (memq type '(nat int))
      (tel--fail form "%s takes an integer: %s" what (tel--show form)))
    (tel--coerce (tel--term form env type) 'int form)))

(defun tel--rat-compare (form env)
  "Translate the rational comparison FORM in ENV to a proposition."
  (tel--nargs form 2 2)
  (tel--relation
   (pcase (car form)
     ('rat-lt "<") ('rat-le "≤") ('rat-gt ">") ('rat-ge "≥")
     ('rat-eq "=") (_ "≠"))
   (list (tel--rat-arg (nth 1 form) env)
         (tel--rat-arg (nth 2 form) env))))

(defun tel--library (form env type)
  "Translate the call FORM of a list or string function in ENV.
TYPE guides the result.  Return nil if FORM is something else."
  (cl-labels
      ((each (method result &optional negate)
         ;; (OP F LIST), where F gets one element
         (tel--nargs form 2 2)
         (pcase-let* ((f (nth 1 form))
                      (`(,l . ,g) (tel--on-list method f (nth 2 form) env result form)))
           (cons l (tel--at (if negate
                                (tel--mk 'bool 0 (format "fun x => !(%s) x" (tel--at g 0)))
                              g)
                            1024))))
       (str (x) (tel--term x env 'string))
       (chars (x) (tel--at (tel--method nil (str x) "toList") 1024))
       (same-list (method result &optional negate)
         (pcase-let ((`(,l . ,g) (each method result negate)))
           (tel--method (tel-term-type l) l method g)))
       (option (inner) (list 'or 'null inner))
       (nil-free (inner)
         (unless (tel--without-nil-p inner)
           (tel--fail form "%s cannot tell a missing element from nil" (tel--show (car form))))
         inner)
       (find-key (eq-only)
         (tel--nargs form 2 2)
         (let* ((l (tel--list-arg (nth 2 form) env)) (pair (tel--elem (tel-term-type l))))
           (unless (eq (car-safe pair) 'cons)
             (tel--fail form "not a list of pairs: %s" (tel--show (nth 2 form))))
           (when (and eq-only (not (tel--eq-type-p (nth 1 pair)))
                      (not (tel--fixnum-literal-p (nth 1 form))))
             (tel--fail form "%s compares identity; use assoc" (tel--show (car form))))
           (let ((key (tel--at (tel--ascribe (tel--term (nth 1 form) env (nth 1 pair))) 51)))
             (cons (nth 2 pair)
                   (tel--method (option pair) l "find?"
                                (format "(fun p => decide (p.1 = %s))" key)))))))
    (pcase (car form)
      ('identity (tel--nargs form 1 1) (tel--term (nth 1 form) env type))
      ('float (tel--nargs form 1 1) (tel--float-arg (nth 1 form) env))
      ('rat
       (tel--nargs form 2 2)
       (tel--app 'rat "Rat.divInt"
                 (tel--int-arg (nth 1 form) env "rat")
                 (tel--int-arg (nth 2 form) env "rat")))
      ('rat-of-int
       (tel--nargs form 1 1)
       (tel--app 'rat "Rat.ofInt" (tel--int-arg (nth 1 form) env "rat-of-int")))
      ('rat-num
       (tel--nargs form 1 1)
       (tel--method 'int (tel--rat-arg (nth 1 form) env) "num"))
      ('rat-den
       (tel--nargs form 1 1)
       (tel--method 'nat (tel--rat-arg (nth 1 form) env) "den"))
      ((and op (guard (memq op '(rat-add rat-sub rat-mul rat-div))))
       (tel--nargs form 2 2)
       (tel--binary (pcase op ('rat-add "+") ('rat-sub "-") ('rat-mul "*") (_ "/"))
                    (if (memq op '(rat-add rat-sub)) 65 70)
                    'rat
                    (tel--rat-arg (nth 1 form) env)
                    (tel--rat-arg (nth 2 form) env)))
      ('rat-neg
       (tel--nargs form 1 1)
       (let ((x (tel--rat-arg (nth 1 form) env)))
         (tel--mk 'rat 75 (concat "-" (tel--at x 76)) (tel-term-open x))))
      ('rat-inv
       (tel--nargs form 1 1)
       (tel--app 'rat "Inv.inv" (tel--rat-arg (nth 1 form) env)))
      ('rat-abs
       (tel--nargs form 1 1)
       (tel--app 'rat "Rat.abs" (tel--rat-arg (nth 1 form) env)))
      ('rat-pow
       (tel--nargs form 2 2)
       (let ((x (tel--rat-arg (nth 1 form) env))
             (n (tel--term (nth 2 form) env 'nat)))
         (tel--mk 'rat 75 (format "%s ^ %s" (tel--at x 76) (tel--at n 76)))))
      ((and op (guard (memq op '(rat-lt rat-le rat-gt rat-ge rat-eq rat-ne))))
       (tel--app 'bool "decide" (tel--rat-compare form env)))
      ('isnan
       (tel--nargs form 1 1)
       (tel--app 'bool "Float.isNaN" (tel--float-arg (nth 1 form) env)))
      ((and op (guard (memq op tel--math-functions)))
       (let ((args (cdr form)))
         (cond
          ((and (eq op 'atan) (= (length args) 2))
           (tel--mk 'float 1023
                    (format "Float.atan2 %s %s"
                            (tel--at (tel--float-arg (nth 1 form) env) 1024)
                            (tel--at (tel--float-arg (nth 2 form) env) 1024))))
          ((and (eq op 'log) (= (length args) 2))
           (let ((x (tel--float-arg (nth 1 form) env))
                 (b (tel--float-arg (nth 2 form) env)))
             (tel--binary "/" 70 'float
                          (tel--app 'float "Float.log" x)
                          (tel--app 'float "Float.log" b))))
          (t
           (tel--nargs form 1 1)
           (let ((x (tel--float-arg (nth 1 form) env)))
             (tel--mk 'float 1023
                      (format "Float.%s %s"
                              (if (eq op 'log) "log" (symbol-name op))
                              (tel--at x 1024))))))))
      ((and op (guard (memq op tel--float-rounding-functions)))
       (tel--nargs form 1 1)
       (tel--mk 'float 1023
                (format "Float.%s %s"
                        (if (eq op 'ffloor) "floor" "ceil")
                        (tel--at (tel--float-arg (nth 1 form) env) 1024))))
      ;; tel--the comes from tel--expand-statements, for a local of :locals.
      ((or 'the 'tel--the)
            (tel--nargs form 2 2)
            (unless (or tel--in-statement (eq (car form) 'tel--the))
              (tel--fail form "the can only be used in a statement or a proof"))
            (tel--ascribe (tel--term (nth 2 form) env (tel--parse-type (nth 1 form)))))
      ((or 'function 'lambda)
       (tel--fail form "a function can only be used as an argument or in funcall"))
      ('funcall
       (tel--nargs form 1)
       (pcase (tel--function-form (nth 1 form))
         ((and (pred symbolp) (pred identity) name) (tel--term (cons name (cddr form)) env type))
         (_ (let* ((ftype (tel--infer (nth 1 form) env))
                   (types (if (eq (car-safe ftype) 'function) (nth 1 ftype)
                            (mapcar (lambda (a) (tel--infer a env)) (cddr form))))
                   (f (tel--function (nth 1 form) env types nil)))
              (tel--nargs (cdr form) (length types) (length types))
              (apply #'tel--app (nth 2 (tel-term-type f)) (tel--at f 1024)
                     (cl-loop for a in (cddr form) for ty in types
                              collect (tel--ascribe (tel--term a env ty))))))))
      ('mapcar
       (pcase-let ((`(,l . ,g) (tel--on-list "map" (nth 1 form) (nth 2 form) env
                                             (tel--elem type) form)))
         (tel--nargs form 2 2)
         (tel--method (list 'list (nth 2 (tel-term-type g))) l "map" (tel--at g 1024))))
      ((or 'mapcan 'seq-mapcat)
       (tel--nargs form 2 2)
       (pcase-let ((`(,l . ,g) (tel--on-list "flatMap" (nth 1 form) (nth 2 form) env type form)))
         (tel--method (nth 2 (tel-term-type g)) l "flatMap" (tel--at g 1024))))
      ((or 'seq-filter 'cl-remove-if-not) (same-list "filter" 'truth))
      ((or 'seq-remove 'cl-remove-if) (same-list "filter" 'truth t))
      ('seq-take-while (same-list "takeWhile" 'truth))
      ('seq-drop-while (same-list "dropWhile" 'truth))
      ((or 'seq-every-p 'cl-every)
       (pcase-let ((`(,l . ,g) (each "all" 'truth))) (tel--method 'bool l "all" g)))
      ((and (or 'seq-some 'cl-some)
            (guard (not (eq type 'truth)))
            (let (and found (pred tel--option-type-p)) (tel--infer form env)))
       ;; The first value of the function that is not nil.
       (pcase-let ((`(,l . ,g) (each "findSome?" found)))
         (tel--method found l "findSome?" g)))
      ((or 'seq-some 'cl-some)
       (pcase-let ((`(,l . ,g) (each "any" (if (eq type 'truth) 'truth 'bool))))
         (tel--method 'bool l "any" g)))
      ((or 'cl-count-if 'seq-count)
       (pcase-let ((`(,l . ,g) (each "countP" 'truth))) (tel--method 'nat l "countP" g)))
      ((or 'seq-find 'cl-find-if)
       (pcase-let ((`(,l . ,g) (each "find?" 'truth)))
         (tel--method (option (nil-free (tel--elem (tel-term-type l)))) l "find?" g)))
      ('cl-gcd
       (tel--nargs form 2)
       ;; Lisp's gcd is never negative, like Lean's.
       (let ((types (mapcar (lambda (a) (tel--strip (tel--infer a env))) (cdr form))))
         (unless (cl-every (lambda (ty) (memq ty '(nat int))) types)
           (tel--fail form "cl-gcd takes integers"))
         (let ((ints (memq 'int types)))
           (cl-reduce (lambda (a b)
                        (tel--app 'nat (if ints "Int.gcd" "Nat.gcd")
                                  (if (and ints (eq (tel-term-type a) 'nat)) (tel--coerce a 'int form) a)
                                  (if (and ints (eq (tel-term-type b) 'nat)) (tel--coerce b 'int form) b)))
                      (mapcar (lambda (a) (tel--term a env (tel--numeric a env nil))) (cdr form))))))
      ('cl-count
       (tel--nargs form 2 4)
       (let* ((l (tel--list-arg (nth 2 form) env)) (elem (tel--elem (tel-term-type l)))
              (test (pcase (nthcdr 3 form)
                      ('nil 'eql)
                      (`(:test ,(or `(function ,f) `(quote ,f)))
                       (and (memq (tel--bare f) '(eq eql equal)) (tel--bare f)))
                      (_ (tel--fail form "cl-count takes only :test #'equal here")))))
         (unless test (tel--fail form "cl-count takes only :test #'equal here"))
         (unless (pcase test
                   ('equal (not (tel--opaque-type-p elem)))
                   ;; eq on big integers compares the objects.
                   ('eq (tel--eq-type-p elem))
                   (_ (or (tel--eq-type-p elem) (memq elem '(nat int)))))
           (tel--fail form (if (eq test 'equal)
                               "cannot decide equal on %s"
                             "cl-count compares with eql; use :test #'equal or cl-count-if")
                      (tel--type-name elem)))
         (tel--method 'nat l "count"
                      (tel--at (tel--ascribe (tel--term (nth 1 form) env elem)) 1024))))
      ('seq-position
       (tel--nargs form 2 2)
       (let ((l (tel--list-arg (nth 1 form) env)))
         (tel--method '(or null nat) l "idxOf?"
                      (tel--at (tel--ascribe (tel--term (nth 2 form) env
                                                        (tel--elem (tel-term-type l))))
                               1024))))
      ('cl-mapcar
       (tel--nargs form 3 3)
       (let* ((a (tel--list-arg (nth 2 form) env)) (b (tel--list-arg (nth 3 form) env))
              (f (tel--function (nth 1 form) env
                                (list (tel--elem (tel-term-type a)) (tel--elem (tel-term-type b)))
                                (tel--elem type))))
         (tel--mk (list 'list (nth 2 (tel-term-type f))) 1023
                  (format "List.zipWith %s %s %s" (tel--at f 1024)
                          (tel--at (tel--ascribe a) 1024) (tel--at (tel--ascribe b) 1024)))))
      ((and op (or 'logand 'logior 'logxor))
       (tel--nargs form 1)
       (cl-reduce (lambda (a b)
                    (tel--mk 'nat 1024 (format "(%s %s %s)" (tel--at a 1024)
                                               (pcase op ('logand "&&&") ('logior "|||") (_ "^^^"))
                                               (tel--at b 1024))))
                  (mapcar (lambda (a) (tel--term a env 'nat)) (cdr form))))
      ((and op (or 'expt 'ash))
       (tel--nargs form 2 2)
       (if (eq op 'expt)
           (let* ((ta (tel--strip (tel--infer (nth 1 form) env)))
                  (tb (tel--strip (tel--infer (nth 2 form) env))))
             (if (or (eq ta 'float) (eq tb 'float))
                 (tel--mk 'float 1023
                          (format "Float.pow %s %s"
                                  (tel--at (tel--float-arg (nth 1 form) env) 1024)
                                  (tel--at (tel--float-arg (nth 2 form) env) 1024)))
               (let* ((ty (tel--numeric (nth 1 form) env (tel--strip type)))
                      (a (tel--ascribe (tel--term (nth 1 form) env ty)))
                      (n (tel--ascribe (tel--term (nth 2 form) env 'nat))))
                 (tel--mk ty 75 (format "%s ^ %s" (tel--at a 76) (tel--at n 76))))))
         (unless (memq (tel--strip (tel--infer (nth 1 form) env)) '(nat int))
           (tel--fail form "ash takes an integer"))
         (let* ((ty (tel--numeric (nth 1 form) env (tel--strip type)))
                (a (tel--ascribe (tel--term (nth 1 form) env ty)))
                (n (tel--ascribe (tel--term (nth 2 form) env 'nat))))
           ;; A shift to the left; a negative count needs type int.
           (tel--mk ty 70 (format "%s * 2 ^ %s" (tel--at a 70) (tel--at n 76))))))
      ((or 'remove 'remq)
       (tel--nargs form 2 2)
       (let* ((l (tel--list-arg (nth 2 form) env)) (elem (tel--elem (tel-term-type l))))
         (when (and (eq (car form) 'remq) (not (tel--eq-type-p elem)))
           (tel--fail form "remq compares identity; use remove"))
         (tel--method (tel-term-type l) l "filter"
                      (format "(fun e => decide (e ≠ %s))"
                              (tel--at (tel--ascribe (tel--term (nth 1 form) env elem)) 51)))))
      ((and op (or 'butlast 'seq-uniq))
       (tel--nargs form 1 1)
       (let ((l (tel--list-arg (nth 1 form) env)))
         (tel--method (tel-term-type l) l (if (eq op 'butlast) "dropLast" "eraseDups"))))
      ('last (tel--nargs form 1 1)
             (let ((l (tel--ascribe (tel--list-arg (nth 1 form) env))))
               (tel--method (tel-term-type l) l "drop"
                            (format "(%s.length - 1)" (tel--at l 1024)))))
      ('assoc (cdr (find-key nil)))
      ('assq (cdr (find-key t)))
      ('alist-get
       (pcase-let ((`(,value . ,found) (find-key t)))
         (nil-free value)
         (tel--method (option value) found "map" "(fun p => p.2)")))
      ('seq-reduce
       (tel--nargs form 3 3)
       (let* ((acc (if (tel--known-type type) type (tel--infer form env)))
              (l (tel--list-arg (nth 2 form) env))
              (f (tel--function (nth 1 form) env (list acc (tel--elem (tel-term-type l))) acc)))
         (tel--method acc l "foldl" (tel--at f 1024)
                      (tel--at (tel--ascribe (tel--term (nth 3 form) env acc)) 1024))))
      ('make-list
       (tel--nargs form 2 2)
       (let* ((elem (or (tel--elem type) (tel--infer (nth 2 form) env)))
              (x (tel--term (nth 2 form) env elem)))
         (unless (tel--known-type elem)
           (tel--fail form "cannot tell the type of %s" (tel--show form)))
         (tel--app (list 'list elem) "List.replicate" (tel--term (nth 1 form) env 'nat)
                   (tel--ascribe x))))
      ('number-sequence
       (tel--nargs form 2 2)
       (let ((a (tel--at (tel--term (nth 1 form) env 'nat) 1024))
             (b (tel--at (tel--term (nth 2 form) env 'nat) 65)))
         (tel--mk '(list nat) 1023 (format "List.range' %s (%s + 1 - %s)" a b a))))
      ('apply
       (tel--nargs form 2 2)
       (pcase (tel--function-form (nth 1 form))
         ('append (let ((l (tel--list-arg (nth 2 form) env)))
                    (unless (tel--list-type-p (tel--elem (tel-term-type l)))
                      (tel--fail form "not a list of lists: %s" (tel--show (nth 2 form))))
                    (tel--method (tel--elem (tel-term-type l)) l "flatten")))
         ('+ (let ((l (tel--list-arg (nth 2 form) env)))
               (unless (memq (tel--elem (tel-term-type l)) '(nat int))
                 (tel--fail form "not a list of numbers: %s" (tel--show (nth 2 form))))
               (tel--method (tel--elem (tel-term-type l)) l "sum")))
         ('concat (tel--app 'string "String.join"
                            (tel--list-arg (nth 2 form) env '(list string))))
         (_ (tel--fail form "apply only takes #'append, #'+ or #'concat"))))
      ('seq-empty-p (tel--app 'bool "decide" (tel--prop `(null ,(nth 1 form)) env)))
      ('seq-contains-p
       (tel--nargs form 2 2)
       (tel--app 'bool "decide" (tel--prop `(member ,(nth 2 form) ,(nth 1 form)) env)))
      ;; Strings.  A character is a number in Lisp.
      ('concat (if (cdr form)
                   (cl-reduce (lambda (a b) (tel--binary "++" 65 'string a b))
                              (mapcar #'str (cdr form)))
                 (str "")))
      ('string-empty-p (tel--nargs form 1 1)
                       (tel--app 'bool "decide" (tel--prop `(equal ,(nth 1 form) "") env)))
      ((or 'string= 'string-equal)
       (tel--nargs form 2 2)
       (tel--app 'bool "decide" (tel--relation "=" (list (str (nth 1 form))
                                                         (str (nth 2 form))))))
      ((or 'string< 'string-lessp)
       (tel--nargs form 2 2)
       (tel--app 'bool "decide" (tel--relation "<" (list (str (nth 1 form))
                                                         (str (nth 2 form))))))
      ((and op (or 'string-prefix-p 'string-suffix-p))
       (tel--nargs form 2 2)
       (tel--mk 'bool 1023 (format "%s.%s %s" (if (stringp (tel--bare (nth 1 form)))
                                                   ;; The characters themselves,
                                                   ;; which grind can count.
                                                   (tel--lean-chars (tel--bare (nth 1 form)) form)
                                                 (chars (nth 1 form)))
                                   (if (eq op 'string-prefix-p) "isPrefixOf" "isSuffixOf")
                                   (chars (nth 2 form)))))
      ('string-to-list (tel--nargs form 1 1)
                       (tel--mk '(list nat) 1023
                                (format "%s.map Char.toNat" (chars (nth 1 form)))))
      ('string-to-char (tel--nargs form 1 1)
                       (tel--mk 'nat 1023 (format "(%s.map Char.toNat).headD 0"
                                                  (chars (nth 1 form)))))
      ('aref
       (tel--nargs form 2 2)
       (let ((i (tel--term (nth 2 form) env 'nat)))
         (tel--oblige form (format "%s < %s.length" (tel--at i 51) (tel--at (str (nth 1 form)) 1024))
                      "cannot show that the index in %s is in range" (tel--show form))
         (tel--mk 'nat 1023 (format "(%s.map Char.toNat).getD %s 0" (chars (nth 1 form))
                                    (tel--at i 1024)))))
      ('substring
       (tel--nargs form 2 3)
       (let* ((s (str (nth 1 form)))
              (index (lambda (x)
                       ;; A negative literal counts from the end.
                       (cond
                        ((and (integerp x) (< x 0))
                         (tel--mk 'nat 65 (format "%s.length - %d" (tel--at s 1024) (- x))))
                        ;; An int that cannot be negative here.
                        ((eq (tel--strip (tel--infer x env)) 'int)
                         (let ((i (tel--term x env 'int)))
                           (tel--oblige form (format "0 ≤ %s" (tel--at i 51))
                                        "cannot show that %s is not negative" (tel--show x))
                           (tel--method 'nat i "toNat")))
                        (t (tel--term x env 'nat)))))
              (from (funcall index (nth 2 form)))
              (to (if (nth 3 form) (funcall index (nth 3 form))
                    (tel--method 'nat s "length"))))
         (dolist (x (list (nth 2 form) (nth 3 form)))
           (when (and (integerp x) (< x 0))
             (tel--oblige form (format "%d ≤ %s.length" (- x) (tel--at s 1024))
                          "cannot show that the range in %s is valid" (tel--show form))))
         (tel--oblige form (format "%s ≤ %s ∧ %s ≤ %s.length" (tel--at from 51) (tel--at to 51)
                                   (tel--at to 51) (tel--at s 1024))
                      "cannot show that the range in %s is valid" (tel--show form))
         (tel--mk 'string 1023
                  (format "String.ofList ((%s.take %s).drop %s)" (chars (nth 1 form))
                          (tel--at to 1024) (tel--at from 1024)))))
      ('number-to-string
       (tel--nargs form 1 1)
       (let ((type (tel--strip (tel--infer (nth 1 form) env))))
         (unless (memq type '(nat int))
           (tel--fail form "number-to-string takes an integer here; Float.toString has a different format in Emacs"))
         (tel--app 'string "toString"
                   (tel--ascribe (tel--term (nth 1 form) env (tel--numeric (nth 1 form) env nil))))))
      ((or 'mapconcat 'string-join)
       (let* ((map (eq (car form) 'mapconcat))
              (_ (if map (tel--nargs form 2 3) (tel--nargs form 1 2)))
              (l (if map (tel--term `(mapcar ,(nth 1 form) ,(nth 2 form)) env '(list string))
                   (tel--list-arg (nth 1 form) env '(list string)))))
         (tel--method 'string (str (or (nth (if map 3 2) form) "")) "intercalate"
                      (tel--at l 1024))))
      ((or 'string-trim 'string-trim-left 'string-trim-right)
       ;; Only with the default of what is taken off: [ \t\n\r]+.
       (tel--nargs form 1 1)
       (tel--app 'string (pcase (car form)
                           ('string-trim "Tel.Str.trim")
                           ('string-trim-left "Tel.Str.trimLeft")
                           (_ "Tel.Str.trimRight"))
                 (str (nth 1 form))))
      ('string-search
       (tel--nargs form 2 2)
       (tel--app '(or null nat) "Tel.Str.search" (str (nth 1 form)) (str (nth 2 form))))
      ('string-replace
       (tel--nargs form 3 3)
       (let ((from (str (nth 1 form))))
         (tel--oblige form (format "%s ≠ \"\"" (tel--at from 51))
                      "cannot show that the string to replace in %s is not empty"
                      (tel--show form))
         (tel--method 'string (str (nth 3 form)) "replace"
                      (tel--at from 1024) (tel--at (str (nth 2 form)) 1024))))
      ('split-string
       (tel--nargs form 1 3)
       (let ((s (str (nth 1 form)))
             (sep (tel--bare (nth 2 form)))
             (omit (tel--bare (nth 3 form))))
         (unless (memq omit '(nil t))
           (tel--fail form "split-string needs nil or t for OMIT-NULLS"))
         (cond
          ;; Without separators, at whitespace, and empty parts are left out.
          ((null sep) (tel--app '(list string) "Tel.Str.words" s))
          ((and (stringp sep) (not (string-empty-p sep))
                (not (string-match-p "[][*+?.^$\\]" sep)))
           (let ((parts (tel--method '(list string) s "splitOn" (tel--lean-string sep form))))
             (if omit (tel--method '(list string) parts "filter" "(· ≠ \"\")") parts)))
          (t (tel--fail form "split-string takes only a literal separator, without \
characters that mean something in a regexp")))))
      ('format (tel--format form env))
      ((or 'string-match 'string-match-p)
       ;; Where nothing reads the match data, string-match only tells where.
       (tel--nargs form 2 3)
       (when (assq 'case-fold-search env)
         (tel--fail form "case-fold-search is bound here; tel takes it as t"))
       (tel--app '(or null nat) "Tel.Match.position"
                 (tel--mk 'string 1024 (tel--regexp (nth 1 form)))
                 (tel--mk 'bool 1024 "true")
                 (str (nth 2 form))
                 (tel--regex-start-arg form (nth 2 form) (nth 3 form) env)))
      ('tel--regex-data
       (tel--app '(list (or null (cons nat nat))) "Tel.Match.data"
                 (tel--mk 'string 1024 (tel--regexp (nth 1 form)))
                 (tel--mk 'bool 1024 (if (nth 2 form) "true" "false"))
                 (str (nth 3 form))
                 (tel--regex-start-arg form (nth 3 form) (nth 4 form) env)))
      ('tel--regex-start
       (tel--app '(or null nat) "Tel.Match.start"
                 (tel--term (nth 1 form) env '(list (or null (cons nat nat))))))
      ((or 'tel--regex-group 'tel--regex-bound)
       (let ((md (tel--term (nth 1 form) env '(list (or null (cons nat nat))))))
         ;; After a failed search Emacs leaves the match data as it was.
         (tel--oblige form (format "Tel.Match.start %s ≠ none" (tel--at md 1024))
                      "cannot show that the string-match before %s found something"
                      (tel--show (cadr (nth 4 form))))
         (if (eq (car form) 'tel--regex-group)
             (tel--app '(or null string) "Tel.Match.group" md
                       (tel--term (nth 2 form) env 'nat) (str (nth 3 form)))
           (tel--app '(or null nat) "Tel.Match.bound" md (tel--term (nth 2 form) env 'nat)
                     (tel--mk 'bool 1024 (if (nth 3 form) "true" "false"))))))
      ('propertize
       ;; Text properties are not modelled: equal and string= ignore them.
       (tel--nargs form 1)
       (dolist (p (cddr form))
         (unless (or (not (consp p)) (eq (car p) 'quote))
           (tel--fail p "a property of propertize must be a constant or a variable"))
         (when (and (symbolp p) p (not (eq p t)) (not (keywordp (bare-symbol p)))
                    (not (assq (bare-symbol p) env)))
           (tel--fail p "%s is not a local variable or an argument here" (bare-symbol p))))
       (str (nth 1 form)))
      ('make-string
       (tel--nargs form 2 2)
       (unless (natnump (nth 2 form))
         (tel--fail form "make-string needs a literal character"))
       (tel--mk 'string 1023
                (format "String.ofList (List.replicate %s (%s.toList.headD ' '))"
                        (tel--at (tel--term (nth 1 form) env 'nat) 1024)
                        (tel--lean-string (string (nth 2 form)) form)))))))

(defun tel--regexp (form)
  "Return the Lean text of the regexp FORM, a string that Emacs reads."
  (let ((re (tel--bare form)))
    (unless (stringp re)
      (tel--fail form "a regexp must be a literal string here"))
    (condition-case err (string-match-p re "")
      (invalid-regexp (tel--fail form "invalid regexp: %s" (cadr err))))
    (tel--lean-string re form)))

(defun tel--regex-start-arg (form string start env)
  "Return the term where a search of STRING in FORM starts: START, or 0."
  (if (null start) (tel--mk 'nat 1024 "0")
    (let ((i (tel--term start env 'nat)))
      (tel--oblige form (format "%s ≤ %s.length" (tel--at i 51)
                                (tel--at (tel--term string env 'string) 1024))
                   "cannot show that the start in %s is within the string" (tel--show form))
      i)))

(defun tel--then-parts (args form what)
  "Return the premises and the conclusion in ARGS, part of FORM.
ARGS is P... :then Q, or without :then, where Q is the last.  WHAT names
FORM in a message."
  (let ((mark (cl-position-if (lambda (a) (and (symbolp a) (eq (bare-symbol a) :then))) args)))
    (if (null mark)
        (progn
          (when (cl-some #'keywordp (mapcar #'tel--bare args))
            (tel--fail form "%s takes premises, then :then and the conclusion" what))
          args)
      (when (or (= mark 0) (/= mark (- (length args) 2))
                (cl-some #'keywordp (mapcar #'tel--bare (remq (nth mark args) args))))
        (tel--fail form "%s needs at least one premise before :then and one conclusion after it"
                   what))
      (append (seq-take args mark) (last args)))))

(defun tel--format (form env)
  "Translate the call FORM of format in ENV.
The format is a literal with %s, %d and %%, and %s takes a string or a
number."
  (let ((spec (tel--bare (nth 1 form)))
        (args (nthcdr 2 form))
        (pieces nil) (text "") (i 0))
    (unless (stringp spec)
      (tel--fail form "format needs a literal format string"))
    (cl-flet ((flush () (unless (string-empty-p text)
                          (push (tel--mk 'string 1024 (tel--lean-string text form)) pieces)
                          (setq text ""))))
      (while (< i (length spec))
        (let ((c (aref spec i)))
          (if (not (eq c ?%)) (setq text (concat text (string c)) i (1+ i))
            (let ((d (and (< (1+ i) (length spec)) (aref spec (1+ i)))))
              (setq i (+ i 2))
              (pcase d
                (?% (setq text (concat text "%")))
                ((or ?s ?d)
                 (unless args (tel--fail form "format has more %%-sequences than arguments"))
                 (flush)
                 (let* ((a (pop args))
                        (type (tel--strip (tel--infer a env))))
                   (push (cond ((and (eq d ?s) (eq type 'string)) (tel--term a env 'string))
                               ((memq type '(nat int))
                                (tel--app 'string "toString" (tel--ascribe (tel--term a env type))))
                               (t (tel--fail a "format %%%c takes %s here, not %s" d
                                             (if (eq d ?s) "a string or a number" "a number")
                                             (tel--type-name type))))
                         pieces)))
                (_ (tel--fail form "format takes only %%s, %%d and %%%%")))))))
      (flush))
    (when args (tel--fail (car args) "format has more arguments than %%-sequences"))
    (if (null pieces) (tel--mk 'string 1024 "\"\"")
      (cl-reduce (lambda (a b) (tel--binary "++" 65 'string a b)) (nreverse pieces)))))

(defun tel--call-function (fn form env)
  "Translate FORM, a call to the declared function FN, in ENV."
  (let* ((_ (tel--nargs form (length (tel-function-args fn)) (length (tel-function-args fn))))
         (bindings (tel--bind-params fn (cdr form) env))
         (params (cl-loop for (name . type) in (tel-function-args fn)
                          collect (cons name (tel--substitute type bindings))))
         (result (tel--substitute (tel-function-type fn) bindings)))
    (dolist (p (tel-function-types fn))
      (let ((value (alist-get p bindings)))
        (unless (and (tel--known-type value) (tel--without-nil-p value))
          (tel--fail form "the type %s must be known and without nil, but is %s"
                     p (tel--type-name value)))))
    (cl-pushnew (tel-function-name fn) tel--calls)
    (let ((args (cl-loop for arg in (cdr form) for (_ . type) in params
                         collect (if (eq (car-safe type) 'function)
                                     (tel--function arg env (nth 1 type) (nth 2 type))
                                   (tel--term arg env type)))))
      (when (tel-function-requires fn)
        ;; The caller's variables stay visible below the parameters, so
        ;; that no binder in the precondition captures them.
        (let* ((tel--in-requires t)
               (goal (tel--prop
                     (tel-function-requires fn)
                     (append (cl-loop for a in args for (p . type) in params
                                      collect (cons p (cons type (tel--at (tel--ascribe a)
                                                                          1024))))
                             env))))
          (tel--oblige form (tel--at goal 0)
                       "cannot show that %s satisfies the :requires of %s"
                       (tel--show form) (tel-function-name fn))))
      (if args (apply #'tel--app result (tel-function-lean-name fn)
                      (if bindings (mapcar #'tel--ascribe args) args))
        (tel--mk result 1024 (tel-function-lean-name fn))))))

(defun tel--widens-p (from to)
  "Return non-nil if every value of FROM is a value of TO."
  (or (equal from to)
      (and (eq from 'nat) (eq to 'int))
      (and (tel--option-type-p to) (not (tel--option-type-p from))
           (tel--widens-p from (nth 2 to)))
      (and (tel--list-type-p from) (tel--list-type-p to)
           (tel--widens-p (tel--elem from) (tel--elem to)))))
(defun tel--coerce (term type form)
  "Return TERM converted to TYPE, or fail and blame FORM."
  (let ((from (tel-term-type term)))
    (cond
     ((or (null type) (equal from type)) term)
     ((and (eq from 'nat) (eq type 'int))
      (tel--mk 'int 1024
               (if (= (tel-term-prec term) 1024)
                   (format "(%s : Int)" (tel-term-text (tel--ascribe term)))
                 (format "((%s : Nat) : Int)" (tel-term-text term)))))
     ;; A value where nil is possible, and the other way round.
     ((tel--option-type-p type)
      (let ((inner (tel--coerce term (nth 2 type) form)))
        (tel--mk type 1023 (concat "some " (tel--at inner 1024))
                 (tel-term-open inner))))
     ((tel--option-type-p from)
      (tel--oblige form (format "%s ≠ none" (tel--at (tel--ascribe term) 51))
                   "cannot show that %s is not nil" (tel--show form))
      (tel--coerce (tel--method (nth 2 from) term "getD" (tel--default (nth 2 from)))
                   type form))
     ;; The same Lisp list, with elements of a wider type.
     ((and (tel--list-type-p type) (tel--list-type-p from)
           (tel--widens-p (tel--elem from) (tel--elem type)))
      (tel--method type term "map"
                   (format "(fun e => %s)"
                           (tel--at (tel--coerce (tel--mk (tel--elem from) 1024 "e")
                                                 (tel--elem type) form)
                                    0))))
     (t (tel--fail form "%s has type %s, but %s is needed" (tel--show form)
                   (tel--type-name from) (tel--type-name type))))))

(defun tel--nargs (form min &optional max)
  "Fail unless FORM has at least MIN and at most MAX arguments."
  (let ((n (length (cdr form))))
    (when (or (< n min) (and max (> n max)))
      (tel--fail form "wrong number of arguments: %s" (tel--show form)))))

(defun tel--numeric (form env expected)
  "Return the numeric type at which to translate FORM in ENV."
  (let ((type (if (eq expected 'int) 'int (tel--strip (tel--infer form env)))))
    (unless (memq type '(nat int))
      (tel--fail form "not a number: %s" (tel--show form)))
    type))

(defun tel--binary (op prec type a b)
  "Return the left-associative application of OP at PREC to A and B."
  (tel--mk type prec
           (format "%s %s %s" (tel--at a prec) op (tel--at b (1+ prec)))
           (and (tel-term-open a) (tel-term-open b))))

(defun tel--app (type fn &rest args)
  "Return FN applied to ARGS as a term of TYPE."
  (tel--mk type 1023
           (mapconcat #'identity
                      (cons fn (mapcar (lambda (a) (tel--at a 1024)) args)) " ")))

(defun tel--method (type term method &rest args)
  "Return TERM.METHOD applied to ARGS, text, as a term of TYPE."
  (tel--mk type (if args 1023 1024)
           (string-join (cons (format "%s.%s" (tel--at (tel--ascribe term) 1024)
                                      method)
                              args)
                        " ")))

(defun tel--lean-float (x)
  "Return Lean text for the Emacs float X."
  (cond ((isnan x) "Float.nan")
        ((= x 1.0e+INF) "Float.inf")
        ((= x -1.0e+INF) "-Float.inf")
        (t (number-to-string x))))

(defun tel--data (x type form)
  "Return the quoted datum X at TYPE; blame FORM on failure."
  (pcase type
    ((and 'nat (guard (natnump x))) (tel--mk 'nat 1024 (format "%d" x) t))
    ((and 'int (guard (integerp x)))
     (tel--mk 'int (if (< x 0) 75 1024) (format "%d" x) t))
    ((and 'float (guard (floatp x)))
     (let ((text (tel--lean-float x)))
       (tel--mk 'float (if (string-prefix-p "-" text) 75 1024) text t)))
    ((and 'rat (guard (tel-rat-value-p x)))
     (tel--mk 'rat 1024
              (format "(Rat.divInt (%d) %d)"
                      (tel-rat-value-num x) (tel-rat-value-den x))
              t))
    ((and 'bool (guard (memq x '(t nil))))
     (tel--mk 'bool 1024 (if x "true" "false")))
    ((and 'string (guard (stringp x)))
     (tel--mk 'string 1024 (tel--lean-string x form)))
    ((and (pred tel--enum-p)
          (let (and c (pred identity)) (assq x (tel-named-constructors (tel--named type)))))
     (tel--mk type 1024 (format "%s.%s" (tel--lean-type type) (cdr c))))
    ((and (pred tel--variant-p)
          (let (and c (pred identity))
            (assq (if (consp x) (car x) x) (tel-named-constructors (tel--named type))))
          (guard (not (eq (car c) :other)))
          (guard (eql (if (consp x) (proper-list-p (cdr x)) 0) (length (cddr c))))
          ;; (tag) is not the symbol tag.
          (guard (eq (consp x) (and (cddr c) t))))
     (if (null (cddr c))
         (tel--mk type 1024 (format "%s.%s" (tel--lean-type type) (cadr c)))
       (apply #'tel--app type (format "%s.%s" (tel--lean-type type) (cadr c))
              (cl-loop for a in (cdr x) for ty in (cddr c)
                       collect (tel--ascribe (tel--data a ty form))))))
    ;; Any other symbol, where the variant has :other.
    ((and (pred tel--variant-p)
          (guard (and x (symbolp x) (not (keywordp x))
                      (assq :other (tel-named-constructors (tel--named type))))))
     (tel--app type (format "%s.other" (tel--lean-type type))
               (tel--mk 'string 1024 (tel--lean-string (symbol-name x) form))))
    ((and (pred tel--struct-p) (guard (recordp x)))
     (apply #'tel--app type (concat (tel--lean-type type) ".mk")
            (cl-loop for slot in (tel-named-slots (tel--named type)) for i from 1
                     collect (tel--data (aref x i) (nth 1 slot) form))))
    (`(or null ,elem)
     (if (null x) (tel--mk type 1024 "none" t)
       (let ((inner (tel--data x elem form)))
         (tel--mk type 1023 (concat "some " (tel--at inner 1024)) (tel-term-open inner)))))
    ((and `(cons ,a ,b) (guard (consp x)))
     (tel--pair type (tel--data (car x) a form) (tel--data (cdr x) b form)))
    ((and `(list ,elem) (guard (proper-list-p x)))
     (let ((items (mapcar (lambda (e) (tel--data e elem form)) x)))
       (tel--mk type 1024
                (format "[%s]" (mapconcat #'tel-term-text items ", "))
                (cl-every #'tel-term-open items))))
    (_ (tel--fail form "%s is not a value of type %s" (tel--show form)
                  (tel--type-name type)))))

(defun tel--pair (type a b)
  "Return the pair of A and B as a term of TYPE."
  (tel--mk type 1024 (format "(%s, %s)" (tel--at a 0) (tel--at b 0))
           (or (tel-term-open a) (tel-term-open b))))

(defun tel--if (cond-form then else env type form)
  "Translate a conditional.
THEN and ELSE are functions that return the branches.  COND-FORM is
translated in ENV, and FORM is blamed if TYPE is unknown."
  (unless (tel--known-type type)
    (tel--fail form "cannot tell the type of %s" (tel--show form)))
  (let* ((c (tel--prop cond-form env))
         (a (tel--with-context (tel--hyp c) (funcall then)))
         (b (tel--with-context (tel--hyp (tel--neg c)) (funcall else))))
    (tel--mk type 0
             (format "if %s then %s else %s" (tel--at c 0) (tel--at a 0)
                     (tel--at b 0))
             (and (tel-term-open a) (tel-term-open b)))))

(defun tel--let (form env type)
  "Translate the let or let* FORM in ENV at TYPE."
  (pcase-let ((`(,op ,bindings ,body) form))
    (let ((inner env) (context tel--context) (lets nil))
      (dolist (b (tel--proper-list bindings))
        (unless (and (proper-list-p b) (= (length b) 2))
          (tel--fail b "binding needs a value: %s" (tel--show b)))
        (let* ((symbol (tel--check-local (car b)))
               (scope (if (eq op 'let*) inner env))
               (vtype (tel--infer (cadr b) scope))
               (name (tel--fresh symbol inner)))
          (unless (tel--known-type vtype)
            (tel--fail b "cannot tell the type of %s" (tel--show (cadr b))))
          (let ((value (let ((tel--context context))
                         (tel--term (cadr b) scope vtype))))
            (push (format "let %s : %s := %s; " name (tel--lean-type vtype)
                          (tel--at value 0))
                  lets)
            (push (format "∀ (%s : %s), %s = %s → " name (tel--lean-type vtype)
                          name (tel--at (tel--ascribe value) 51))
                  context)
            (push (cons symbol (cons vtype name)) inner))))
      (let* ((tel--context context)
             (result (tel--term body inner type)))
        (tel--mk (tel-term-type result) 0
                 (concat (apply #'concat (nreverse lets)) (tel--at result 0))
                 (tel-term-open result))))))

(defun tel--cond (clauses env type form)
  "Translate the cond CLAUSES in ENV at TYPE; blame FORM on failure."
  (pcase clauses
    ('nil (tel--term nil env type))
    (`((t ,body)) (tel--term body env type))
    (`((,test ,body) . ,rest)
     (tel--if test
              (lambda () (tel--term body env type))
              (lambda () (tel--cond rest env type form))
              env type form))
    (_ (tel--fail (or (car clauses) form)
                  "cond clauses need a test and one body form"))))

(defun tel--list-arg (form env &optional expected)
  "Translate FORM, which must be a list, in ENV at type EXPECTED if known."
  (let ((type (or expected (tel--infer form env))))
    (unless (and (tel--list-type-p type) (tel--known-type type))
      (tel--fail form "not a list of known type: %s" (tel--show form)))
    (tel--term form env type)))

(defun tel--clipped-difference (form env)
  "Return (A B...) if FORM is (max 0 (- A B...)) on natural numbers in ENV.
That is what Lean's subtraction on Nat computes."
  (pcase form
    ((or `(max 0 (- ,a . ,rest)) `(max (- ,a . ,rest) 0))
     (and rest (eq 'nat (tel--strip (tel--infer-all (cons a rest) env)))
          (cons a rest)))))

(defun tel--float-arith (form env)
  "Translate the arithmetic FORM in ENV at type Float."
  (let* ((op (bare-symbol (car form)))
         (args (mapcar (lambda (a) (tel--float-arg a env)) (cdr form)))
         (one (tel--mk 'float 1024 "1.0" t)))
    (cl-flet ((minus (a b) (tel--binary "-" 65 'float a b)))
      (pcase op
        ('+ (if args (cl-reduce (lambda (a b) (tel--binary "+" 65 'float a b)) args)
              (tel--mk 'float 1024 "0.0" t)))
        ('* (if args (cl-reduce (lambda (a b) (tel--binary "*" 70 'float a b)) args)
              one))
        ('- (cond ((null args) (tel--mk 'float 1024 "0.0" t))
                  ((cdr args) (cl-reduce #'minus args))
                  (t (tel--mk 'float 75 (concat "-" (tel--at (car args) 76))
                              (tel-term-open (car args))))))
        ('1+ (tel--nargs form 1 1) (tel--binary "+" 65 'float (car args) one))
        ('1- (tel--nargs form 1 1) (minus (car args) one))
        ((or 'max 'min)
         (tel--nargs form 1)
         (let ((types (mapcar (lambda (a) (tel--strip (tel--infer a env))) (cdr form))))
           (unless (cl-every (lambda (ty) (eq ty 'float)) types)
             (tel--fail form "max and min need all float arguments when a float is used")))
         (cl-reduce (lambda (a b)
                      (let ((r (tel--app 'float
                                         (if (eq op 'max) "Float.maximum" "Float.minimum")
                                         a b)))
                        (setf (tel-term-open r)
                              (and (tel-term-open a) (tel-term-open b)))
                        r))
                    args))
        ('/ (tel--nargs form 2)
            (cl-reduce (lambda (a b) (tel--binary "/" 70 'float a b)) args))
        (_ (tel--fail form "%s is not supported on floats" op))))))

(defun tel--arith (form env expected)
  "Translate the arithmetic FORM in ENV, at type EXPECTED if it is int."
  (if (cl-some (lambda (a) (eq (tel--strip (tel--infer a env)) 'float)) (cdr form))
      (tel--float-arith form env)
  (let* ((type (tel--numeric form env expected))
         (op (bare-symbol (car form)))
         (args (mapcar (lambda (a) (tel--term a env type)) (cdr form)))
         (one (tel--mk type 1024 "1" t))
         (nat (eq type 'nat)))
    (cl-flet ((minus (a b)
                (when nat
                  (tel--oblige form
                               (format "%s ≤ %s" (tel--at b 51) (tel--at a 51))
                               "cannot show that %s is not negative"
                               (tel--show form)))
                (tel--binary "-" 65 type a b))
              (divide (a b fn sym)
                (unless (string-match-p "\\`-?[0-9]*[1-9][0-9]*\\'"
                                        (tel-term-text b))
                  (tel--oblige form (format "%s ≠ 0" (tel--at (tel--ascribe b) 51))
                               "cannot show that the divisor in %s is not zero"
                               (tel--show form)))
                (if (or nat (null fn)) (tel--binary sym 70 type a b)
                  (setq tel--uses-division t)
                  (tel--app type fn a b))))
      (pcase op
        ('+ (if args (cl-reduce (lambda (a b) (tel--binary "+" 65 type a b)) args)
              (tel--mk type 1024 "0" t)))
        ('* (if args (cl-reduce (lambda (a b) (tel--binary "*" 70 type a b)) args)
              one))
        ('- (cond ((null args) (tel--mk type 1024 "0" t))
                  ((cdr args) (cl-reduce #'minus args))
                  (t (tel--mk 'int 75 (concat "-" (tel--at (car args) 76))
                              (tel-term-open (car args))))))
        ('1+ (tel--nargs form 1 1) (tel--binary "+" 65 type (car args) one))
        ('1- (tel--nargs form 1 1) (minus (car args) one))
        ((or 'max 'min)
         (tel--nargs form 1)
         (cl-reduce (lambda (a b)
                      (let ((r (tel--app type (symbol-name op) a b)))
                        (setf (tel-term-open r)
                              (and (tel-term-open a) (tel-term-open b)))
                        r))
                    args))
        ('/ (tel--nargs form 2)
            (cl-reduce (lambda (a b) (divide a b "Int.tdiv" "/")) args))
        ('% (tel--nargs form 2 2)
            (divide (car args) (cadr args) "Int.tmod" "%"))
        ;; For a divisor that is not negative this is Lean's own `%',
        ;; which Lean knows much more about.
        ((and 'mod (guard (not nat)) (guard (eql (length args) 2))
              (guard (eq 'nat (tel--strip (tel--infer (nth 2 form) env)))))
         (divide (car args) (cadr args) nil "%"))
        ('mod (tel--nargs form 2 2)
              (divide (car args) (cadr args) "Int.fmod" "%")))))))

(defun tel--check-builtin (form)
  "Fail if the file redefines the operator of FORM."
  (when (and (memq (bare-symbol (car form)) tel--file-functions)
             (memq (bare-symbol (car form)) tel--operators))
    (tel--fail form "the file redefines the built-in %s" (tel--show (car form)))))

(defun tel--raw (form env)
  "Return the text of the lean FORM, if it is allowed here.
It is Lean text, applied to any arguments, which are translated in ENV."
  (unless tel--in-statement
    (tel--fail form "lean can only be used in a statement or a proof"))
  (unless (stringp (cadr form))
    (tel--fail form "lean needs a string"))
  (if (null (cddr form)) (cadr form)
    (string-join (cons (format "(%s)" (cadr form))
                       (mapcar (lambda (a)
                                 (tel--at (if (tel--function-form a)
                                              (tel--fail a "a function cannot be an argument here")
                                            (tel--ascribe (tel--term a env nil)))
                                          1024))
                               (cddr form)))
                 " ")))

(defun tel--term (form env type)
  "Translate the expression FORM in ENV to a term of TYPE.
TYPE may be nil if FORM determines its own type."
  (if (eq type 'prop)
      (tel--prop form env)
    (let ((term (tel--term-1 form env type)))
      (tel--coerce term type form))))

(defun tel--term-1 (form env type)
  "Translate FORM in ENV; TYPE guides the result but is not enforced."
  (pcase form
    ((pred integerp)
     (tel--data form (if (or (eq (tel--strip type) 'int) (< form 0)) 'int 'nat) form))
    ((pred floatp) (tel--data form 'float form))
    ((pred stringp) (tel--data form 'string form))
    ('nil (if (tel--known-type type) (tel--data nil type form)
            (tel--fail form "nil is ambiguous here: false or the empty list?")))
    ('t (tel--data t (if (tel--enum-p (tel--strip type)) (tel--strip type) 'bool) form))
    ((pred symbolp)
     (let ((entry (cdr (assq (bare-symbol form) env)))
           (constant (assq (bare-symbol form) tel--file-constants)))
       (cond
        (entry (tel--mk (car entry) 1024 (cdr entry)))
        (constant (tel--compound (list 'quote (cdr constant)) env
                                 (if (tel--known-type type) type
                                   (tel--data-type (cdr constant)))))
        ((eq (bare-symbol form) 'float-pi)
         (tel--data (symbol-value 'float-pi) 'float form))
        (t (tel--fail form "unknown variable: %s" (tel--show form))))))
    ((pred atom) (tel--fail form "unsupported value: %s" (tel--show form)))
    (`(literal-length ,(and (pred stringp) literal))
     (tel--proper-list form)
     (tel--nargs form 1 1)
     (tel--app 'nat "String.length" (tel--mk 'string 1024 (tel--lean-string literal form))))
    (_ (tel--proper-list form)
       (unless (symbolp (car form))
         (tel--fail form "unsupported call: %s" (tel--show form)))
       (tel--check-builtin form)
       (tel--compound form env (or type (tel--infer form env))))))

(defun tel--expand-backquote (x)
  "Return the backquoted X as calls of list, cons and quote."
  (pcase x
    (`(,'\, ,form) form)
    ((and (pred consp) (pred proper-list-p)
          (guard (not (memq (car (last x 2)) '(\,)))))
     (cons 'list (mapcar #'tel--expand-backquote x)))
    (`(,a . ,b) (list 'cons (tel--expand-backquote a) (tel--expand-backquote b)))
    ((or (pred integerp) (pred floatp) (pred stringp) 'nil 't) x)
    (_ (list 'quote x))))

(defun tel--matched-type-p (type)
  "Return non-nil if pcase on a value of TYPE becomes Lean's match.
That is so for a variant, a list, and a variant or nil."
  (or (tel--variant-p type) (and (tel--list-type-p type) (tel--known-type type))
      (and (tel--option-type-p type) (tel--variant-p (nth 2 type)))))

(defun tel--nil-pattern-p (pattern)
  "Return non-nil if PATTERN matches nil and nothing else."
  (member (tel--bare pattern) '(nil 'nil)))

;;;; Matching on variants and lists
;;
;; A variant is a symbol or a list that starts with one, so Lisp tells
;; its cases apart with pcase.  That becomes Lean's match, which also
;; lets Lean see that recursion on the parts ends.

(defun tel--pattern-types (pattern type &optional narrowed)
  "Return the variables that PATTERN binds in a value of TYPE.
The result is part of an environment, without Lean names.  Return `bad'
elements never: a pattern that does not fit is left to `tel--match'.
TYPE may be (or null T); NARROWED means that nil was matched before, so
that a variable is a T."
  (pcase pattern
    ('_ nil)
    ((and (guard (tel--option-type-p type)) (pred symbolp) (guard narrowed)
          (guard (tel--catch-all-p pattern)))
     (list (cons (bare-symbol pattern) (cons (nth 2 type) ""))))
    ((and (guard (tel--option-type-p type)) `(,'\` ,q))
     (tel--quoted-pattern-types q (nth 2 type)))
    ((or 'nil 't (pred keywordp)) nil)
    ((pred symbolp) (list (cons (bare-symbol pattern) (cons type ""))))
    (`(,'\` ,q) (tel--quoted-pattern-types q type))))

(defun tel--quoted-pattern-types (q type)
  "Do the work of `tel--pattern-types' for the backquoted Q."
  (pcase q
    (`(,'\, ,pattern) (tel--pattern-types pattern type))
    ((and `(,(and tag (pred symbolp) (pred identity)) . ,parts)
          (guard (and (tel--variant-p type) (proper-list-p parts))))
     (cl-loop for p in parts
              for ty in (cddr (assq (bare-symbol tag)
                                    (tel-named-constructors (tel--named type))))
              append (tel--quoted-pattern-types p ty)))
    ((and `(,a . ,b) (guard (memq (car-safe type) '(list cons))))
     (append (tel--quoted-pattern-types a (nth 1 type))
             (tel--quoted-pattern-types b (if (tel--list-type-p type) type (nth 2 type)))))))

(defun tel--catch-all-p (pattern)
  "Return non-nil if PATTERN matches everything."
  (and (symbolp pattern) pattern (not (eq pattern t)) (not (keywordp (bare-symbol pattern)))))

(defun tel--exhaustive-p (clauses type)
  "Return non-nil if the pcase CLAUSES cover every value of TYPE.
TYPE is a variant or a list type."
  (or (cl-some (lambda (c) (tel--catch-all-p (car-safe c))) clauses)
      (and (tel--option-type-p type)
           (cl-some (lambda (c) (tel--nil-pattern-p (car-safe c))) clauses)
           (tel--exhaustive-p clauses (nth 2 type)))
      (and (tel--list-type-p type)
           (cl-some (lambda (c) (member (tel--bare (car-safe c)) '(nil 'nil (\` nil)))) clauses)
           (cl-some (lambda (c)
                      (pcase (car-safe c)
                        (`(,'\` ((,'\, ,a) . (,'\, ,b)))
                         (and (tel--catch-all-p a) (tel--catch-all-p b)))))
                    clauses))
      (and (tel--variant-p type)
      (cl-every
       (lambda (constructor)
         (cl-some
          (lambda (c)
            (cl-labels
                ((covers (p)
                   (pcase p
                     (`(quote ,s) (and (null (cddr constructor)) (eq s (car constructor))))
                     (`(or . ,ps) (cl-some #'covers ps))
                     (`(,'\` (,tag . ,parts))
                      (and (eq tag (car constructor)) (proper-list-p parts)
                           (cl-every (lambda (q) (pcase q
                                                   (`(,'\, ,v) (tel--catch-all-p v))))
                                     parts))))))
              (covers (car-safe c))))
          clauses))
       (tel-named-constructors (tel--named type))))))

(defun tel--match (form env type)
  "Translate the pcase FORM on a variant in ENV to a term of TYPE."
  (pcase-let* ((`(,_ ,value . ,clauses) form)
               (vtype (tel--infer value env))
               (scrutinee (tel--term value env vtype))
               ;; A variant or nil: after a clause for nil, a variable
               ;; is the variant.
               (option (and (tel--option-type-p vtype) (nth 2 vtype)))
               (narrowed nil))
    (unless (tel--known-type type)
      (tel--fail form "cannot tell the type of %s" (tel--show form)))
    (cl-labels
        ((bad (p) (tel--fail (if (tel--find-pos p) p form) "%s is not a pattern for type %s"
                             (tel--show p) (tel--type-name vtype)))
         ;; Patterns return Lean text; the same text is an expression.
         (pattern (p ty)
           (pcase p
             ('_ "_")
             ((pred integerp) (constant p ty))
             ((pred stringp) (constant p ty))
             ((or 'nil 't) (constant p ty))
             ((pred symbolp)
              (let* ((symbol (tel--check-local p)) (name (tel--fresh symbol env)))
                (push (cons symbol (cons ty name)) env)
                name))
             (`(quote ,x) (constant (tel--bare x) ty))
             (`(,'\` ,q) (quoted q ty))
             (_ (bad p))))
         (constant (x ty)
           (let ((term (tel--data x ty form)))
             (if (eq (car-safe ty) 'or) (format "(%s)" (tel-term-text term))
               (tel-term-text term))))
         (quoted (q ty)
           (pcase q
             (`(,'\, ,p) (pattern p ty))
             ((and `(,(and tag (pred symbolp) (pred identity)) . ,parts)
                   (guard (and (tel--variant-p ty) (not (keywordp (bare-symbol tag))))))
              (let ((c (assq (bare-symbol tag) (tel-named-constructors (tel--named ty)))))
                (unless (and c (eql (proper-list-p parts) (length (cddr c)))) (bad q))
                (format "(%s.%s %s)" (tel--lean-type ty) (cadr c)
                        (string-join (cl-mapcar #'quoted parts (cddr c)) " "))))
             ((and `(,a . ,b) (guard (eq (car-safe ty) 'list)))
              (let ((head (quoted a (nth 1 ty)))) (format "(%s :: %s)" head (quoted b ty))))
             ((and `(,a . ,b) (guard (eq (car-safe ty) 'cons)))
              (let ((head (quoted a (nth 1 ty)))) (format "(%s, %s)" head (quoted b (nth 2 ty)))))
             ((and (pred consp) (guard (tel--option-type-p ty)))
              (format "(some %s)" (quoted q (nth 2 ty))))
             ((pred consp) (bad q))
             (_ (constant (tel--bare q) ty))))
         (top (p)
           (cond ((not option) (pattern p vtype))
                 ((eq p '_) "_")
                 ((tel--nil-pattern-p p) "none")
                 ((tel--catch-all-p p)
                  (if narrowed (format "(some %s)" (pattern p option)) (pattern p vtype)))
                 (t (format "(some %s)" (pattern p option)))))
         (arm (p body)
           (let* ((outer env)
                  (alternatives (if (eq (car-safe p) 'or) (cdr p) (list p)))
                  (texts (mapcar (lambda (a)
                                   (setq env outer)
                                   (prog1 (top a)
                                     (when (and (cdr alternatives) (not (eq env outer)))
                                       (tel--fail form "variables inside `or' patterns are not supported"))))
                                 alternatives))
                  (binders (cl-loop for b in env until (memq b outer)
                                    collect (format "(%s : %s)" (cddr b) (tel--lean-type (cadr b)))))
                  (known (if (or (cdr texts) (tel--catch-all-p p) (string-search "_" (car texts))) ""
                           (format "%s = %s → " (tel--at scrutinee 51) (car texts))))
                  (term (tel--with-context
                            (concat (tel--binder-context (reverse binders)) known)
                          (tel--term body env type))))
             (setq env outer)
             (when (tel--nil-pattern-p p) (setq narrowed t))
             (format "| %s => %s" (string-join texts " | ") (tel--at term 1)))))
      (progn
        (tel--mk type 0
                 (format "match %s with %s%s" (tel--at scrutinee 0)
                         (mapconcat (lambda (c)
                                      (unless (eql (proper-list-p c) 2)
                                        (tel--fail form "pcase clauses need a pattern and one body form"))
                                      (arm (car c) (cadr c)))
                                    clauses " ")
                         (if (tel--exhaustive-p clauses vtype) ""
                           (format " | _ => %s" (tel--at (tel--term nil env type) 1)))))))))

(defun tel--expand-pcase (form)
  "Rewrite the pcase FORM with cond and let*.
Patterns are constants, variables, _, `or' of constants, and backquoted
conses of patterns."
  (pcase-let* ((`(,_ ,value . ,clauses) form)
               (simple (symbolp value))
               (it (if simple value 'pcase-value)))
    (cl-labels
        ((match (pat x)
           ;; Return (TESTS . BINDINGS) for PAT against the expression X.
           (pcase pat
             ('_ nil)
             ((or 'nil 't (pred keywordp) (pred integerp) (pred stringp))
              (list (list `(equal ,x ,pat))))
             ((pred symbolp) (list nil (list pat x)))
             (`(quote ,_) (list (list `(equal ,x ,pat))))
             (`(or . ,pats)
              (list (list `(or ,@(mapcar (lambda (p)
                                           (let ((m (match p x)))
                                             (when (or (cdr m) (null (car m)))
                                               (unsupported pat))
                                             `(and ,@(car m))))
                                         pats)))))
             (`(,'\` ,q) (backquote q x))
             (_ (unsupported pat))))
         (backquote (q x)
           (pcase q
             (`(,'\, ,pat) (match pat x))
             ((pred consp)
              (let ((a (backquote (car q) `(car ,x))) (b (backquote (cdr q) `(cdr ,x))))
                (cons `((consp ,x) ,@(car a) ,@(car b)) (append (cdr a) (cdr b)))))
             ('nil (list (list `(null ,x))))
             (_ (list (list `(equal ,x (quote ,q)))))))
         (unsupported (pat)
           (tel--fail (if (tel--find-pos pat) pat form) "unsupported pattern: %s"
                      (tel--show pat))))
      (let ((body
             `(cond
               ,@(cl-loop
                  for c in clauses
                  collect
                  (progn
                    (unless (eql (proper-list-p c) 2)
                      (tel--fail form "pcase clauses need a pattern and one body form"))
                    (pcase-let ((`(,tests . ,bindings) (match (car c) it)))
                      (list (cond ((null tests) t) ((cdr tests) `(and ,@tests))
                                  (t (car tests)))
                            (if bindings `(let* ,bindings ,(cadr c)) (cadr c)))))))))
        (if simple body `(let ((,it ,value)) ,body))))))

(defun tel--either (forms env type)
  "Translate (or . FORMS) in ENV to a value of TYPE."
  (if (null (cdr forms)) (tel--term (car forms) env type)
    (let* ((from (tel--infer-nilable (car forms) env))
           (first (tel--term (car forms) env from))
           (absent (tel--truth first (car forms)))
           (rest (tel--with-context (tel--hyp (tel--neg absent))
                   (tel--either (cdr forms) env type))))
      (cond
       ((tel--list-type-p from)
        (tel--mk type 0 (format "if %s then %s else %s" (tel--at absent 0)
                                (tel--at first 0) (tel--at rest 0))))
       ((and (tel--option-type-p from) (equal type (nth 2 from)))
        (tel--method type first "getD" (tel--at rest 1024)))
       ((and (tel--option-type-p from) (equal type from))
        (tel--method type first "or" (tel--at rest 1024)))
       (t (tel--fail (car forms) "cannot use %s as a value here" (tel--show (car forms))))))))

(defun tel--struct-call (form env what)
  "Translate FORM, a call to a function of a structure, in ENV.
WHAT is the value of `tel--struct-function'."
  (pcase what
    (`(slot ,named ,slot)
     (tel--nargs form 1 1)
     (tel--method (nth 1 slot) (tel--term (cadr form) env (tel-named-name named))
                  (tel-lean-name (car slot))))
    (`(copy ,named) (tel--nargs form 1 1)
                    (tel--term (cadr form) env (tel-named-name named)))
    (`(make ,named)
     (let ((given (tel--options form (cdr form)
                                (mapcar (lambda (s) (intern (format ":%s" (car s))))
                                        (tel-named-slots named)))))
       (apply #'tel--app (tel-named-name named)
              (concat (tel-named-lean-name named) ".mk")
              (cl-loop for (slot type default) in (tel-named-slots named)
                       for value = (cdr (assq (intern (format ":%s" slot)) given))
                       collect (if value (tel--term (cdr value) env type)
                                 (unless (or default (not (tel--without-nil-p type)))
                                   (tel--fail form "%s needs a value for :%s"
                                              (tel--show (car form)) slot))
                                 (tel--term default nil type))))))))

(defun tel--options (form rest allowed &optional multi)
  "Return REST of FORM as an alist, checking its keys against ALLOWED.
Keys in the list MULTI may take several consecutive forms as their value;
they are collected into one list, or one form when only one is present."
  (let (out)
    (while rest
      (let ((key (and (symbolp (car rest)) (bare-symbol (car rest)))))
        (unless (memq key allowed)
          (tel--fail form "unexpected %s" (tel--show (car rest))))
        (when (assq key out)
          (tel--fail (car rest) "%s needs exactly one value" key))
        (if (memq key multi)
            (let ((values nil))
              (setq rest (cdr rest))
              (while (and rest
                          (not (let ((next (and (symbolp (car rest))
                                                (bare-symbol (car rest)))))
                                 (memq next allowed))))
                (push (pop rest) values))
              (setq values (nreverse values))
              (unless values
                (tel--fail (if rest (car rest) form) "%s needs a value" key))
              (push (cons key (cons key (if (= (length values) 1)
                                             (car values)
                                           values)))
                    out))
          (when (or (null (cdr rest)) )
            (tel--fail (car rest) "%s needs exactly one value" key))
          (push (cons key (cons (car rest) (cadr rest))) out)
          (setq rest (cddr rest)))))
    out))

(defun tel--compound (form env type)
  "Translate the operator application FORM in ENV, guided by TYPE."
  (pcase (car form)
    ((guard (tel--cxr form)) (tel--term (tel--cxr form) env type))
    ((and 'pcase (guard (tel--matched-type-p (tel--infer (cadr form) env))))
     (tel--match form env type))
    ('pcase (tel--term (tel--expand-pcase form) env type))
    ('\` (tel--term (tel--expand-backquote (cadr form)) env type))
    ((and 'list
          (let (and variant (pred tel--variant-p))
            (let ((guide (tel--strip type)))
              (if (tel--variant-p guide) guide (tel--infer form env)))))
     (let* ((tag (pcase (cadr form) (`(quote ,(and s (pred symbolp) (pred identity)
                                                  (guard (not (keywordp (bare-symbol s))))))
                                     (bare-symbol s))))
            (c (assq tag (tel-named-constructors (tel--named variant)))))
       (unless (and c (cddr c) (= (length (cddr form)) (length (cddr c))))
         (tel--fail form "%s is not a value of type %s" (tel--show form) variant))
       (apply #'tel--app variant (format "%s.%s" (tel--lean-type variant) (cadr c))
              (cl-loop for a in (cddr form) for ty in (cddr c)
                       collect (tel--ascribe (tel--term a env ty))))))
    ((and (or 'and 'or) (guard (cdr form))
          (guard (not (eq (tel--infer form env) 'bool))))
     (unless (tel--known-type type)
       (tel--fail form "cannot tell the type of %s" (tel--show form)))
     (if (eq (car form) 'or) (tel--either (cdr form) env type)
       (let ((value (car (last form))) (test (cons 'and (butlast (cdr form)))))
         (tel--if test (lambda () (tel--term value env type))
                  (lambda () (tel--term nil env type))
                  env type form))))
    ('quote (let ((x (tel--bare (cadr form))))
              (unless (tel--known-type type)
                (tel--fail form "cannot tell the type of %s" (tel--show form)))
              (tel--data x type form)))
    ((and 'max (let (and parts (pred identity)) (tel--clipped-difference form env)))
     (cl-reduce (lambda (a b) (tel--binary "-" 65 'nat a b))
                (mapcar (lambda (a) (tel--term a env 'nat)) parts)))
    ((or '+ '- '* '/ '% 'mod 'max 'min '1+ '1-) (tel--arith form env (tel--strip type)))
    ('abs (tel--nargs form 1 1)
          (if (eq (tel--strip (tel--infer (cadr form) env)) 'float)
              (tel--app 'float "Float.abs" (tel--float-arg (cadr form) env))
            (let ((x (tel--term (cadr form) env (tel--numeric (cadr form) env nil))))
              (if (eq (tel-term-type x) 'nat) x
                (tel--app 'nat "Int.natAbs" x)))))
    ((and 'length (guard (stringp (tel--bare (cadr form)))))
     ;; Lean's automation does not count a literal.
     (tel--nargs form 1 1)
     (tel--mk 'nat 1024 (format "%d" (length (tel--bare (cadr form)))) t))
    ((and 'length (guard (eq (tel--strip (tel--infer (cadr form) env)) 'string)))
     (tel--nargs form 1 1)
     (tel--method 'nat (tel--term (cadr form) env 'string) "length"))
    ('length (tel--nargs form 1 1)
             (tel--method 'nat (tel--list-arg (cadr form) env) "length"))
    ('if (tel--nargs form 2 3)
         (tel--if (nth 1 form)
                  (lambda () (tel--term (nth 2 form) env type))
                  (lambda () (tel--term (nth 3 form) env type))
                  env type form))
    ((and op (or 'when 'unless))
     (tel--nargs form 2 2)
     (let ((body (lambda () (tel--term (nth 2 form) env type)))
           (none (lambda () (tel--term nil env type))))
       (tel--if (nth 1 form) (if (eq op 'when) body none)
                (if (eq op 'when) none body) env type form)))
    ('cond (tel--cond (cdr form) env type form))
    ('progn (tel--nargs form 1 1) (tel--term (cadr form) env type))
    ((or 'let 'let*) (tel--nargs form 2 2) (tel--let form env type))
    ((and 'cons (guard (eq (car-safe (tel--strip type)) 'cons)))
     (tel--nargs form 2 2)
     (pcase-let ((`(,_ ,a ,b) (tel--strip type)))
       (unless (tel--known-type type)
         (tel--fail form "cannot tell the type of %s" (tel--show form)))
       (tel--pair (tel--strip type) (tel--term (nth 1 form) env a)
                  (tel--term (nth 2 form) env b))))
    ('cons (tel--nargs form 2 2)
           (unless (and (tel--list-type-p type) (tel--known-type type))
             (tel--fail form "not a list of known type: %s" (tel--show form)))
           (let ((a (tel--term (nth 1 form) env (cadr type)))
                 (l (tel--term (nth 2 form) env type)))
             (tel--mk type 67 (format "%s :: %s" (tel--at a 68) (tel--at l 67))
                      (and (tel-term-open a) (tel-term-open l)))))
    ('list (unless (and (tel--list-type-p type) (tel--known-type type))
             (tel--fail form "not a list of known type: %s" (tel--show form)))
           (let ((items (mapcar (lambda (a) (tel--term a env (cadr type)))
                                (cdr form))))
             (tel--mk type 1024
                      (format "[%s]" (mapconcat (lambda (i) (tel--at i 0))
                                                items ", "))
                      (cl-every #'tel-term-open items))))
    ((and (or 'car 'cdr)
          (guard (eql (length form) 2))
          (let (and pair `(cons ,a ,b)) (tel--strip (tel--infer (cadr form) env))))
     (let ((p (tel--term (cadr form) env pair)))
       (if (eq (car form) 'car) (tel--method a p "1") (tel--method b p "2"))))
    ;; Where nil is welcome, a missing element is not a problem.
    ((and 'car (guard (eql (length form) 2))
          (guard (tel--option-type-p type))
          (let `(list ,elem) (tel--infer (cadr form) env))
          (guard (tel--without-nil-p elem)))
     (pcase (cadr form)
       (`(last ,l) (tel--method (list 'or 'null elem) (tel--list-arg l env) "getLast?"))
       (l (tel--method (list 'or 'null elem) (tel--list-arg l env) "head?"))))
    ((and 'nth (guard (eql (length form) 3))
          (guard (tel--option-type-p type))
          (let `(list ,elem) (tel--infer (nth 2 form) env))
          (guard (tel--without-nil-p elem)))
     (let ((i (tel--term (nth 1 form) env 'nat)) (l (tel--list-arg (nth 2 form) env)))
       (tel--mk (list 'or 'null elem) 1024
                (format "%s[%s]?" (tel--at (tel--ascribe l) 1024) (tel--at i 0)))))
    ;; (car (last L)), where Lean has a function of its own.
    ((and 'car (guard (eql (length form) 2)) (let `(last ,l) (cadr form)))
     (let ((l (tel--list-arg l env)))
       (tel--oblige form (format "%s ≠ []" (tel--at (tel--ascribe l) 51))
                    "cannot show that the list in %s is not empty" (tel--show form))
       (tel--method (tel--elem (tel-term-type l)) l "getLastD"
                    (tel--default (tel--elem (tel-term-type l))))))
    ('car (tel--nargs form 1 1)
          (let* ((l (tel--list-arg (cadr form) env))
                 (elem (cadr (tel-term-type l))))
            (tel--oblige form (format "%s ≠ []" (tel--at (tel--ascribe l) 51))
                         "cannot show that the list in %s is not empty"
                         (tel--show form))
            (tel--method elem l "headD" (tel--default elem))))
    ('elt (tel--nargs form 2 2) (tel--term `(nth ,(nth 2 form) ,(nth 1 form)) env type))
    ('nth (tel--nargs form 2 2)
          (let* ((i (tel--term (nth 1 form) env 'nat))
                 (l (tel--list-arg (nth 2 form) env))
                 (elem (cadr (tel-term-type l))))
            (tel--oblige form
                         (format "%s < %s" (tel--at i 51)
                                 (tel--at (tel--method 'nat l "length") 51))
                         "cannot show that the index in %s is in range"
                         (tel--show form))
            (tel--method elem l "getD" (tel--at i 1024) (tel--default elem))))
    ('cdr (tel--nargs form 1 1)
          (let ((l (tel--list-arg (cadr form) env (and (tel--list-type-p type) type))))
            (tel--method (tel-term-type l) l "tail")))
    ('reverse (tel--nargs form 1 1)
              (let ((l (tel--list-arg (cadr form) env (and (tel--list-type-p type) type))))
                (tel--method (tel-term-type l) l "reverse")))
    ((and op (or 'nthcdr 'take 'seq-take 'seq-drop))
     (tel--nargs form 2 2)
     ;; seq-take and seq-drop take the list first.
     (let* ((seq (memq op '(seq-take seq-drop)))
            (n (tel--term (nth (if seq 2 1) form) env 'nat))
            (l (tel--list-arg (nth (if seq 1 2) form) env (and (tel--list-type-p type) type))))
       (tel--method (tel-term-type l) l (if (memq op '(take seq-take)) "take" "drop")
                    (tel--at n 1024))))
    ('append (let ((parts (mapcar (lambda (a) (tel--list-arg a env type))
                                  (cdr form))))
               (if parts
                   (cl-reduce (lambda (a b) (tel--binary "++" 65 type a b)) parts)
                 (tel--term nil env type))))
    ('lean (let ((text (tel--raw form env)))
                 (unless (tel--known-type type)
                   (tel--fail form "cannot tell the type of %s" (tel--show form)))
                 (tel--mk type 1024 (format "((%s) : %s)" text
                                            (tel--lean-type type)))))
    ((pred (lambda (h) (memq h tel--bool-heads)))
     (tel--check-truth-value form env)
     (tel--app 'bool "decide" (tel--prop form env)))
    ((and (pred symbolp) (app bare-symbol f)
          (let (and fn (pred identity)) (cdr (assq f tel--functions))))
     (tel--call-function fn form env))
    ((and (pred symbolp) (app bare-symbol f)
          (let (and what (pred identity)) (tel--struct-function f)))
     (tel--struct-call form env what))
    ((and (pred symbolp) (app bare-symbol f) (guard (assq f tel--relations)))
     (tel--fail form "%s is a relation; it can only be used in a statement or in :requires"
                (tel--show (car form))))
    ((pred (lambda (h) (and (memq h tel--operators)
                            (not (memq h '(implies iff forall exists divides same-eval))))))
     (tel--library form env type))
    (_ (tel--fail form
                  (cond ((or (memq (bare-symbol (car form)) tel--operators)
                             (tel--property (car form))
                             (assq (bare-symbol (car form)) tel--relations))
                         "%s can only be used in a statement, as a proposition")
                        ((memq (bare-symbol (car form)) tel--file-functions)
                         "%s needs a tel-declare before this use")
                        (t "%s is not supported"))
                  (tel--show (car form))))))

(defun tel--check-truth-value (form env)
  "Fail unless FORM evaluates to exactly t or nil in ENV.
As a condition any non-nil value will do, but not as a value."
  (pcase form
    (`(,(and op (or 'and 'or)) . ,args)
     ;; `and' can only return nil or its last value.
     (dolist (a (if (eq op 'and) (last args) args))
       (unless (or (null a) (eq (tel--infer a env) 'bool))
         (tel--fail a "%s is not a bool" (tel--show a)))
       (tel--check-truth-value a env)))
    (`(,(and op (or 'member 'memq)) . ,_)
     (tel--fail form "%s returns a list tail; use it only as a condition"
                (tel--show op)))))

;;;; Propositions

(defun tel--connect (op prec forms env assume)
  "Join the propositions FORMS in ENV with OP at PREC, to the right.
ASSUME maps a proposition to what the later ones may take for granted."
  (let ((first (tel--prop (car forms) env)))
    (if (null (cdr forms)) first
      (let ((rest (tel--with-context (tel--hyp (funcall assume first))
                    (tel--connect op prec (cdr forms) env assume))))
        (tel--mk 'prop prec (format "%s %s %s" (tel--at first (1+ prec)) op
                                    (tel--at rest prec)))))))

(defun tel--relation (lean args)
  "Return the relation LEAN between the two terms ARGS."
  (when (cl-every #'tel-term-open args)
    (setq args (cons (tel--ascribe (car args)) (cdr args))))
  (tel--mk 'prop 50 (format "%s %s %s" (tel--at (car args) 51) lean
                            (tel--at (cadr args) 51))))

(defun tel--compare (form env)
  "Translate the numeric comparison FORM in ENV."
  (let* ((op (bare-symbol (car form)))
         (lean (cdr (assq op '((= . "=") (/= . "≠") (< . "<") (<= . "≤")
                               (> . ">") (>= . "≥")))))
         (type (tel--strip (tel--infer-all (cdr form) env))))
    (if (eq op '/=) (tel--nargs form 2 2) (tel--nargs form 2))
    (unless (memq type '(nat int float))
      (tel--fail form "%s compares numbers; use equal for other values" op))
    (let* ((args (if (eq type 'float)
                     (mapcar (lambda (a) (tel--float-arg a env)) (cdr form))
                   (mapcar (lambda (a) (tel--term a env type)) (cdr form))))
           (parts (if (eq type 'float)
                      (cl-loop for (a b) on args while b
                               collect
                               (if (memq op '(= /=))
                                   (tel--mk 'prop 50
                                            (format "Float.beq %s %s = %s"
                                                    (tel--at (tel--ascribe a) 1024)
                                                    (tel--at (tel--ascribe b) 1024)
                                                    (if (eq op '=) "true" "false")))
                                 (tel--relation lean (list a b))))
                    (cl-loop for (a b) on args while b
                             collect (tel--relation lean (list a b))))))
      (cl-reduce (lambda (a b) (tel--mk 'prop 35 (format "%s ∧ %s" (tel--at a 36)
                                                         (tel--at b 35))))
                 parts :from-end t))))

(defun tel--property-prop (form env property)
  "Translate FORM in ENV, where PROPERTY is its entry in `tel--properties'."
  (unless (or tel--in-statement tel--in-requires)
    (tel--fail form "%s can only be used in a statement or in :requires"
               (tel--show (car form))))
  (tel--nargs form (nth 1 property) (nth 1 property))
  (if (eq (car property) 'tel-sorted-p)
      (let* ((l (tel--ascribe (tel--list-arg (nth 2 form) env)))
             (elem (tel--elem (tel-term-type l)))
             (relation (tel--function (nth 1 form) env (list elem elem) 'prop)))
        (tel--mk 'prop 1023 (format "%s.Pairwise %s" (tel--at l 1024) (tel--at relation 1024))))
    (let* ((type (tel--infer-all (cdr form) env))
           (args (mapcar (lambda (a) (tel--at (tel--ascribe (tel--list-arg a env type)) 1024))
                         (cdr form))))
      (tel--mk 'prop 50 (apply #'format (nth 2 property) args)))))

(defun tel--relation-prop (form env relation)
  "Translate FORM, which says that RELATION holds, in ENV."
  (unless (or tel--in-statement tel--in-requires)
    (tel--fail form "%s is a relation; it can only be used in a statement or in :requires"
               (tel--show (car form))))
  (let ((params (tel-relation-args relation)))
    (tel--nargs form (length params) (length params))
    (let* ((bindings
            (let (b)
              (cl-loop for a in (cdr form) for (_ . type) in params
                       unless (eq (car-safe type) 'function)
                       do (setq b (tel--unify type (tel--infer a env) (tel-relation-types relation) b)))
              b))
           (args (cl-loop for a in (cdr form) for (_ . type) in params
                          for ty = (tel--substitute type bindings)
                          collect (tel--at (if (eq (car-safe ty) 'function)
                                               (tel--function a env (nth 1 ty) (nth 2 ty))
                                             (tel--ascribe (tel--term a env ty)))
                                           1024))))
      (dolist (p (tel-relation-types relation))
        (unless (tel--known-type (alist-get p bindings))
          (tel--fail form "cannot tell the type %s in %s" p (tel--show form))))
      (tel--mk 'prop 1023 (string-join (cons (tel-relation-lean-name relation) args) " ")))))

(defun tel--quantifier (form env)
  "Translate a forall/∀ or exists/∃ FORM in ENV."
  (tel--nargs form 2 2)
  (pcase-let* ((`(,op ,args ,body) form)
               (`(,inner . ,binders) (tel--bind-args args env t)))
    (unless binders (tel--fail form "%s needs a variable" (tel--show op)))
    (let ((p (tel--with-context (tel--binder-context binders)
               (tel--prop body inner))))
      (tel--mk 'prop 0
               (if (memq op '(forall ∀))
                   (format "∀ %s, %s" (string-join binders " ") (tel--at p 0))
                 (concat (mapconcat (lambda (b) (format "∃ %s, " b)) binders "")
                         (tel--at p 0)))))))

(defun tel--truth (term form)
  "Return the proposition that TERM, the value of FORM, is not nil."
  (pcase (tel-term-type term)
    ('prop term)
    ('bool (tel--mk 'prop 50 (format "%s = true" (tel--at term 51))))
    (`(list ,_) (tel--mk 'prop 50 (format "%s ≠ []"
                                          (tel--at (tel--ascribe term) 51))))
    (`(or null ,_) (tel--mk 'prop 50 (format "%s ≠ none"
                                             (tel--at (tel--ascribe term) 51))))
    (_ (tel--fail form "%s is never nil, so it always counts as true"
                  (tel--show form)))))

(defun tel--eq-type-p (type)
  "Return non-nil if `eq' compares values of TYPE as `equal' does."
  (or (eq (tel--strip type) 'bool) (tel--enum-p (tel--strip type))))

(defun tel--fixnum-literal-p (form)
  "Return non-nil if `eq' and `equal' agree when one side is FORM.
That is so for symbols, and for integers that are fixnums everywhere."
  (or (and (integerp form) (< (abs form) 536870911))
      (pcase form (`(quote ,x) (and (symbolp x) x t)))))

(defun tel--prop (form env)
  "Translate FORM in ENV to a proposition."
  (pcase form
    ('t (tel--mk 'prop 1024 "True"))
    ('nil (tel--mk 'prop 1024 "False"))
    ((and `(,(pred symbolp) . ,_) (guard (proper-list-p form))
          (let (and property (pred identity)) (tel--property (car form))))
     (tel--property-prop form env property))
    ((and `(,(and (pred symbolp) head) . ,_) (guard (proper-list-p form))
          (let (and relation (pred identity)) (cdr (assq (bare-symbol head) tel--relations))))
     (tel--relation-prop form env relation))
    (`(,(pred symbolp) . ,args)
     (tel--proper-list form)
     (tel--check-builtin form)
     (when (and (memq (car form) '(implies iff forall exists ∀ ∃ divides same-eval))
                (not tel--in-statement))
       (tel--fail form "%s can only be used in a statement" (tel--show (car form))))
     (pcase (car form)
       ((or 'not 'null)
        (tel--nargs form 1 1)
        (let ((type (tel--infer-nilable (car args) env)))
          (if (or (tel--list-type-p type) (tel--option-type-p type))
              (let ((term (tel--term (car args) env type)))
                (unless (tel--known-type type)
                  (tel--fail form "cannot tell the type of %s" (tel--show (car args))))
                (tel--mk 'prop 50 (format "%s = %s" (tel--at (tel--ascribe term) 51)
                                          (if (tel--list-type-p type) "[]" "none"))))
            (tel--neg (tel--prop (car args) env)))))
       ((and op (guard (memq op '(rat-lt rat-le rat-gt rat-ge rat-eq rat-ne))))
        (tel--rat-compare form env))
       ('and (if args (tel--connect "∧" 35 args env #'identity)
               (tel--prop t env)))
       ('or (if args (tel--connect "∨" 30 args env #'tel--neg)
              (tel--prop nil env)))
       ('implies (unless (memq :then (mapcar #'tel--bare args))
                   (tel--nargs form 2))
                 (tel--connect "→" 25 (tel--then-parts args form "implies") env #'identity))
       ('iff (tel--nargs form 2 2)
             (tel--mk 'prop 20 (format "%s ↔ %s"
                                       (tel--at (tel--prop (car args) env) 21)
                                       (tel--at (tel--prop (cadr args) env) 21))))
       ((or 'forall 'exists '∀ '∃) (tel--quantifier form env))
       ('divides
        (tel--nargs form 2 2)
        (let ((type (tel--strip (tel--infer-all args env))))
          (unless (memq type '(nat int)) (tel--fail form "divides is about numbers"))
          (tel--relation "∣" (mapcar (lambda (a) (tel--term a env type)) args))))
       ((or '= '/= '< '<= '> '>=) (tel--compare form env))
       ((and op (or 'equal 'eql 'eq))
        (tel--nargs form 2 2)
        (let ((type (tel--infer-all args env)))
          (unless (tel--known-type type)
            (tel--fail form "cannot tell the type of %s" (tel--show form)))
          (when (and (not tel--in-statement) (tel--opaque-type-p type)
                     (not (memq nil args)))
            (tel--fail form "%s cannot be decided for the type %s, which contains lists of itself"
                       (tel--show op) (tel--type-name type)))
          (when (and (not (eq op 'equal)) (not (tel--eq-type-p type))
                     (not (cl-some #'tel--fixnum-literal-p args))
                     (not (and (eq op 'eql) (memq (tel--strip type) '(nat int)))))
            (tel--fail form "%s compares identity; use equal" (tel--show op)))
          (tel--relation "=" (mapcar (lambda (a) (tel--term a env type)) args))))
       ('consp (tel--nargs form 1 1)
               (pcase (tel--infer (car args) env)
                 (`(cons . ,_) (tel--prop t env))
                 ((and type `(or null (cons . ,_)))
                  (tel--truth (tel--term (car args) env type) (car args)))
                 (_ (tel--truth (tel--list-arg (car args) env) (car args)))))
       ('zerop (tel--nargs form 1 1) (tel--compare `(= ,(car args) 0) env))
       ('natnump (tel--nargs form 1 1) (tel--compare `(>= ,(car args) 0) env))
       ((and op (or 'member 'memq))
        (tel--nargs form 2 2)
        (let* ((type (tel--join (list 'list (tel--infer (car args) env))
                                (tel--infer (cadr args) env)))
               (l (tel--list-arg (cadr args) env type)))
          (unless (or (eq op 'member) (tel--eq-type-p (cadr type)))
            (tel--fail form "memq compares identity; use member"))
          (tel--mk 'prop 50 (format "%s ∈ %s"
                                    (tel--at (tel--term (car args) env (cadr type)) 51)
                                    (tel--at (tel--ascribe l) 51)))))
       ('same-eval
        (tel--nargs form 2 2)
        (tel--mk 'prop 1023 (mapconcat #'identity
                                       (cons "Tel.Lisp.SameEval"
                                             (mapcar (lambda (a) (tel--at (tel--program-arg a env)
                                                                          1024))
                                                     args))
                                       " ")))
       ('lean (tel--mk 'prop 1024 (format "(%s)" (tel--raw form env))))
       ((or 'seq-some 'cl-some) (tel--truth (tel--library form env 'truth) form))
       (_ (tel--truth (tel--term form env (let ((type (tel--infer-nilable form env)))
                                            (and (tel--option-type-p type) type)))
                      form))))
    (_ (tel--truth (tel--term form env nil) form))))

;;;; Level 2: programs as data

;; A backquoted form stands for a `Tel.Lisp.Expr'; a comma inserts a
;; variable of type expr.  lean/Tel/Lisp.lean defines what it means.

(defun tel--lisp-value (x form)
  "Return the Lean text of the datum X as a `Tel.Lisp.Value'; blame FORM."
  (cond ((null x) ".nil")
        ((integerp x) (format "(.int %s)" (if (< x 0) (format "(%d)" x) x)))
        ((symbolp x) (format "(.sym %s)" (tel--lean-string (symbol-name x))))
        ((stringp x) (format "(.str %s)" (tel--lean-string x)))
        ((consp x) (format "(.cons %s %s)" (tel--lisp-value (car x) form)
                           (tel--lisp-value (cdr x) form)))
        (t (tel--fail form "%s is not in the Lisp model" (tel--show x)))))

(defun tel--lean-string (string &optional form)
  "Return STRING as a Lean string literal; blame FORM if there is none."
  (when (cl-some (lambda (c) (or (> c #x10ffff) (<= #xd800 c #xdfff))) string)
    (tel--fail form "a string with raw bytes or surrogates has no Lean counterpart"))
  (concat "\"" (replace-regexp-in-string
                "[\"\\\n]" (lambda (m) (if (equal m "\n") "\\n" (concat "\\" m)))
                string t t)
          "\""))

(defun tel--lean-chars (string &optional form)
  "Return STRING as a Lean list of characters; blame FORM if there is none."
  (format "[%s]"
          (mapconcat (lambda (c)
                       (let ((lit (tel--lean-string (string c) form)))
                         (format "'%s'" (pcase c
                                          (?' "\\'")
                                          (?\" "\"")
                                          (_ (substring lit 1 -1))))))
                     string ", ")))

(defun tel--program-arg (form env)
  "Translate FORM, a backquoted program or a variable of type expr, in ENV."
  (pcase form
    (`(,(or '\` 'quote) ,program)
     (tel--mk 'expr 1024 (tel--program-text program env)))
    (_ (tel--term form env 'expr))))

(defun tel--program-text (form env)
  "Return Lean text for the program FORM; its commas are looked up in ENV."
  (cl-labels
      ((node (constructor &rest args)
         (format "(.%s %s)" constructor (string-join args " ")))
       (sub (f) (tel--program-text f env))
       (name (s) (tel--lean-string (symbol-name (tel--check-local s))))
       (body (forms)
         (cond ((null forms) "(.const .nil)")
               ((cdr forms) (node "progn" (sub (car forms)) (body (cdr forms))))
               (t (sub (car forms))))))
    (pcase form
      ((or 'nil 't (pred integerp) (pred stringp) (pred keywordp))
       (node "const" (tel--lisp-value (tel--bare form) form)))
      ((pred symbolp) (node "var" (name form)))
      ((pred (not proper-list-p))
       (tel--fail form "%s is not in the Lisp model" (tel--show form)))
      (`(,'\, ,inner) (tel--at (tel--term inner env 'expr) 1024))
      (`(quote ,x) (node "const" (tel--lisp-value (tel--bare x) form)))
      (`(if ,c ,a . ,b) (node "cond" (sub c) (sub a) (body b)))
      (`(progn . ,forms) (body forms))
      (`(setq ,x ,e) (node "setq" (name x) (sub e)))
      (`(while ,c . ,forms) (node "while" (sub c) (body forms)))
      (`(let ((,x ,e)) . ,forms) (node "let" (name x) (sub e) (body forms)))
      (`(condition-case nil ,e (error . ,handler))
       (node "protect" (sub e) (body handler)))
      (`(,(and (pred symbolp) f) . ,args)
       (let ((f (bare-symbol f)))
         (when (or (special-form-p f) (macrop f) (memq f '(catch throw)))
           (tel--fail form "%s is not in the Lisp model, at least in this shape" f))
         (node "call" (tel--lean-string (symbol-name f))
               (format "[%s]" (mapconcat #'sub args ", ")))))
      (_ (tel--fail form "%s is not in the Lisp model" (tel--show form))))))

(provide 'tel-translate)
;;; tel-translate.el ends here
