;;; tel-type.el --- Names, positions and types -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; What the rest of the translator is built on.  A type is written as in
;; `cl-typep' wherever that has a notation:
;;
;;   nat int bool string float rat basic values
;;   (list T)                 proper lists; nil is the empty list
;;   (cons A B)               a pair
;;   (or null T)              T or nil; T itself must not contain nil
;;   (function (A...) R)      a function
;;   NAME                     a symbol set, a structure or a variant, from
;;                            tel-type,
;;                            or a type parameter, from :types
;;   prop expr                in statements only

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'tel)

(define-error 'tel-untranslatable "Cannot translate")

;;;; Positions and errors

(defvar tel--form-pos nil "Position of the top-level form being translated.")

(defun tel--find-pos (form)
  "Return the source position of FORM, or nil if it carries none."
  (cond ((symbol-with-pos-p form) (symbol-with-pos-pos form))
        ((consp form)
         (if (symbol-with-pos-p (car form))
             (max 1 (1- (symbol-with-pos-pos (car form))))
           (or (tel--find-pos (car form)) (tel--find-pos (cdr form)))))
        ((vectorp form) (cl-some #'tel--find-pos form))))

(defun tel--fail (where fmt &rest args)
  "Signal that the form WHERE has no translation, explained by FMT and ARGS."
  (signal 'tel-untranslatable
          (list (apply #'format fmt args)
                (or (tel--find-pos where) tel--form-pos))))

(defun tel--show (form)
  "Print FORM without source positions."
  (let ((print-symbols-bare t)) (prin1-to-string form)))

(defun tel--bare (form)
  "Return a copy of FORM without source positions."
  (cond ((symbol-with-pos-p form) (bare-symbol form))
        ((consp form)
         (let (out)
           (while (consp form) (push (tel--bare (pop form)) out))
           (nconc (nreverse out) (tel--bare form))))
        ((vectorp form) (vconcat (mapcar #'tel--bare form)))
        (t form)))

(defun tel--proper-list (form)
  "Fail unless FORM is a proper list."
  (unless (proper-list-p form)
    (tel--fail form "malformed form: %s" (tel--show form)))
  form)

;;;; Lean names

(defconst tel--lean-reserved
  (let ((table (make-hash-table :test #'equal)))
    (dolist (w '("abbrev" "at" "attribute" "axiom" "begin" "by" "calc" "class"
                 "coinductive" "decreasing_by" "def" "deriving" "do" "else" "end"
                 "example" "exists" "export" "extends" "for" "from" "fun" "have"
                 "hiding" "if" "import" "in" "include" "inductive" "infix"
                 "infixl" "infixr" "initialize" "instance" "lemma" "let" "local"
                 "macro" "macro_rules" "match" "meta" "module" "mut" "mutual"
                 "namespace" "noncomputable" "nomatch" "notation" "omit" "opaque"
                 "open" "partial" "postfix" "prefix" "private" "protected"
                 "public" "rec" "renaming" "return" "scoped" "section" "set_option"
                 "show" "structure" "suffices" "syntax" "termination_by" "then"
                 "theorem" "try" "universe" "unless" "unsafe" "using" "variable"
                 "where" "while" "with" "true" "false" "finally" "catch" "forall"
                 "elab" "elab_rules" "builtin_initialize" "Prop" "Type" "Sort"))
      (puthash w t table))
    table)
  "Words Lean does not accept as plain identifiers.")

(defconst tel--lean-builtins
  '("Nat" "Int" "Bool" "List" "Tel" "max" "min" "decide")
  "Lean names that generated terms use and locals must not shadow.")

(defun tel-lean-name (symbol)
  "Return the Lean name of the Elisp SYMBOL.
Common names map to readable identifiers (a-b becomes a_b); any other
name is kept as it is between French quotes."
  (let ((name (symbol-name symbol)))
    (cond
     ((string-match-p "[«»\n\r\t\0]\\|\\`\\'" name)
      (tel--fail symbol "name cannot be used in Lean: %S" name))
     ((and (let ((case-fold-search nil))
             (string-match-p "\\`[a-zA-Z][a-zA-Z0-9_-]*\\'" name))
           (not (gethash (subst-char-in-string ?- ?_ name) tel--lean-reserved)))
      (subst-char-in-string ?- ?_ name))
     (t (format "«%s»" name)))))

;;;; Named types

(cl-defstruct tel-named
  name lean-name
  kind                                  ; enum, struct, variant or param
  constructors                          ; enum: alist of (SYMBOL . LEAN-NAME)
                                        ; variant: (SYMBOL LEAN-NAME . TYPES)
  slots                                 ; struct: list of (SYMBOL TYPE DEFAULT)
  opaque)                               ; non-nil if Lean cannot decide `equal'

(defvar tel--named-types nil "Alist of (SYMBOL . STRUCT) for the types of the file.")

(defun tel--named (type)
  "Return the `tel-named' for TYPE, or nil if it is not a named type."
  (and type (symbolp type) (cdr (assq type tel--named-types))))

(defun tel--enum-p (type)
  "Return non-nil if TYPE is a set of symbols."
  (when-let* ((n (tel--named type))) (eq (tel-named-kind n) 'enum)))

(defun tel--struct-p (type)
  "Return non-nil if TYPE is a structure."
  (when-let* ((n (tel--named type))) (eq (tel-named-kind n) 'struct)))

(defun tel--variant-p (type)
  "Return non-nil if TYPE is a variant."
  (when-let* ((n (tel--named type))) (eq (tel-named-kind n) 'variant)))

(defun tel--enum-of (symbol &optional tagged)
  "Return the only type of which the constant SYMBOL is a value, or nil.
With TAGGED, SYMBOL is the first element of a list instead."
  (let ((found (cl-loop for (name . n) in tel--named-types
                        for c = (and (not (eq symbol :other))
                                     (assq symbol (tel-named-constructors n)))
                        when (and c (eq (not tagged)
                                        (or (eq (tel-named-kind n) 'enum) (null (cddr c)))))
                        collect name)))
    (and (null (cdr found)) (car found))))

(defun tel--struct-function (symbol)
  "Return what the function SYMBOL does for a structure of the file, or nil.
The value is (make NAMED), (copy NAMED) or (slot NAMED SLOT)."
  (cl-loop for (name . n) in tel--named-types
           when (eq (tel-named-kind n) 'struct)
           thereis
           (cond ((eq symbol (intern (format "make-%s" name))) (list 'make n))
                 ((eq symbol (intern (format "copy-%s" name))) (list 'copy n))
                 (t (cl-loop for slot in (tel-named-slots n)
                             when (eq symbol (intern (format "%s-%s" name (car slot))))
                             return (list 'slot n slot))))))

;;;; Types

(defun tel--mentions-type-p (type named)
  "Return non-nil if TYPE has the type NAMED in it."
  (if (consp type) (cl-some (lambda (ty) (tel--mentions-type-p ty named)) type)
    (and type (eq type (tel-named-name named)))))

(defun tel--opaque-type-p (type)
  "Return non-nil if Lean cannot decide whether values of TYPE are equal.
That is so for a type with lists of itself, and for functions."
  (cond ((eq (car-safe type) 'function) t)
        ((consp type) (cl-some #'tel--opaque-type-p type))
        ((tel--named type) (tel-named-opaque (tel--named type)))))

(defun tel--lean-only-type-p (type)
  "Return non-nil if TYPE mentions a type imported from Lean."
  (cond
   ((eq (car-safe type) 'lean) t)
   ((and type (symbolp type) (tel--named type))
    (eq (tel-named-kind (tel--named type)) 'lean))
   ((consp type) (cl-some #'tel--lean-only-type-p type))
   (t nil)))

;; The types above are themselves values, so tel can prove things about
;; the functions below.  nil stands for a type that is not known, also
;; inside another type, such as the elements of (list nil).  Any other
;; symbol is the name of a type, which nil is not a value of.
(tel-type tel-ty
  (or nat int bool string float rat prop expr null
      (list (or null tel-ty))
      (cons (or null tel-ty) (or null tel-ty))
      (or (or null tel-ty) (or null tel-ty))
      (function (list (or null tel-ty)) (or null tel-ty))
      (lean string)
      :other))

(defun tel--list-type-p (type)
  "Return non-nil if TYPE is a list type."
  (pcase type (`(list ,_) t) (_ nil)))
(tel-declare tel--list-type-p ((type (or null tel-ty))) :returns bool)

(defun tel--option-type-p (type)
  "Return non-nil if TYPE is (or null T)."
  (pcase type (`(or null ,_) t) (_ nil)))
(tel-declare tel--option-type-p ((type (or null tel-ty))) :returns bool)

(defun tel--strip (type)
  "Return T if TYPE is (or null T), and otherwise TYPE."
  (pcase type (`(or null ,inner) inner) (_ type)))
(tel-declare tel--strip ((type (or null tel-ty))) :returns (or null tel-ty))

(defun tel--without-nil-p (type)
  "Return non-nil if nil is not a value of TYPE."
  (pcase type
    ((or 'nil 'bool 'prop 'expr 'null) nil)
    ((or `(list ,_) `(or ,_ ,_) `(function ,_ ,_) `(lean ,_)) nil)
    ;; Numbers, strings, pairs, and the types of the file.
    (_ t)))
(tel-declare tel--without-nil-p ((type (or null tel-ty))) :returns bool)

(tel-theorem list-type ((type (or null tel-ty)))
  :prop (iff (tel--list-type-p type)
             (∃ ((e (or null tel-ty))) (equal type (list 'list e))))
  :by ((unfold tel--list-type-p) (split) (all-goals (simp-all))))

(tel-theorem option-type ((type (or null tel-ty)))
  :prop (iff (tel--option-type-p type)
             (∃ ((e (or null tel-ty))) (equal type (list 'or 'null e))))
  :by ((unfold tel--option-type-p) (split) (all-goals (simp-all))))

(tel-theorem strip-option ((type (or null tel-ty)) (e (or null tel-ty)))
  :prop (and (equal (tel--strip (list 'or 'null e)) e)
             (implies (not (tel--option-type-p type)) :then (equal (tel--strip type) type)))
  :by ((constructor) (simp tel--strip) (intro h) (unfold tel--strip) (split) (all-goals (simp-all tel--option-type-p))))

(tel-theorem nil-in-types ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (and (tel--without-nil-p 'nat) (tel--without-nil-p 'string)
             (tel--without-nil-p 'some-name) (tel--without-nil-p (list 'cons a b))
             (not (tel--without-nil-p 'bool)) (not (tel--without-nil-p (list 'list a)))
             (not (tel--without-nil-p nil)))
  :by ((simp tel--without-nil-p)))

(defun tel--parse-type (form &optional in-statement)
  "Check the type FORM and return it without positions.
IN-STATEMENT permits prop, expr and (lean TEXT), which no Elisp value has."
  (cl-labels
      ((parse (ty)
         (pcase ty
           ((or 'nat 'int 'bool 'string 'float 'rat) ty)
           ((pred tel--named) ty)
           (`(list ,e) (list 'list (parse e)))
           (`(cons ,a ,b) (list 'cons (parse a) (parse b)))
           (`(function ,(and args (pred proper-list-p) (pred identity)) ,result)
            (list 'function (mapcar #'parse args)
                  ;; A relation, which only a theorem can be about.
                  (if (and in-statement (eq result 'prop)) 'prop (parse result))))
           ((or `(or null ,e) `(or ,e null))
            (let ((inner (parse e)))
              (unless (tel--without-nil-p inner)
                (tel--fail form "nil is already a value of %s" (tel--type-name inner)))
              (list 'or 'null inner)))
           (_ (tel--fail form "unknown type: %s" (tel--show ty))))))
    (let ((type (tel--bare form)))
      (if (and in-statement (or (memq type '(prop expr))
                                (and (eq (car-safe type) 'lean) (stringp (cadr type)))))
          type
        (parse type)))))

(defun tel--lean-type (type)
  "Return the Lean spelling of TYPE."
  (cl-flet ((atom (ty) (let ((text (tel--lean-type ty)))
                         (if (consp ty) (format "(%s)" text) text))))
    (pcase type
      ('nat "Nat") ('int "Int") ('bool "Bool") ('string "String") ('float "Float") ('rat "Rat") ('prop "Prop")
      ('expr "Tel.Lisp.Expr")
      ((pred tel--named) (tel-named-lean-name (tel--named type)))
      (`(list ,e) (concat "List " (atom e)))
      (`(cons ,a ,b) (format "%s × %s" (atom a) (atom b)))
      (`(or null ,e) (concat "Option " (atom e)))
      (`(function ,args ,result)
       (string-join (mapcar #'atom (append args (list result))) " → "))
      (`(lean ,text) (format "(%s)" text)))))

(defun tel--default (type)
  "Return an arbitrary Lean value of TYPE, for unreachable cases."
  (pcase type
    ((or 'nat 'int) "0") ('float "0.0") ('rat "0") ('bool "false") ('string "\"\"")
    (`(list ,_) "[]") (`(or ,_ ,_) "none") (_ "default")))
(tel-declare tel--default ((type (or null tel-ty))) :returns string)

(tel-theorem default-examples ()
  :prop (and (equal (tel--default 'nat) "0")
             (equal (tel--default 'int) "0")
             (equal (tel--default 'bool) "false")
             (equal (tel--default 'string) "\"\"")
             (equal (tel--default '(list nat)) "[]")
             (equal (tel--default '(or null nat)) "none")
             (equal (tel--default 'some-name) "default"))
  :by (simp tel--default))

(defun tel--constructors (type)
  "Return the constructors of TYPE as an alist of (SYMBOL LEAN-NAME . FIELDS)."
  (pcase type
    ('nat '((zero "zero") (succ "succ" nat)))
    ('bool '((nil "false") (t "true")))
    (`(list ,elem) `((nil "nil") (cons "cons" ,elem ,type)))
    (`(cons ,a ,b) `((cons "mk" ,a ,b)))
    (`(or null ,elem) `((nil "none") (some "some" ,elem)))
    ((pred tel--enum-p)
     (mapcar (lambda (c) (list (car c) (cdr c)))
             (tel-named-constructors (tel--named type))))
    ((pred tel--variant-p) (tel-named-constructors (tel--named type)))
    ((pred tel--struct-p)
     (list (append (list (intern (format "make-%s" type)) "mk")
                   (mapcar #'cadr (tel-named-slots (tel--named type))))))))

(defun tel--join-null (type)
  "Return the type of a value that is nil or of TYPE."
  (if (tel--without-nil-p type) (list 'or 'null type) type))
(tel-declare tel--join-null ((type tel-ty)) :returns tel-ty)

(defun tel--join (a b)
  "Return the smallest type that covers A and B; nil means unknown.
The type `null' is that of nil itself, which fits several types."
  (pcase a
    ('nil b)
    ('null (pcase b ('nil a) (y (tel--join-null y))))
    (`(or null ,x)
     (pcase b
       ((or 'nil 'null) a)
       (`(or null ,y) (list 'or 'null (tel--join x y)))
       (_ (list 'or 'null (tel--join x b)))))
    (x
     (pcase b
       ('nil a)
       ('null (tel--join-null x))
       (`(or null ,y) (list 'or 'null (tel--join x y)))
       (y
        (pcase x
          ('nat (pcase y ('int 'int) ('float 'float) (_ a)))
          ('int (pcase y ('nat 'int) ('float 'float) (_ a)))
          ('float (pcase y ((or 'nat 'int 'float) 'float) (_ a)))
          (`(list ,e) (pcase y (`(list ,f) (list 'list (tel--join e f))) (_ a)))
          (`(cons ,e ,f)
           (pcase y
             (`(cons ,g ,h) (list 'cons (tel--join e g) (tel--join f h)))
             (_ a)))
          (_ a)))))))
(tel-declare tel--join ((a (or null tel-ty)) (b (or null tel-ty))) :returns (or null tel-ty))

(tel-theorem join-examples ()
  :prop (and (equal (tel--join 'nat 'int) 'int) (equal (tel--join 'int 'nat) 'int)
             (equal (tel--join 'nat 'string) 'nat)
             (equal (tel--join 'null 'nat) '(or null nat))
             (equal (tel--join '(list nat) 'nat) '(list nat))
             (equal (tel--join '(list nat) '(list int)) '(list int))
             (equal (tel--join '(cons nat int) '(cons int nat)) '(cons int int))
             (equal (tel--join '(cons nat int) 'nat) '(cons nat int)))
  :by ((simp tel--join tel--join-null tel--without-nil-p)))

(tel-theorem join-null-either-side ((a (or null tel-ty)))
  :prop (implies a :then (equal (tel--join a 'null) (tel--join 'null a)))
  :by ((cases a (nil (simp)) ((some type) (unfold tel--join) (split) (all-goals (grind tel--join-null tel--without-nil-p))))))

(tel-theorem join-option ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (implies (or (tel--option-type-p a) (tel--option-type-p b))
                 :then (tel--option-type-p (tel--join a b)))
  :by ((fun-induction (tel--join a b)) (all-goals (grind option-type tel--option-type-p tel--join-null tel--without-nil-p))))

(tel-theorem join-null-has-nil ((type tel-ty))
  :prop (not (tel--without-nil-p (tel--join-null type)))
  :by ((unfold tel--join-null) (split) (all-goals (simp-all tel--without-nil-p))))

(tel-theorem join-null-idempotent ((type tel-ty))
  :prop (equal (tel--join-null (tel--join-null type)) (tel--join-null type))
  :by ((unfold tel--join-null) (split) (all-goals (simp-all tel--without-nil-p))))

(tel-theorem join-null-keeps ((type tel-ty))
  :prop (implies (not (tel--without-nil-p type)) :then (equal (tel--join-null type) type))
  :by ((grind tel--join-null)))

(tel-theorem strip-join-null ((type tel-ty))
  :prop (implies (tel--without-nil-p type) :then (equal (tel--strip (tel--join-null type)) type))
  :by ((grind tel--join-null tel--strip)))

(tel-theorem join-null-type ((b (or null tel-ty)))
  :prop (implies b :then (not (tel--without-nil-p (tel--join 'null b))))
  :by ((cases b (nil (simp)) ((some type) (simp tel--join join-null-has-nil)))))

(tel-theorem join-unknown ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (and (equal (tel--join nil b) b) (equal (tel--join a nil) a))
  :by ((constructor) (simp tel--join) (unfold tel--join) (split) (all-goals (simp))))

(tel-theorem join-itself ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (implies (equal a b) :then (equal (tel--join a b) a))
  :by ((fun-induction (tel--join a b)) (all-goals (grind tel--join-null tel--without-nil-p))))

(defun tel--data-type (x)
  "Return the type of the quoted datum X, or nil if unknown."
  (cond ((integerp x) (if (< x 0) 'int 'nat))
        ((floatp x) 'float)
        ((stringp x) 'string)
        ((eq x t) (or (tel--enum-of x) 'bool))
        ((null x) 'null)
        ((symbolp x) (tel--enum-of x))
        ((and (proper-list-p x) (symbolp (car x)) (tel--enum-of (car x) t)))
        ((proper-list-p x)
         (let (type)
           (dolist (e x) (setq type (tel--join type (tel--data-type e))))
           (list 'list type)))
        ((consp x) (list 'cons (tel--data-type (car x)) (tel--data-type (cdr x))))))

(defun tel--elem (type)
  "Return the element type of the list TYPE, or nil."
  (pcase type (`(list ,e) e) (_ nil)))
(tel-declare tel--elem ((type (or null tel-ty))) :returns (or null tel-ty))

(defun tel--known-type (type)
  "Return non-nil if TYPE has no unknown part."
  (pcase type
    ((or 'nil 'null) nil)
    (`(list ,e) (tel--known-type e))
    (`(cons ,a ,b) (and (tel--known-type a) (tel--known-type b)))
    (`(or null ,e) (tel--known-type e))
    (`(function ,args ,result) (and (tel--known-types args) (tel--known-type result)))
    (_ t)))
(tel-declare tel--known-type ((type (or null tel-ty))) :returns bool)

(defun tel--known-types (types)
  "Return non-nil if no type in TYPES has an unknown part."
  (pcase types
    ('nil t)
    (`(,type . ,rest) (and (tel--known-type type) (tel--known-types rest)))))
(tel-declare tel--known-types ((types (list (or null tel-ty)))) :returns bool)

(tel-theorem known-types-every ((types (list (or null tel-ty))))
  :prop (equal (tel--known-types types) (cl-every #'tel--known-type types))
  :by ((induction types (nil (simp tel--known-types)) ((cons x rest ih) (simp-only tel--known-types ih) (rfl)))))

(tel-theorem known-type-examples ((e (or null tel-ty)))
  :prop (and (not (tel--known-type nil)) (not (tel--known-type 'null))
             (tel--known-type 'nat) (tel--known-type '(function () nat))
             (iff (tel--known-type (list 'or 'null e)) (tel--known-type e))
             (not (tel--known-type '(function (nil) nat)))
             (not (tel--known-type '(function (nat nil) nat))))
  :by ((simp tel--known-type tel--known-types)))

(tel-theorem join-known ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (implies (and (tel--known-type a) (tel--known-type b))
                 :then (tel--known-type (tel--join a b)))
  :by ((fun-induction (tel--join a b))
       (all-goals (grind tel--known-type tel--join-null tel--without-nil-p))))

(tel-theorem join-null-known ((type tel-ty))
  :prop (implies (tel--known-type type) :then (tel--known-type (tel--join-null type)))
  :by ((intro h) (unfold tel--join-null) (split)
       (all-goals (simp-all tel--without-nil-p tel--known-type h))))

(tel-theorem join-null-option ((type tel-ty))
  :prop (implies (tel--without-nil-p type)
                 :then (tel--option-type-p (tel--join-null type)))
  :by ((intro h) (unfold tel--join-null) (split)
       (all-goals (simp-all tel--without-nil-p tel--option-type-p h))))

(tel-theorem join-null-known-iff ((type tel-ty))
  :prop (iff (tel--known-type (tel--join-null type))
             (tel--known-type type))
  :by ((unfold tel--join-null) (split)
       (all-goals (simp-all tel--without-nil-p tel--known-type))))

(defun tel--declare-params (form)
  "Declare the type parameters in FORM, the value of :types.
Return their names.  They last as long as the binding of
`tel--named-types' in force."
  (cl-loop for p in (tel--proper-list form)
           for symbol = (and (symbolp p) (bare-symbol p))
           do (when (or (null symbol) (tel--named symbol)
                        (memq symbol '(nat int bool string float rat prop expr t)))
                (tel--fail (if p p form) "not a new type name: %s" (tel--show p)))
           (push (cons symbol (make-tel-named :name symbol :kind 'param
                                              :lean-name (tel-lean-name symbol)))
                 tel--named-types)
           collect symbol))

(defun tel--param-binders (leans)
  "Return Lean binders for the type parameter names LEANS."
  (mapcar (lambda (lean)
            (format "{%s : Type} [DecidableEq %s] [Inhabited %s]" lean lean lean))
          leans))
(tel-declare tel--param-binders ((leans (list string))) :returns (list string))

(tel-theorem param-binders-empty ()
  :prop (null (tel--param-binders nil))
  :by (simp tel--param-binders))

(defun tel--substitute (type bindings)
  "Replace the type parameters in TYPE by their values in the alist BINDINGS."
  (cond ((consp type) (mapcar (lambda (ty) (if (listp ty) (tel--substitute ty bindings)
                                             (alist-get ty bindings ty)))
                              type))
        (t (alist-get type bindings type))))

(defun tel--unify (pattern type params bindings)
  "Extend BINDINGS so that PATTERN covers TYPE; its variables are PARAMS.
Mismatches are left to the type check."
  (cond
   ((and pattern (memq pattern params))
    (let ((joined (tel--join (alist-get pattern bindings) type)))
      (setf (alist-get pattern bindings) (if (eq joined 'null) nil joined))
      bindings))
   ((and (consp pattern) (consp type) (eql (length pattern) (length type)))
    (cl-loop for p in pattern for ty in type
             do (setq bindings (tel--unify p ty params bindings)))
    bindings)
   ((tel--option-type-p pattern) (tel--unify (nth 2 pattern) type params bindings))
   (t bindings)))

(defun tel--type-name (type)
  "Return TYPE as the user writes it."
  (if type (format "%s" type) "unknown"))

;;;; Emacs ftype declarations

(defun tel--emacs-integer-bound (bound form)
  "Return integer BOUND, or nil for `*', in the Emacs type FORM."
  (let ((symbol (and (symbolp bound) (bare-symbol bound))))
    (cond ((eq symbol '*) nil)
          ((integerp bound) bound)
          (t (tel--fail form "invalid bound in Emacs integer type: %s"
                        (tel--show bound))))))

(defun tel--emacs-type (form)
  "Normalize the Emacs type specifier FORM for comparison with TEL types."
  (let ((type (tel--bare form)))
    (pcase type
      ('t '(e-any))
      ('natnum '(e-int 0 nil))
      ('integer '(e-int nil nil))
      ((or 'boolean 'bool) '(e-bool))
      ('string '(e-string))
      ('float '(e-float))
      ('list '(e-list))
      ('cons '(e-cons))
      ('symbol '(e-symbol))
      ('null '(e-null))
      ('nil '(e-null))
      (`(or . ,_)
       (let ((normalized (mapcar #'tel--emacs-type (cdr form))))
         (cons 'e-or
               (cl-mapcan (lambda (ty)
                            (if (eq (car-safe ty) 'e-or) (cdr ty) (list ty)))
                          normalized))))
      (`(and . ,_)
       (let ((normalized (mapcar #'tel--emacs-type (cdr form))))
         (cons 'e-and
               (cl-mapcan (lambda (ty)
                            (if (eq (car-safe ty) 'e-and) (cdr ty) (list ty)))
                          normalized))))
      (`(not ,_) (list 'e-not (tel--emacs-type (nth 1 form))))
      (`(member . ,_) (cons 'e-member (mapcar #'tel--bare (cdr form))))
      (`(integer ,_ ,_)
       (let ((lo (tel--emacs-integer-bound (nth 1 form) form))
             (hi (tel--emacs-integer-bound (nth 2 form) form)))
         (when (and lo hi (> lo hi))
           (tel--fail form "empty integer range in Emacs type: %s" (tel--show type)))
         (list 'e-int lo hi)))
      (`(function ,_ ,_)
       (let ((args (nth 1 form))
             (result (nth 2 form)))
         (unless (proper-list-p args)
           (tel--fail form "a function type needs a proper list of arguments: %s"
                      (tel--show type)))
         (dolist (arg args)
           (when (and (symbolp arg) (memq (bare-symbol arg) '(&optional &rest)))
             (tel--fail arg "optional and rest arguments are not supported in ftype: %s"
                        (tel--show arg))))
         (list 'e-func (mapcar #'tel--emacs-type args)
               (tel--emacs-type result))))
      (_ (tel--fail form "unknown Emacs type: %s" (tel--show type))))))

(defun tel--tel-accepts-literal-p (type value)
  "Return non-nil if VALUE is a value of the TEL type TYPE."
  (pcase type
    ('nat (and (integerp value) (>= value 0)))
    ('int (integerp value))
    ('bool (or (eq value t) (null value)))
    ('string (stringp value))
    ('float (floatp value))
    ('null (null value))
    (`(or null ,inner) (or (null value) (tel--tel-accepts-literal-p inner value)))
    (`(list ,elem)
     (and (proper-list-p value)
          (cl-loop for v in value always (tel--tel-accepts-literal-p elem v))))
    (`(cons ,car-type ,cdr-type)
     (and (consp value)
          (tel--tel-accepts-literal-p car-type (car value))
          (tel--tel-accepts-literal-p cdr-type (cdr value))))
    ((pred tel--enum-p)
     (and (symbolp value)
          (and (assq value (tel-named-constructors (tel--named type))) t)))
    ((pred tel--variant-p)
     (let* ((constructors (tel-named-constructors (tel--named type)))
            (tag (cond ((and (consp value) (symbolp (car value))) (car value))
                       ((symbolp value) value)
                       (t nil)))
            (constructor (and tag (assq tag constructors))))
       (cond
        ((and constructor (eq (car constructor) :other))
         (and (symbolp value) value (not (keywordp value))))
        ((null constructor)
         (and (symbolp value) value (not (keywordp value))
              (and (assq :other constructors) t)))
        ((null (cddr constructor)) (and (symbolp value) (eq value tag)))
        ((and (consp value) (eq (car value) tag)
              (= (length (cdr value)) (length (cddr constructor))))
         (cl-loop for v in (cdr value)
                  for field in (cddr constructor)
                  always (tel--tel-accepts-literal-p field v)))
        (t (and (symbolp value) value (not (keywordp value))
                (and (assq :other constructors) t))))))
    (_ nil)))

(defun tel--emacs-accepts-literal-p (emacs value)
  "Return non-nil if VALUE has normalized Emacs type EMACS."
  (pcase emacs
    ('(e-any) t)
    (`(e-or . ,parts)
     (cl-some (lambda (part) (tel--emacs-accepts-literal-p part value)) parts))
    (`(e-and . ,parts)
     (cl-every (lambda (part) (tel--emacs-accepts-literal-p part value)) parts))
    (`(e-not ,inner) (not (tel--emacs-accepts-literal-p inner value)))
    (`(e-member . ,values) (and (member value values) t))
    (`(e-int ,low ,high)
     (and (integerp value)
          (or (null low) (>= value low))
          (or (null high) (<= value high))))
    ('(e-bool) (or (eq value t) (null value)))
    ('(e-string) (stringp value))
    ('(e-float) (floatp value))
    ('(e-null) (null value))
    ('(e-list) (proper-list-p value))
    ('(e-cons) (consp value))
    ('(e-symbol) (symbolp value))
    (`(e-func ,_ ,_) (functionp value))
    (_ nil)))

(defun tel--emacs-subtype-tel-p (emacs type)
  "Return non-nil if every value of EMACS belongs to the TEL type TYPE."
  ;; A type without nil that is a subtype of an option type is a subtype
  ;; of the option's inner type.
  (if (and (tel--option-type-p type)
           (not (tel--emacs-accepts-literal-p emacs nil)))
      (tel--emacs-subtype-tel-p emacs (nth 2 type))
    (pcase emacs
      ('(e-any) nil)
      (`(e-or . ,parts)
       (cl-every (lambda (part) (tel--emacs-subtype-tel-p part type)) parts))
      (`(e-and . ,parts)
       (cl-some (lambda (part) (tel--emacs-subtype-tel-p part type)) parts))
      ('(e-not _) nil)
      (`(e-member . ,values)
       (cl-every (lambda (value) (tel--tel-accepts-literal-p type value)) values))
      (`(e-int ,low ,_)
       (pcase type
         ('nat (and low (>= low 0)))
         ('int t)
         (_ nil)))
      ('(e-bool)
       (and (tel--tel-accepts-literal-p type t)
            (tel--tel-accepts-literal-p type nil)))
      ('(e-string) (eq type 'string))
      ('(e-float) (eq type 'float))
      ('(e-null) (tel--tel-accepts-literal-p type nil))
      ('(e-list) nil)
      ('(e-cons) nil)
      ('(e-symbol) nil)
      (`(e-func ,args ,result)
       (and (eq (car-safe type) 'function)
            (= (length args) (length (nth 1 type)))
            (cl-loop for arg in args
                     for tel-arg in (nth 1 type)
                     always (tel--tel-subtype-emacs-p tel-arg arg))
            (tel--emacs-subtype-tel-p result (nth 2 type))))
      (_ nil))))

(defun tel--tel-values-in-p (type values)
  "Return non-nil if the TEL type TYPE has only values in VALUES."
  (cond
   ((eq type 'bool) (and (member t values) (member nil values)))
   ((eq type 'null) (and (member nil values) t))
   ((tel--enum-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (member (car constructor) values)))
   ((tel--variant-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (and (not (eq (car constructor) :other))
                         (null (cddr constructor))
                         (member (car constructor) values))))
   ((tel--option-type-p type)
    (and (member nil values)
         (tel--tel-values-in-p (nth 2 type) values)))
   (t nil)))

(defun tel--tel-subtype-list-p (type)
  "Return non-nil if every TEL value of TYPE is a proper list."
  (cond
   ((tel--list-type-p type) t)
   ((eq type 'null) t)
   ((tel--option-type-p type)
    (tel--tel-subtype-emacs-p (nth 2 type) '(e-list)))
   ((tel--variant-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (and (not (eq (car constructor) :other))
                         (cddr constructor))))
   (t nil)))

(defun tel--tel-subtype-cons-p (type)
  "Return non-nil if every TEL value of TYPE is a cons cell."
  (cond
   ((and (consp type) (eq (car type) 'cons)) t)
   ((tel--variant-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (and (not (eq (car constructor) :other))
                         (cddr constructor))))
   (t nil)))

(defun tel--tel-subtype-symbol-p (type)
  "Return non-nil if every TEL value of TYPE is a symbol."
  (cond
   ((memq type '(bool null)) t)
   ((tel--enum-p type) t)
   ((tel--variant-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (or (eq (car constructor) :other)
                        (null (cddr constructor)))))
   ((tel--option-type-p type)
    (tel--tel-subtype-emacs-p (nth 2 type) '(e-symbol)))
   (t nil)))

(defun tel--emacs-covers-cons-p (emacs)
  "Return non-nil if normalized EMACS is a type of every cons cell."
  (pcase emacs
    ('(e-any) t)
    ('(e-cons) t)
    ('(e-list) t)
    (`(e-or . ,parts) (cl-some #'tel--emacs-covers-cons-p parts))
    (`(e-and . ,parts) (cl-every #'tel--emacs-covers-cons-p parts))
    (_ nil)))

(defun tel--emacs-covers-symbol-p (emacs)
  "Return non-nil if normalized EMACS is a type of every symbol."
  (pcase emacs
    ('(e-any) t)
    ('(e-symbol) t)
    (`(e-or . ,parts) (cl-some #'tel--emacs-covers-symbol-p parts))
    (`(e-and . ,parts) (cl-every #'tel--emacs-covers-symbol-p parts))
    (_ nil)))

(defun tel--tel-subtype-not-p (type inner)
  "Return non-nil if no TEL value of TYPE has normalized Emacs type INNER."
  (pcase inner
    (`(e-member . ,values)
     (cl-loop for value in values
              never (tel--tel-accepts-literal-p type value)))
    (_ nil)))

(defun tel--tel-subtype-emacs-or-p (type parts)
  "Return non-nil if TEL type TYPE is covered by the union of PARTS."
  (cond
   ((cl-some (lambda (part) (tel--tel-subtype-emacs-p type part)) parts) t)
   ((eq type 'bool)
    (and (cl-some (lambda (part) (tel--emacs-accepts-literal-p part t)) parts)
         (cl-some (lambda (part) (tel--emacs-accepts-literal-p part nil)) parts)))
   ((eq type 'null)
    (cl-some (lambda (part) (tel--emacs-accepts-literal-p part nil)) parts))
   ((tel--enum-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (cl-some (lambda (part)
                               (tel--emacs-accepts-literal-p part (car constructor)))
                             parts)))
   ((tel--variant-p type)
    (cl-loop for constructor in (tel-named-constructors (tel--named type))
             always (cond
                      ((eq (car constructor) :other)
                       (cl-some #'tel--emacs-covers-symbol-p parts))
                      ((null (cddr constructor))
                       (cl-some (lambda (part)
                                  (tel--emacs-accepts-literal-p part (car constructor)))
                                parts))
                      (t (cl-some #'tel--emacs-covers-cons-p parts)))))
   ((tel--option-type-p type)
    (and (cl-some (lambda (part) (tel--emacs-accepts-literal-p part nil)) parts)
         (tel--tel-subtype-emacs-or-p (nth 2 type) parts)))
   ((tel--list-type-p type)
    (and (cl-some (lambda (part) (tel--emacs-accepts-literal-p part nil)) parts)
         (cl-some #'tel--emacs-covers-cons-p parts)))
   ((and (consp type) (eq (car type) 'cons))
    (cl-some #'tel--emacs-covers-cons-p parts))
   (t nil)))

(defun tel--tel-subtype-emacs-p (type emacs)
  "Return non-nil if every TEL value of TYPE has normalized Emacs type EMACS."
  (pcase emacs
    ('(e-any) t)
    (`(e-or . ,parts) (tel--tel-subtype-emacs-or-p type parts))
    (`(e-and . ,parts)
     (cl-every (lambda (part) (tel--tel-subtype-emacs-p type part)) parts))
    (`(e-not ,inner) (tel--tel-subtype-not-p type inner))
    (`(e-member . ,values) (tel--tel-values-in-p type values))
    (`(e-int ,low ,high)
     (pcase type
       ('nat (and (or (null low) (<= low 0)) (null high)))
       ('int (and (null low) (null high)))
       (_ nil)))
    ('(e-bool) (tel--tel-values-in-p type '(t nil)))
    ('(e-string) (eq type 'string))
    ('(e-float) (eq type 'float))
    ('(e-null) (tel--tel-values-in-p type '(nil)))
    ('(e-list) (tel--tel-subtype-list-p type))
    ('(e-cons) (tel--tel-subtype-cons-p type))
    ('(e-symbol) (tel--tel-subtype-symbol-p type))
    (`(e-func ,args ,result)
     (and (eq (car-safe type) 'function)
          (= (length args) (length (nth 1 type)))
          (cl-loop for arg in args
                   for tel-arg in (nth 1 type)
                   always (tel--emacs-subtype-tel-p arg tel-arg))
          (tel--tel-subtype-emacs-p (nth 2 type) result)))
    (_ nil)))

(defun tel--tel-coarse-type-p (type)
  "Return non-nil if Emacs types can only approximate the TEL type TYPE."
  (pcase type
    (`(list ,_) t)
    (`(cons ,_ ,_) t)
    (`(or null ,inner) (tel--tel-coarse-type-p inner))
    ((pred tel--enum-p) t)
    ((pred tel--variant-p) t)
    ((pred tel--struct-p) t)
    ((pred tel--named) (eq (tel-named-kind (tel--named type)) 'param))
    (_ nil)))

(defun tel--ftype-arg-compatible-p (emacs type)
  "Return non-nil if Emacs argument type EMACS agrees with TEL type TYPE."
  (or (eq (car-safe emacs) 'e-any)
      (tel--emacs-subtype-tel-p emacs type)
      (and (tel--tel-coarse-type-p type)
           (tel--tel-subtype-emacs-p type emacs))))

(defun tel--ftype-return-compatible-p (emacs type)
  "Return non-nil if Emacs return type EMACS agrees with TEL type TYPE."
  (or (tel--emacs-subtype-tel-p emacs type)
      (tel--tel-subtype-emacs-p type emacs)))

(defun tel--check-ftype (name ftype arg-types result-type form)
  "Check an inline Emacs FTYPE of NAME against its TEL declaration FORM.
ARG-TYPES and RESULT-TYPE are the types of the tel-declare in FORM."
  (unless (and (proper-list-p ftype)
               (symbolp (car-safe ftype))
               (eq (bare-symbol (car-safe ftype)) 'ftype)
               (or (= (length ftype) 2) (= (length ftype) 3)))
    (tel--fail ftype "expected (ftype (function (ARGS...) RETURN))"))
  (when (and (cddr ftype)
             (symbolp (nth 2 ftype))
             (not (eq (bare-symbol (nth 2 ftype)) name)))
    (tel--fail ftype "the ftype declaration names %s, not %s"
               (tel--show (nth 2 ftype)) name))
  (let* ((spec (nth 1 ftype))
         (normalized (tel--emacs-type spec)))
    (unless (eq (car-safe normalized) 'e-func)
      (tel--fail spec "ftype must give a function type, not %s" (tel--show spec)))
    (let* ((bare-spec (tel--bare spec))
           (emacs-args (nth 1 bare-spec))
           (emacs-result (nth 2 bare-spec))
           (norm-args (nth 1 normalized))
           (norm-result (nth 2 normalized)))
      (unless (= (length norm-args) (length arg-types))
        (tel--fail (nth 2 form)
                   "the ftype of %s takes %d arguments, but tel-declare gives %d"
                   name (length norm-args) (length arg-types)))
      (cl-loop for norm-arg in norm-args
               for emacs-arg in emacs-args
               for tel-arg in arg-types
               for index from 1
               unless (tel--ftype-arg-compatible-p norm-arg tel-arg)
               do (tel--fail (nth 2 form)
                             "the ftype and tel-declare disagree on argument %d of %s: ftype says %s, tel-declare says %s"
                             index name (tel--show emacs-arg) (tel--type-name tel-arg)))
      (unless (tel--ftype-return-compatible-p norm-result result-type)
        (tel--fail (nth 4 form)
                   "the ftype and tel-declare disagree on the return type of %s: ftype says %s, tel-declare says %s"
                   name (tel--show emacs-result) (tel--type-name result-type))))))


(tel-theorem elem-list ((e (or null tel-ty)))
  :prop (equal (tel--elem (list 'list e)) e)
  :by (unfold tel--elem))

(tel-theorem elem-nonlist ((type (or null tel-ty)))
  :prop (implies (not (tel--list-type-p type))
                 :then (equal (tel--elem type) nil))
  :by ((intro h) (unfold tel--elem)
       (split) (all-goals (simp-all tel--list-type-p h))))

(tel-theorem known-type-list ((e (or null tel-ty)))
  :prop (iff (tel--known-type (list 'list e)) (tel--known-type e))
  :by ((simp tel--known-type)))

(tel-theorem known-type-cons ((a (or null tel-ty)) (b (or null tel-ty)))
  :prop (iff (tel--known-type (list 'cons a b))
             (and (tel--known-type a) (tel--known-type b)))
  :by ((simp tel--known-type)))

(tel-theorem known-type-option ((e (or null tel-ty)))
  :prop (iff (tel--known-type (list 'or 'null e)) (tel--known-type e))
  :by ((simp tel--known-type)))

(tel-theorem known-type-function ((args (list (or null tel-ty)))
                                 (result (or null tel-ty)))
  :prop (iff (tel--known-type (list 'function args result))
             (and (tel--known-types args) (tel--known-type result)))
  :by ((simp tel--known-type)))

(tel-theorem known-types-cons ((x (or null tel-ty))
                              (rest (list (or null tel-ty))))
  :prop (iff (tel--known-types (cons x rest))
             (and (tel--known-type x) (tel--known-types rest)))
  :by ((simp tel--known-types)))

(provide 'tel-type)
;;; tel-type.el ends here
