;;; tel-assign.el --- Assignments and loops, as bindings and recursion -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Elisp code often keeps its state in local variables: it sets them
;; with setq and push, and goes over a list with dolist or loops with
;; while.  Before translation, such a body is written again without
;; assignments, so that it means the same and Lean can take it:
;;
;;   (setq x E) REST          (let ((x E)) REST)
;;   (push E x)               (setq x (cons E x))
;;   (pop x)                  the car of x, with x set to its cdr
;;   (cl-incf x N)            (setq x (+ x N))
;;   (if C (setq x 1)) REST   (if C (let ((x 1)) REST) REST)
;;   (dolist (e L) BODY) REST a named-let over L, whose end is REST
;;   (while C BODY) REST      a named-let that goes on while C holds
;;
;; What follows a statement is put where it continues, so a branch of an
;; `if' gets its own copy of the rest.  The loops become named-let loops
;; named dolist-E, dotimes-I and while, which :loops declares in the
;; short form (NAME OPTION...); the variables that a loop carries have
;; their types from :locals, from the arguments, or from a number,
;; string or t that they start with.  A loop ends the function, so its
;; type is the function's.
;;
;; nreverse is read as reverse where that cannot be told apart: its
;; argument is a local list that this function made with push, that
;; nothing else holds, and that is not read afterwards.

;;; Code:

(require 'cl-lib)
(require 'tel-type)

(defmacro tel--the (_type value)
  "VALUE, which Lean takes at the type of a local of :locals.
In Emacs, where the loops that tel makes are run against Lean's, it is
VALUE itself."
  value)

(defun tel--regex-data (re fold string start)
  "The match data of RE in STRING from START, with FOLD as case-fold-search.
A list of (BEGIN . END) or nil for each group, the whole match first; nil
if nothing matches.  Lean's `Tel.Match.data'; here for the loops that tel
makes, which are run against Lean's."
  (let ((case-fold-search fold))
    (when (string-match re string start)
      (let ((d (match-data t)) out)
        (while d
          (push (and (car d) (cons (car d) (cadr d))) out)
          (setq d (cddr d)))
        (nreverse out)))))

(defun tel--regex-start (data)
  "Where the match of DATA begins, or nil."
  (car (car data)))

(defun tel--regex-clamped (p string)
  "Return (BEGIN . END) of the match range P clamped to STRING."
  (let* ((end (min (cdr p) (length string))) (begin (min (car p) end)))
    (cons begin end)))
(tel-declare tel--regex-clamped
  ((p (cons nat nat)) (string string)) (cons nat nat))

(tel-theorem regex-clamped-bounds ((p (cons nat nat)) (string string))
  :prop (let ((bounds (tel--regex-clamped p string)))
          (and (<= (car bounds) (cdr bounds))
               (<= (cdr bounds) (length string)))
          )
  :by ((unfold tel--regex-clamped) (simp) (omega)))

(tel-theorem regex-clamped-start-within ((p (cons nat nat)) (string string))
  :prop (<= (car (tel--regex-clamped p string)) (length string))
  :by ((unfold tel--regex-clamped) (omega)))

(tel-theorem regex-clamped-start-le ((p (cons nat nat)) (string string))
  :prop (<= (car (tel--regex-clamped p string)) (car p))
  :by ((unfold tel--regex-clamped) (omega)))

(tel-theorem regex-clamped-end-le ((p (cons nat nat)) (string string))
  :prop (<= (cdr (tel--regex-clamped p string)) (cdr p))
  :by ((unfold tel--regex-clamped) (omega)))

(tel-theorem regex-clamped-inside ((a nat) (b nat) (string string))
  :prop (implies (and (<= a b) (<= b (length string)))
                 :then (equal (tel--regex-clamped (cons a b) string)
                              (cons a b)))
  :by ((intro h) (obtain (hab hb) h)
       (unfold tel--regex-clamped) (simp hab hb)))

(tel-theorem regex-clamped-idempotent ((p (cons nat nat)) (string string))
  :prop (equal (tel--regex-clamped (tel--regex-clamped p string) string)
               (tel--regex-clamped p string))
  :by ((unfold tel--regex-clamped) (simp)))

(defun tel--regex-group (data n string &optional _form)
  "Group N of DATA in STRING, as `match-string', or nil."
  (when-let* ((p (nth n data)))
    (let ((bounds (tel--regex-clamped p string)))
      (substring string (car bounds) (cdr bounds)))))

(defun tel--regex-bound (data n last &optional _form)
  "Where group N of DATA begins, or with LAST ends, or nil."
  (when-let* ((p (nth n data))) (if last (cdr p) (car p))))

(defun tel--replace (tree old new)
  "Return TREE with the object OLD replaced by NEW, wherever it is."
  (cond ((eq tree old) new)
        ((consp tree) (cons (tel--replace (car tree) old new) (tel--replace (cdr tree) old new)))
        (t tree)))

(defconst tel--statement-heads
  '(setq push pop cl-incf cl-decf dolist dotimes while nreverse)
  "Forms that `tel--expand-statements' writes again.")

(defvar tel--st-extra-heads nil
  "More statements, in a function that reads the match data.")

(defconst tel--match-readers '(match-string match-string-no-properties match-beginning match-end)
  "Functions that read what string-match left.")

(defconst tel--match-clobbers '(string-match split-string string-trim string-trim-left
                                string-trim-right looking-at re-search-forward re-search-backward)
  "Functions that change the match data.")

(defun tel--statement-p (form)
  "Return non-nil if FORM has a statement outside quoted data."
  (cond ((not (consp form)) nil)
        ((eq (car form) 'quote) nil)
        ((and (symbolp (car form))
              (or (memq (car form) tel--statement-heads) (memq (car form) tel--st-extra-heads)))
         t)
        (t (let ((found nil))
             (while (and (consp form) (not found))
               (setq found (tel--statement-p (pop form))))
             found))))

(defun tel--symbols-in (form)
  "Return the bare symbols in FORM."
  (let (out)
    (cl-labels ((walk (x)
                  (cond ((symbolp x) (when x (push (bare-symbol x) out)))
                        ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk form))
    out))

(defun tel--pattern-binds (pattern)
  "Return the variables that the pcase PATTERN binds; conservative."
  (pcase pattern
    ((pred tel--catch-all-pattern-p) (list (bare-symbol pattern)))
    (`(,'\` ,q)
     (let (out)
       (cl-labels ((walk (x)
                     (pcase x
                       (`(,'\, ,p) (setq out (append (tel--pattern-binds p) out)))
                       (`(,a . ,b) (walk a) (walk b)))))
         (walk q))
       out))
    (`(or . ,ps) (apply #'append (mapcar #'tel--pattern-binds ps)))
    (`(and . ,ps) (apply #'append (mapcar #'tel--pattern-binds ps)))))

(defun tel--catch-all-pattern-p (pattern)
  "Return non-nil if PATTERN is a variable."
  (and (symbolp pattern) pattern (not (eq pattern t)) (not (eq pattern '_))
       (not (keywordp (bare-symbol pattern)))))

(defun tel--free-p (var form)
  "Return non-nil if VAR may occur free in FORM.
This errs on the side of yes."
  (cl-labels
      ((free (x)
         (cond
          ((symbolp x) (and x (eq (bare-symbol x) var)))
          ((not (consp x)) nil)
          ((eq (car x) 'quote) nil)
          ((eq (car x) 'function) (free (cadr x)))
          ((and (memq (car x) '(let let*)) (consp (cdr x)) (listp (cadr x)))
           (let ((bindings (cadr x)) (shadowed nil) (found nil))
             (dolist (b bindings)
               (let ((name (if (consp b) (car b) b)))
                 (when (and (consp b) (not shadowed) (free (cadr b))) (setq found t))
                 (when (and (eq (car x) 'let*) (symbolp name) (eq (bare-symbol name) var))
                   (setq shadowed t))))
             (or found
                 (and (not shadowed)
                      (not (cl-some (lambda (b) (let ((n (if (consp b) (car b) b)))
                                                  (and (symbolp n) (eq (bare-symbol n) var))))
                                    bindings))
                      (cl-some #'free (cddr x))))))
          ((eq (car x) 'lambda)
           (and (not (memq var (tel--symbols-in (cadr x)))) (cl-some #'free (cddr x))))
          ((eq (car x) 'named-let)
           (or (cl-some (lambda (b) (and (consp b) (free (cadr b)))) (nth 2 x))
               (and (not (cl-some (lambda (b) (eq (bare-symbol (car-safe b)) var)) (nth 2 x)))
                    (cl-some #'free (nthcdr 3 x)))))
          ((eq (car x) 'pcase)
           (or (free (cadr x))
               (cl-some (lambda (c)
                          (and (consp c) (not (memq var (tel--pattern-binds (car c))))
                               (cl-some #'free (cdr c))))
                        (cddr x))))
          (t (let ((found nil))
               (while (and (consp x) (not found)) (setq found (free (pop x))))
               (or found (and x (free x))))))))
    (free form)))

;;;; The state of one function

(cl-defstruct (tel--stmts (:constructor tel--make-stmts))
  types                                 ; alist of (VAR . TYPE)
  declared                              ; the part of TYPES that :locals gives
  result                                ; the function's type
  names                                 ; symbols already used
  loops                                 ; (NAME VARS) of the loops made, last first
  fresh-lists                           ; locals that nreverse may reverse
  fixed                                 ; arguments that are never set
  where)                                ; the form to blame

(defvar tel--st nil "The `tel--stmts' of the function being written again.")

(defvar tel--st-match nil
  "(DATA . STRING) where the rest of the code knows the match data: DATA is
the local that holds it, STRING the variable that was searched.")

(defvar tel--st-fold t "The value of case-fold-search, t unless the code binds it.")

(defun tel--st-touches-match-p (form)
  "Return non-nil if FORM may change the match data."
  (cond ((not (consp form)) nil)
        ((eq (car form) 'quote) nil)
        ((and (symbolp (car form))
              (memq (car form) (append tel--match-clobbers (cl-set-difference
                                                            tel--st-extra-heads
                                                            tel--match-readers))))
         t)
        (t (let ((found nil))
             (while (and (consp form) (not found))
               (setq found (tel--st-touches-match-p (pop form))))
             found))))

(defun tel--st-fresh (base)
  "Return a new symbol like BASE, not used in the function."
  (let ((n 1) (name base))
    (while (memq name (tel--stmts-names tel--st))
      (setq n (1+ n) name (intern (format "%s-%d" base n))))
    (push name (tel--stmts-names tel--st))
    name))

(defun tel--st-fail (form fmt &rest args)
  "Fail at FORM, or at the function, with FMT and ARGS."
  (apply #'tel--fail (if (tel--find-pos form) form (tel--stmts-where tel--st)) fmt args))

(defun tel--st-literal-type (init)
  "Return the type of the starting value INIT if it tells, or nil."
  (cond ((natnump init) 'nat) ((integerp init) 'int) ((stringp init) 'string)
        ((eq init t) 'bool)
        ((eq (car-safe init) 'length) 'nat)))

(defun tel--st-note-local (var init)
  "Note the type of the local VAR, which starts as INIT, where it tells."
  (let ((var (bare-symbol var)))
    (unless (assq var (tel--stmts-types tel--st))
      (when-let* ((type (tel--st-literal-type (tel--bare init))))
        (push (cons var type) (tel--stmts-types tel--st))))))

;;;; Writing statements again

;; K is the rest of the function: given the form whose value the
;; statement has, it returns the code that goes on from there.

(defun tel--st-branches (k &optional form)
  "Return a function like K for several branches, which K sees once.
Fail later if the rest of the function has a loop, which a second copy
would repeat.  If a branch of FORM may change the match data, the rest
does not know it."
  (let ((uses 0))
    (cl-flet ((check (code value)
                (setq uses (1+ uses))
                (when (and (> uses 1) (tel--find-named-let-any code))
                  (tel--st-fail value "a loop after an if or a pcase that sets variables \
is not supported; move the loop into a function of its own"))
                code))
      (if (tel--st-touches-match-p form)
          ;; Each branch knows its own match data, so each has its own rest.
          (lambda (value) (check (funcall k value) value))
        (let* ((hole (make-symbol "value"))
               (code (funcall k hole)))
          (lambda (value) (tel--replace (check code value) hole value)))))))

(defun tel--find-named-let-any (tree)
  "Return non-nil if TREE has a named-let outside quoted data."
  (cond ((not (consp tree)) nil)
        ((eq (car tree) 'quote) nil)
        ((eq (car tree) 'named-let) t)
        (t (let ((found nil))
             (while (and (consp tree) (not found))
               (setq found (tel--find-named-let-any (pop tree))))
             found))))

(defun tel--st-scoped (names k)
  "Return K, made to fail if its code would see NAMES bound around it."
  (if (null names) k
    (lambda (value)
      (let* ((hole (make-symbol "value"))
             (code (funcall k hole)))
        (dolist (n names)
          (when (tel--free-p (bare-symbol n) code)
            (tel--st-fail n "%s is bound here and also used after this form; rename one"
                          (bare-symbol n))))
        (tel--replace code hole value)))))

(defun tel--st-discard (form then)
  "Return a continuation that drops the value of FORM and goes on with THEN.
Only a statement may stand where its value is not used: anything else
could be an error that Lean would never see."
  (lambda (value)
    (unless (or (not (consp value)) (memq (car value) '(quote reverse tel--regex-start)))
      (tel--st-fail form "the value of %s is not used; only statements such as setq \
may stand here" (tel--show form)))
    (funcall then)))

(defun tel--st (form k scope)
  "Write FORM again without statements; K continues with its value.
SCOPE lists the local variables, innermost first."
  (pcase form
    (`(progn) (setq form nil))
    (`(progn ,f) (setq form f)))
  (if (not (tel--statement-p form))
      (funcall k form)
    (pcase form
      (`(progn) (funcall k nil))
      (`(progn ,f) (tel--st f k scope))
      (`(progn ,f . ,rest)
       (tel--st f (tel--st-discard f (lambda () (tel--st `(progn ,@rest) k scope))) scope))
      (`(,(and head (or 'let 'let*)) ,(and bindings (pred listp)) . ,body)
       (tel--st-let head bindings body k scope))
      (`(setq . ,pairs) (tel--st-setq form pairs k scope))
      (`(push ,e ,(and var (pred symbolp))) (tel--st `(setq ,var (cons ,e ,var)) k scope))
      (`(pop ,(and var (pred symbolp)))
       (tel--st-check-local var scope form)
       (let ((head (tel--st-fresh 'popped)))
         `(let ((,head (car ,var)))
            (let ((,var (cdr ,var)))
              ,(funcall k head)))))
      (`(,(and op (or 'cl-incf 'cl-decf)) ,(and var (pred symbolp)) . ,by)
       (tel--st `(setq ,var (,(if (eq op 'cl-incf) '+ '-) ,var ,(if by (car by) 1)))
                k scope))
      (`(when ,c . ,body) (tel--st `(if ,c (progn ,@body)) k scope))
      (`(unless ,c . ,body) (tel--st `(if ,c nil (progn ,@body)) k scope))
      (`(if ,c ,then . ,else)
       (tel--st c (lambda (test)
                    (let ((k (tel--st-branches k (cons then else))))
                      `(if ,test ,(tel--st then k scope)
                         ,(tel--st `(progn ,@else) k scope))))
                scope))
      (`(cond . ,clauses) (tel--st (tel--st-cond form clauses) k scope))
      (`(pcase ,value . ,clauses) (tel--st-pcase value clauses k scope))
      (`(dolist ,spec . ,body) (tel--st-dolist form spec body k scope))
      (`(dotimes ,spec . ,body) (tel--st-dotimes form spec body k scope))
      (`(while ,c . ,body) (tel--st-while form c body k scope))
      (`(nreverse ,(and var (pred symbolp)))
       (tel--st-check-local var scope form)
       (unless (memq (bare-symbol var) (tel--stmts-fresh-lists tel--st))
         (tel--st-fail form "nreverse of %s, which is not a list that only this function \
holds; use reverse" (bare-symbol var)))
       (let* ((hole (make-symbol "value"))
              (code (funcall k hole)))
         (when (tel--free-p (bare-symbol var) code)
           (tel--st-fail form "%s is read after nreverse took it apart; use reverse"
                         (bare-symbol var)))
         (tel--replace code hole `(reverse ,var))))
      (`(nreverse ,_) (tel--st-fail form "nreverse of a value that is not a variable; use reverse"))
      (`(and) (funcall k t))
      (`(and ,a) (tel--st a k scope))
      (`(and ,a . ,rest)
       (tel--st a (lambda (v)
                    (let ((k (tel--st-branches k rest)))
                      `(if ,v ,(tel--st `(and ,@rest) k scope) ,(funcall k nil))))
                scope))
      (`(or) (funcall k nil))
      (`(or ,a) (tel--st a k scope))
      (`(or ,a . ,rest)
       (tel--st a (lambda (v)
                    (let ((k (tel--st-branches k rest))
                          (temp (if (symbolp v) v (tel--st-fresh 'value))))
                      (let ((code `(if ,temp ,(funcall k temp) ,(tel--st `(or ,@rest) k scope))))
                        (if (eq temp v) code `(let ((,temp ,v)) ,code)))))
                scope))
      (`(string-match ,re ,string . ,start) (tel--st-string-match form re string start k scope))
      (`(,(or 'match-string 'match-string-no-properties) ,n ,string)
       (tel--st-match-read form string scope
                           (lambda (data) (funcall k `(tel--regex-group ,data ,n ,string ',form)))))
      (`(,(and op (or 'match-beginning 'match-end)) ,n)
       (tel--st-match-read form nil scope
                           (lambda (data) (funcall k `(tel--regex-bound ,data ,n ,(eq op 'match-end)
                                                                        ',form)))))
      ((and `(,(and f (pred symbolp)) . ,args) (guard (memq f tel--st-extra-heads)))
       ;; It may change the match data.
       (tel--st-call f args (lambda (v) (let ((tel--st-match nil)) (funcall k v))) scope))
      ((or `(lambda ,args . ,body) `(function (lambda ,args . ,body)))
       (funcall k (tel--st-lambda form args body scope)))
      (`(,(or 'lambda 'function 'quote 'named-let) . ,_)
       (tel--st-fail form "a statement inside %s is not supported" (car form)))
      ((and `(,(and f (pred symbolp)) . ,args)
            (guard (not (or (special-form-p (bare-symbol f)) (macrop (bare-symbol f))))))
       (tel--st-call f args k scope))
      (_ (tel--st-fail form "cannot write this again without statements: %s"
                       (tel--show form))))))

(defun tel--st-typed-value (var value)
  "Return VALUE, with the type of VAR if :locals gives it."
  (let ((type (cdr (assq (bare-symbol var) (tel--stmts-declared tel--st)))))
    (if type `(tel--the ,type ,value) value)))

(defun tel--st-string-match (form re string start k scope)
  "Write the string-match FORM of RE in STRING from START again.
The match data becomes a local; K continues with where the match begins."
  (unless (stringp (tel--bare re))
    (tel--st-fail form "a regexp must be a literal string here"))
  (tel--st-call
   'tel--regex-data (list re tel--st-fold string (car start))
   (lambda (call)
     (let* ((searched (nth 3 call))
            (data (tel--st-fresh 'match-data))
            (type '(list (or null (cons nat nat)))))
       (push (cons data type) (tel--stmts-types tel--st))
       `(let ((,data (tel--the ,type ,call)))
          ,(let ((tel--st-match (and (symbolp searched) searched
                                     (cons data (bare-symbol searched)))))
             (funcall k `(tel--regex-start ,data))))))
   scope))

(defun tel--st-match-read (form string scope k)
  "Read the match data for FORM, whose string is STRING; K gets its local.
SCOPE is checked for STRING."
  (ignore scope)
  (unless tel--st-match
    (tel--st-fail form "%s needs a string-match before it in this function, with \
nothing in between that changes the match data" (car form)))
  (when (and string (not (and (symbolp string)
                              (eq (bare-symbol string) (cdr tel--st-match)))))
    (tel--st-fail form "%s must be given the variable that string-match searched, %s"
                  (car form) (cdr tel--st-match)))
  (funcall k (car tel--st-match)))

(defvar tel--st-outside nil "The variables outside the lambda being written again.")

(defun tel--st-lambda (form args body outside)
  "Write the lambda FORM of ARGS and BODY again, as a function of its own:
it knows no match data when it starts, and sets only its own variables,
not those of OUTSIDE."
  (when (tel--find-heads body '(dolist dotimes while))
    (tel--st-fail form "a loop inside a lambda is not supported yet"))
  (unless (proper-list-p args) (tel--st-fail form "malformed lambda"))
  (let ((tel--st-match nil)
        (tel--st-outside (append outside tel--st-outside))
        (own (mapcar #'bare-symbol (cl-remove-if (lambda (a) (memq a '(&optional &rest))) args))))
    `(lambda ,args ,(tel--st `(progn ,@body) #'identity (reverse own)))))

(defun tel--st-check-local (var scope form)
  "Fail unless VAR, set by FORM, is a local variable in SCOPE."
  (unless (memq (bare-symbol var) scope)
    (if (memq (bare-symbol var) tel--st-outside)
        (tel--st-fail form "a lambda cannot set %s, which is bound outside it" (bare-symbol var))
      (tel--st-fail form "%s is not a local variable or an argument here"
                    (bare-symbol var)))))

(defun tel--st-let (head bindings body k scope)
  "Write (HEAD BINDINGS . BODY) again; K continues and SCOPE is outside."
  (let ((names (mapcar (lambda (b) (bare-symbol (if (consp b) (car b) b))) bindings)))
    (when (and (eq head 'let) (cdr bindings))
      (dolist (b bindings)
        (when (and (consp b) (cl-some (lambda (n) (tel--free-p n (cadr b))) names))
          (tel--st-fail b "this let refers to a variable that it also binds; use let*"))))
    (let ((k (tel--st-scoped names k)))
      (cl-labels
          ((bind (rest scope)
             (if (null rest) (tel--st `(progn ,@body) k scope)
               (let* ((b (car rest))
                      (var (if (consp b) (car b) b))
                      (init (and (consp b) (cadr b))))
                 (tel--st-note-local var init)
                 (when (eq (bare-symbol var) 'case-fold-search)
                   (unless (memq (tel--bare init) '(nil t))
                     (tel--st-fail b "case-fold-search must be bound to nil or t")))
                 (tel--st init
                          (lambda (value)
                            `(let ((,var ,(tel--st-typed-value var value)))
                               ,(let ((tel--st-fold (if (eq (bare-symbol var) 'case-fold-search)
                                                        (and (tel--bare init) t)
                                                      tel--st-fold))
                                      ;; A local of the name of the searched
                                      ;; string is another string.
                                      (tel--st-match (and (not (eq (bare-symbol var)
                                                                   (cdr tel--st-match)))
                                                          tel--st-match)))
                                  (bind (cdr rest) (cons (bare-symbol var) scope)))))
                          scope)))))
        (bind bindings scope)))))

(defun tel--st-setq (form pairs k scope)
  "Write the setq FORM of PAIRS again; K continues within SCOPE."
  (unless (and pairs (cl-evenp (length pairs)))
    (tel--st-fail form "setq needs variables and values in pairs"))
  (let ((var (car pairs)) (value (cadr pairs)))
    (unless (symbolp var) (tel--st-fail form "setq of %s" (tel--show var)))
    (tel--st-check-local var scope form)
    (tel--st value
             (lambda (v)
               `(let ((,var ,(tel--st-typed-value var v)))
                  ,(let ((tel--st-match (and (not (eq (bare-symbol var) (cdr tel--st-match)))
                                             tel--st-match)))
                     (if (cddr pairs) (tel--st `(setq ,@(cddr pairs)) k scope)
                       (funcall k var)))))
             scope)))

(defun tel--st-cond (form clauses)
  "Return the cond FORM of CLAUSES as ifs."
  (if (null clauses) nil
    (pcase (car clauses)
      (`(,c) `(if ,c ,c ,(tel--st-cond form (cdr clauses))))
      (`(,c . ,body) `(if ,c (progn ,@body) ,(tel--st-cond form (cdr clauses))))
      (_ (tel--st-fail form "malformed cond clause")))))

(defun tel--st-pcase (value clauses k scope)
  "Write the pcase on VALUE with CLAUSES again; K continues within SCOPE."
  (tel--st value
           (lambda (v)
             (let ((k (tel--st-branches k clauses))
                   (catch-all (cl-some (lambda (c) (or (eq (car-safe c) '_)
                                                       (tel--catch-all-pattern-p (car-safe c))))
                                       clauses)))
               `(pcase ,v
                  ,@(mapcar (lambda (c)
                              (let ((bound (tel--pattern-binds (car c))))
                                (list (car c)
                                      (tel--st `(progn ,@(cdr c)) (tel--st-scoped bound k)
                                               (append bound scope)))))
                            clauses)
                  ;; No clause matches: pcase gives nil.
                  ,@(unless catch-all (list (list '_ (funcall k nil)))))))
           scope))

(defun tel--st-call (f args k scope)
  "Write the call of F on ARGS again, left to right; K continues within SCOPE."
  (when (and tel--st-match (tel--st-touches-match-p args))
    ;; A function given as an argument may search.
    (let ((k0 k)) (setq k (lambda (v) (let ((tel--st-match nil)) (funcall k0 v))))))
  (cl-labels
      ((eval (rest done)
         (if (null rest) (funcall k `(,f ,@(reverse done)))
           (if (not (cl-some #'tel--statement-p rest))
               (funcall k `(,f ,@(reverse done) ,@rest))
             (tel--st (car rest)
                      (lambda (v)
                        ;; A value needs a name only if what follows
                        ;; could change what it reads.
                        (if (or (not (consp v)) (eq (car-safe v) 'quote)
                                (not (cl-some #'tel--statement-p (cdr rest))))
                            (eval (cdr rest) (cons v done))
                          (let ((temp (tel--st-fresh 'arg)))
                            `(let ((,temp ,v)) ,(eval (cdr rest) (cons temp done))))))
                      scope)))))
    (eval args nil)))

;;;; Loops

(defun tel--st-carried (scope forms)
  "Return the variables of SCOPE that FORMS use, outermost first.
An argument that is never set is left out: the loop has it anyway."
  (cl-remove-if-not (lambda (v) (and (not (memq v (tel--stmts-fixed tel--st)))
                                     (cl-some (lambda (f) (tel--free-p v f)) forms)))
                    (reverse (delete-dups (copy-sequence scope)))))

(defun tel--st-assigned (body)
  "Return the variables that BODY sets."
  (let (out)
    (cl-labels ((walk (x)
                  (when (and (consp x) (not (eq (car x) 'quote)))
                    (pcase x
                      (`(setq . ,pairs)
                       (while pairs
                         (when (symbolp (car pairs)) (push (bare-symbol (car pairs)) out))
                         (setq pairs (cddr pairs))))
                      (`(push ,_ ,(and v (pred symbolp))) (push (bare-symbol v) out))
                      (`(,(or 'pop 'cl-incf 'cl-decf) ,(and v (pred symbolp)) . ,_)
                       (push (bare-symbol v) out)))
                    (while (consp x) (walk (pop x))))))
      (walk body))
    out))

(defun tel--st-typed (vars form)
  "Return VARS as ((VAR TYPE)...); blame FORM for one without a type."
  (mapcar (lambda (v)
            (list v (or (cdr (assq v (tel--stmts-types tel--st)))
                        (tel--st-fail form "give the type of %s in :locals" v))))
          vars))

(defun tel--st-loop (base form vars)
  "Note a loop like BASE for FORM, carrying VARS; return its name."
  (let ((name (tel--st-fresh base)))
    (push (list name (tel--st-typed vars form) form) (tel--stmts-loops tel--st))
    name))

(defun tel--st-dolist (form spec body k scope)
  "Write the dolist FORM of SPEC and BODY again; K continues within SCOPE."
  (let ((tel--st-match (and (not (tel--st-touches-match-p body)) tel--st-match)))
    (tel--st-dolist-1 form spec body k scope)))

(defun tel--st-no-inner-loop (form body)
  "Fail if BODY, of the loop FORM, has a loop of its own."
  (when (cl-some (lambda (f) (tel--find-heads f '(dolist dotimes while))) body)
    (tel--st-fail form "a loop inside a loop is not supported yet; move the inner one \
into a function of its own")))

(defun tel--find-heads (form heads)
  "Return non-nil if FORM calls one of HEADS outside quoted data."
  (cond ((not (consp form)) nil)
        ((eq (car form) 'quote) nil)
        ((and (symbolp (car form)) (memq (car form) heads)) t)
        (t (let ((found nil))
             (while (and (consp form) (not found))
               (setq found (tel--find-heads (pop form) heads)))
             found))))

(defun tel--st-dolist-1 (form spec body k scope)
  "Do the work of `tel--st-dolist' for FORM, SPEC, BODY, K and SCOPE."
  (tel--st-no-inner-loop form body)
  (pcase spec
    (`(,(and var (pred symbolp)) ,list . ,result)
     (let ((var (bare-symbol var)))
       (when (and result (tel--free-p var (car result)))
         (tel--st-fail form "the result of dolist refers to %s, which is nil there" var))
       (tel--st
        list
        (lambda (items)
          (let* ((rest (tel--st-fresh 'rest))
                 (more (tel--st-fresh 'more))
                 (hole (make-symbol "value"))
                 (after (tel--st (car result) k scope))
                 (step (tel--st `(progn ,@body) (tel--st-discard form (lambda () hole))
                                (cons var scope)))
                 (carried (tel--st-carried (remq var scope) (list after step)))
                 (element (or (cdr (assq var (tel--stmts-types tel--st)))
                              (let ((ty (and (symbolp items)
                                             (cdr (assq (bare-symbol items)
                                                        (tel--stmts-types tel--st))))))
                                (and (eq (car-safe ty) 'list) (cadr ty)))
                              (tel--st-fail form "give the type of %s in :locals" var)))
                 (name nil))
            (push (cons rest (list 'list element)) (tel--stmts-types tel--st))
            (setq name (tel--st-loop (intern (format "dolist-%s" var)) form (cons rest carried)))
            (when (tel--free-p var after)
              (tel--st-fail form "%s is used after its dolist" var))
            `(named-let ,name ((,rest ,items) ,@(mapcar (lambda (v) (list v v)) carried))
               (pcase ,rest
                 ('nil ,after)
                 (,(list '\` (cons (list '\, var) (list '\, more)))
                  ,(tel--replace step hole `(,name ,more ,@carried)))))))
        scope)))
    (_ (tel--st-fail form "expected (dolist (VAR LIST [RESULT]) BODY...)"))))

(defun tel--st-dotimes (form spec body k scope)
  "Write the dotimes FORM of SPEC and BODY again; K continues within SCOPE."
  (let ((tel--st-match (and (not (tel--st-touches-match-p body)) tel--st-match)))
    (tel--st-dotimes-1 form spec body k scope)))

(defun tel--st-dotimes-1 (form spec body k scope)
  "Do the work of `tel--st-dotimes' for FORM, SPEC, BODY, K and SCOPE."
  (tel--st-no-inner-loop form body)
  (pcase spec
    (`(,(and var (pred symbolp)) ,count . ,result)
     (let ((var (bare-symbol var)))
       (tel--st
        count
        (lambda (n)
          (let* ((limit (tel--st-fresh 'count))
                 (hole (make-symbol "value"))
                 (after (tel--st (car result) k (cons var scope)))
                 (step (tel--st `(progn ,@body) (tel--st-discard form (lambda () hole))
                                (cons var scope)))
                 (carried (tel--st-carried (remq var scope) (list after step)))
                 (name nil))
            (push (cons limit 'nat) (tel--stmts-types tel--st))
            (push (cons var 'nat) (tel--stmts-types tel--st))
            (setq name (tel--st-loop (intern (format "dotimes-%s" var)) form
                                     (append (list limit var) carried)))
            `(let ((,limit ,n))
               (named-let ,name ((,limit ,limit) (,var 0)
                                 ,@(mapcar (lambda (v) (list v v)) carried))
                 (if (< ,var ,limit)
                     ,(tel--replace step hole `(,name ,limit (1+ ,var) ,@carried))
                   ,after)))))
        scope)))
    (_ (tel--st-fail form "expected (dotimes (VAR COUNT [RESULT]) BODY...)"))))

(defun tel--st-while (form test body k scope)
  "Write the while FORM of TEST and BODY again; K continues within SCOPE."
  (let* ((tel--st-match (and (not (tel--st-touches-match-p (cons test body))) tel--st-match))
         (hole (make-symbol "value"))
         (_ (tel--st-no-inner-loop form (cons test body)))
         ;; The body runs after the test, which may search.
         (code (tel--st test
                        (lambda (c)
                          (if (null c)
                              ;; A test that is nil here: the body cannot run.
                              (funcall k nil)
                          (let* ((k (tel--st-branches k body))
                                 (step (tel--st `(progn ,@body)
                                                (tel--st-discard form (lambda () hole)) scope)))
                            `(if ,c ,step ,(funcall k nil)))))
                        scope))
         (carried (tel--st-carried scope (list code)))
         (name (tel--st-loop 'while form carried)))
    `(named-let ,name ,(mapcar (lambda (v) (list v v)) carried)
       ,(tel--replace code hole `(,name ,@carried)))))

;;;; nreverse

(defun tel--st-fresh-lists (body locals)
  "Return the LOCALS that BODY only builds with push and nil, and only reads
where the list cannot escape."
  (let ((bad nil))
    (cl-labels
        ((value-ok (v e)
           ;; What a fresh list V may be set to.
           (or (null e)
               (and (consp e) (eq (car e) 'list))
               (and (consp e) (eq (car e) 'cons) (eq (tel--bare (nth 2 e)) v))))
         (walk (x)
           (cond
            ((symbolp x) (when (memq (and x (bare-symbol x)) locals) (push (bare-symbol x) bad)))
            ((not (consp x)) nil)
            ((eq (car x) 'quote) nil)
            ((and (eq (car x) 'push) (symbolp (nth 2 x)))
             (walk (nth 1 x)))
            ((eq (car x) 'setq)
             (let ((pairs (cdr x)))
               (while pairs
                 (let ((v (and (symbolp (car pairs)) (bare-symbol (car pairs)))))
                   (when (and (memq v locals) (not (value-ok v (tel--bare (cadr pairs)))))
                     (push v bad))
                   (if (and (memq v locals) (eq (car-safe (cadr pairs)) 'cons))
                       (walk (nth 1 (cadr pairs)))
                     (walk (cadr pairs))))
                 (setq pairs (cddr pairs)))))
            ((and (memq (car x) '(let let*)) (listp (cadr x)))
             (dolist (b (cadr x))
               (when (consp b)
                 (let ((v (bare-symbol (car b))))
                   (when (and (memq v locals) (not (value-ok v (tel--bare (cadr b)))))
                     (push v bad)))
                 (walk (cadr b))))
             (mapc #'walk (cddr x)))
            ((memq (car x) '(nreverse car cdr cadr cddr nth length null not consp listp
                                      when unless if and or cond))
             (dolist (a (cdr x))
               (if (and (symbolp a) (memq (bare-symbol a) locals)) nil (walk a))))
            (t (while (consp x) (walk (pop x)))))))
      (walk body))
    (cl-set-difference locals bad)))

;;;; Functions

(defun tel--st-locals (form)
  "Return the alist of (VAR . TYPE) that :locals in the tel-declare FORM gives."
  (let ((spec (plist-get (nthcdr 4 form) :locals)))
    (unless (proper-list-p spec) (tel--fail form ":locals needs ((VAR TYPE)...)"))
    (mapcar (lambda (e)
              (pcase e
                (`(,(and (pred symbolp) (pred identity) v) ,type)
                 (cons (bare-symbol v) (tel--parse-type type)))
                (_ (tel--fail e ":locals needs ((VAR TYPE)...)"))))
            spec)))

(defun tel--st-reads-match-p (form)
  "Return non-nil if FORM reads the match data."
  (cond ((not (consp form)) nil)
        ((eq (car form) 'quote) nil)
        ((and (symbolp (car form)) (memq (car form) tel--match-readers)) t)
        (t (let ((found nil))
             (while (and (consp form) (not found))
               (setq found (tel--st-reads-match-p (pop form))))
             found))))

(defun tel--match-clobbering-functions (forms)
  "Return the functions that the defuns of FORMS define and that may change
the match data, directly or through each other."
  (let* ((defuns (cl-loop for (_ . f) in forms
                          when (and (eq (car-safe f) 'defun) (symbolp (cadr f)))
                          collect (cons (bare-symbol (cadr f)) (cdddr f))))
         (found nil) (more t))
    (while more
      (setq more nil)
      (dolist (d defuns)
        (unless (memq (car d) found)
          (when (let ((tel--st-extra-heads found))
                  (cl-some (lambda (h) (memq h (tel--symbols-in (cdr d))))
                           (append tel--match-clobbers found)))
            (push (car d) found)
            (setq more t)))))
    found))

(defun tel--st-annotate (form locals)
  "Return FORM with the values that let binds to one of LOCALS at its type.
LOCALS is an alist of (VAR . TYPE) from :locals."
  (cond
   ((not (consp form)) form)
   ((eq (car form) 'quote) form)
   ((and (memq (car form) '(let let*)) (consp (cdr form)) (listp (cadr form)))
    `(,(car form)
      ,(mapcar (lambda (b)
                 (let* ((var (if (consp b) (car b) b))
                        (init (and (consp b) (tel--st-annotate (cadr b) locals)))
                        (type (and (symbolp var) (cdr (assq (bare-symbol var) locals)))))
                   (if (and type (not (eq (car-safe init) 'tel--the)))
                       (list var `(tel--the ,type ,init))
                     (if (consp b) (list var init) b))))
               (cadr form))
      ,@(mapcar (lambda (f) (tel--st-annotate f locals)) (cddr form))))
   (t (let (out)
        (while (consp form) (push (tel--st-annotate (pop form) locals) out))
        (nconc (nreverse out) form)))))

(defun tel--expand-statements (declare defun &optional clobbers)
  "Return (BODY . LOOPS) for the DEFUN declared by DECLARE, written again
without statements, or nil if it has none.  LOOPS are the specs of the
loops made, as :loops takes them.  CLOBBERS are the functions of the file
that may change the match data."
  (pcase-let ((`(,_ ,_ ,arglist . ,body) defun))
    (when (and (stringp (car body)) (cdr body)) (pop body))
    (while (memq (car-safe (car body)) '(declare interactive)) (pop body))
    (let ((tel--st-extra-heads
           ;; Where the match data is read, the searches and what may
           ;; change it are statements, so that their order is kept.
           (and (tel--st-reads-match-p body)
                (append tel--match-readers tel--match-clobbers clobbers))))
    (when (or (tel--statement-p body) (plist-member (nthcdr 4 declare) :locals))
      (let* ((args (and (proper-list-p (nth 2 declare)) (nth 2 declare)))
             (arg-types (mapcar (lambda (a) (cons (bare-symbol (car a)) (tel--bare (cadr a))))
                                (cl-remove-if-not #'consp args)))
             (locals (tel--st-locals declare))
             ;; Innermost first, as the bindings come.
             (scope (reverse (mapcar #'bare-symbol arglist)))
             (symbols (tel--symbols-in body))
             (tel--st (tel--make-stmts
                       :types (append locals arg-types)
                       :declared locals
                       :fixed (cl-set-difference scope (tel--st-assigned body))
                       :result (tel--bare (nth 3 declare))
                       :names (append scope (cl-set-difference symbols tel--statement-heads))
                       :fresh-lists (tel--st-fresh-lists
                                     (cons 'progn body)
                                     (cl-set-difference (delete-dups (copy-sequence symbols))
                                                        scope))
                       :where declare))
             (new (tel--st-annotate (tel--st `(progn ,@body) #'identity scope) locals))
             (user (plist-get (nthcdr 4 declare) :loops)))
        (cons new
              (mapcar (lambda (l)
                        (pcase-let ((`(,name ,vars ,_) l))
                          (let ((options (cdr (cl-find-if (lambda (s) (and (consp s)
                                                                           (eq (bare-symbol (car s)) name)))
                                                          user))))
                            `(,name ,vars ,(tel--stmts-result tel--st) ,@options))))
                      (reverse (tel--stmts-loops tel--st)))))))))

(provide 'tel-assign)
;;; tel-assign.el ends here
