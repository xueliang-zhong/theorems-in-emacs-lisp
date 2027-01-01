;;; mini-lisp.el --- A minimal Lisp interpreter, with theorems -*- lexical-binding: t; -*-

;; A tiny Lisp that only computes values: integers, booleans, pairs and
;; closures, with lexical scope and fuel so that evaluation always ends.
;; Every expression is an ordinary list, such as
;;
;;     (app (recfun "fact" "n"
;;            (if (eq (var "n") (lit 0))
;;                (lit 1)
;;              (mul (var "n")
;;                   (app (var "fact") (sub (var "n") (lit 1))))))
;;          (lit 5))
;;
;; and `mini-run` evaluates it.  The language has:
;;
;;   (lit N)              an integer
;;   (blit B)             t or nil
;;   (var X)              a variable
;;   (add A B) (sub A B) (mul A B) (neg A)
;;   (if C A B)           nil is false, every other value is true
;;   (cons A B) (car A) (cdr A)
;;   (is-nil A)           a boolean
;;   (eq A B)             numeric equality, false on other values
;;   (lam X BODY)         an anonymous closure
;;   (recfun NAME X BODY)    a closure that can call itself by NAME
;;   (app F A)            apply a closure
;;
;; Errors are values too: a failed `car`, an unbound variable, applying a
;; non-closure, or running out of fuel all return (err nil).
;;
;; The reader section below also parses ordinary parenthesized surface syntax
;; from a string, so `mini-run-string` behaves like a traditional small
;; interpreter.  For example, the demo source text
;;
;;     (app (recfun fact n
;;            (if (eq n 0) 1 (mul n (app fact (sub n 1)))))
;;          5)
;;
;; evaluates to 120.

(require 'tel)

(tel-type mexpr
  (or (lit int)
      (blit bool)
      (var string)
      (add mexpr mexpr)
      (sub mexpr mexpr)
      (mul mexpr mexpr)
      (neg mexpr)
      (if mexpr mexpr mexpr)
      (cons mexpr mexpr)
      (car mexpr)
      (cdr mexpr)
      (is-nil mexpr)
      (eq mexpr mexpr)
      (lam string mexpr)
      (recfun string string mexpr)
      (app mexpr mexpr)))

(tel-type value
  (or (num int)
      (boolean bool)
      (pair value value)
      (err bool)
      (closure string string mexpr (list (cons string value)))))

(tel-type vtag
  (member num boolean pair closure err))

(defun make-num (n)
  "Return the value for the integer N."
  (list 'num n))
(tel-declare make-num ((n int)) :returns value)

(defun make-bool (b)
  "Return the boolean value B."
  (list 'boolean b))
(tel-declare make-bool ((b bool)) :returns value)

(defun make-err ()
  "Return the error value."
  (list 'err nil))
(tel-declare make-err () :returns value)

(defun make-nil ()
  "Return nil, the empty list and the only false value."
  (list 'boolean nil))
(tel-declare make-nil () :returns value)

(defun value-tag (v)
  "Return the tag of the value V."
  (pcase v
    (`(num ,_) 'num)
    (`(boolean ,_) 'boolean)
    (`(pair ,_ ,_) 'pair)
    (`(closure ,_ ,_ ,_ ,_) 'closure)
    (`(err ,_) 'err)))
(tel-declare value-tag ((v value)) :returns vtag)

(defun value-num (v)
  "Return the integer in V, or 0 if V is not a number."
  (pcase v
    (`(num ,n) n)
    (_ 0)))
(tel-declare value-num ((v value)) :returns int)

(defun value-car (v)
  "Return the first component of the pair V, or an error."
  (pcase v
    (`(pair ,a ,_) a)
    (_ (list 'err nil))))
(tel-declare value-car ((v value)) :returns value)

(defun value-cdr (v)
  "Return the second component of the pair V, or an error."
  (pcase v
    (`(pair ,_ ,d) d)
    (_ (list 'err nil))))
(tel-declare value-cdr ((v value)) :returns value)

(defun value-is-nil (v)
  "Whether the value V is nil."
  (pcase v
    (`(boolean ,b) (not b))
    (_ nil)))
(tel-declare value-is-nil ((v value)) :returns bool)

(defun value-bool (v)
  "Return the boolean in V, or nil if V is not a boolean."
  (pcase v
    (`(boolean ,b) b)
    (_ nil)))
(tel-declare value-bool ((v value)) :returns bool)

(defun value-add (a b)
  "Return A + B on number values, or an error."
  (pcase a
    (`(num ,x)
     (pcase b
       (`(num ,y) (list 'num (+ x y)))
       (_ (list 'err nil))))
    (_ (list 'err nil))))
(tel-declare value-add ((a value) (b value)) :returns value)

(defun value-sub (a b)
  "Return A - B on number values, or an error."
  (pcase a
    (`(num ,x)
     (pcase b
       (`(num ,y) (list 'num (- x y)))
       (_ (list 'err nil))))
    (_ (list 'err nil))))
(tel-declare value-sub ((a value) (b value)) :returns value)

(defun value-mul (a b)
  "Return A * B on number values, or an error."
  (pcase a
    (`(num ,x)
     (pcase b
       (`(num ,y) (list 'num (* x y)))
       (_ (list 'err nil))))
    (_ (list 'err nil))))
(tel-declare value-mul ((a value) (b value)) :returns value)

(defun value-neg (a)
  "Return -A on a number value, or an error."
  (pcase a
    (`(num ,x) (list 'num (- x)))
    (_ (list 'err nil))))
(tel-declare value-neg ((a value)) :returns value)

(defun value-eq (a b)
  "Return whether number values A and B are equal; false otherwise."
  (pcase a
    (`(num ,x)
     (pcase b
       (`(num ,y) (list 'boolean (= x y)))
       (_ (list 'boolean nil))))
    (_ (list 'boolean nil))))
(tel-declare value-eq ((a value) (b value)) :returns value)

(defun env-lookup (x env)
  "Look up the variable X in the environment ENV, or return an error."
  (if (null env)
      (list 'err nil)
    (let ((entry (car env)))
      (if (equal (car entry) x)
          (cdr entry)
        (env-lookup x (cdr env))))))
(tel-declare env-lookup ((x string) (env (list (cons string value)))) :returns value
  :termination-by (length env))

(defun mini-eval (fuel e env)
  "Evaluate expression E in environment ENV, with at most FUEL steps."
  (if (= fuel 0)
      (list 'err nil)
    (pcase e
      (`(lit ,n) (list 'num n))
      (`(blit ,b) (list 'boolean b))
      (`(var ,x) (env-lookup x env))
      (`(add ,a ,b)
       (value-add (mini-eval (- fuel 1) a env)
                  (mini-eval (- fuel 1) b env)))
      (`(sub ,a ,b)
       (value-sub (mini-eval (- fuel 1) a env)
                  (mini-eval (- fuel 1) b env)))
      (`(mul ,a ,b)
       (value-mul (mini-eval (- fuel 1) a env)
                  (mini-eval (- fuel 1) b env)))
      (`(neg ,a)
       (value-neg (mini-eval (- fuel 1) a env)))
      (`(if ,c ,a ,b)
       (if (value-is-nil (mini-eval (- fuel 1) c env))
           (mini-eval (- fuel 1) b env)
         (mini-eval (- fuel 1) a env)))
      (`(cons ,a ,b)
       (list 'pair (mini-eval (- fuel 1) a env)
             (mini-eval (- fuel 1) b env)))
      (`(car ,a)
       (value-car (mini-eval (- fuel 1) a env)))
      (`(cdr ,a)
       (value-cdr (mini-eval (- fuel 1) a env)))
      (`(is-nil ,a)
       (list 'boolean (value-is-nil (mini-eval (- fuel 1) a env))))
      (`(eq ,a ,b)
       (value-eq (mini-eval (- fuel 1) a env)
                 (mini-eval (- fuel 1) b env)))
      (`(lam ,arg ,body)
       (list 'closure "" arg body env))
      (`(recfun ,name ,arg ,body)
       (list 'closure name arg body env))
      (`(app ,f ,a)
       (let ((fv (mini-eval (- fuel 1) f env))
             (av (mini-eval (- fuel 1) a env)))
         (pcase fv
           (`(closure ,name ,arg ,body ,cenv)
            (if (string-empty-p name)
                (mini-eval (- fuel 1) body (cons (cons arg av) cenv))
              (mini-eval (- fuel 1) body
                         (cons (cons arg av)
                               (cons (cons name (list 'closure name arg body cenv))
                                     cenv)))))
           (_ (list 'err nil)))))
      (_ (list 'err nil)))))
(tel-declare mini-eval ((fuel nat) (e mexpr) (env (list (cons string value)))) :returns value
  :termination-by fuel)

(defun mini-run (e)
  "Evaluate expression E in the empty environment with fuel 200."
  (mini-eval 200 e nil))
(tel-declare mini-run ((e mexpr)) :returns value)

(defun fact-expr ()
  "Return the expression for factorial, a recursive function."
  (list 'recfun "fact" "n"
        (list 'if (list 'eq (list 'var "n") (list 'lit 0))
              (list 'lit 1)
              (list 'mul (list 'var "n")
                    (list 'app (list 'var "fact")
                          (list 'sub (list 'var "n") (list 'lit 1)))))))
(tel-declare fact-expr () :returns mexpr)

(defun sum-expr ()
  "Return the expression for triangular sum 0 + ... + n."
  (list 'recfun "sum" "n"
        (list 'if (list 'eq (list 'var "n") (list 'lit 0))
              (list 'lit 0)
              (list 'add (list 'var "n")
                    (list 'app (list 'var "sum")
                          (list 'sub (list 'var "n") (list 'lit 1)))))))
(tel-declare sum-expr () :returns mexpr)

(defun length-expr ()
  "Return a mini-Lisp function that returns the length of a list."
  (list 'recfun "len" "xs"
        (list 'if (list 'is-nil (list 'var "xs"))
              (list 'lit 0)
              (list 'add (list 'lit 1)
                    (list 'app (list 'var "len") (list 'cdr (list 'var "xs")))))))
(tel-declare length-expr () :returns mexpr)



;;;; Theorems about the value helpers

(tel-theorem value-add-numbers ((a int) (b int))
  :prop (= (value-num (value-add (make-num a) (make-num b))) (+ a b))
  :by (grind value-add value-num make-num))

(tel-theorem value-add-error ((a int) (b int))
  :prop (equal (value-tag (value-add (make-num a) (make-num b))) 'num)
  :by (grind value-add value-tag make-num))

(tel-theorem value-tag-err ()
  :prop (equal (value-tag (make-err)) 'err)
  :by (decide))

(tel-theorem value-tag-nil ()
  :prop (equal (value-tag (make-nil)) 'boolean)
  :by (decide))

(tel-theorem value-is-nil-of-nil ()
  :prop (= (if (value-is-nil (make-nil)) 1 0) 1)
  :by (decide))

(tel-theorem value-is-nil-of-num ((n int))
  :prop (= (if (value-is-nil (make-num n)) 1 0) 0)
  :by (grind value-is-nil make-num))

(tel-theorem value-sub-numbers ((a int) (b int))
  :prop (= (value-num (value-sub (make-num a) (make-num b))) (- a b))
  :by (grind value-sub value-num make-num))

(tel-theorem value-mul-numbers ((a int) (b int))
  :prop (= (value-num (value-mul (make-num a) (make-num b))) (* a b))
  :by (grind value-mul value-num make-num))

(tel-theorem value-neg-number ((a int))
  :prop (= (value-num (value-neg (make-num a))) (- a))
  :by (grind value-neg value-num make-num))

(tel-theorem value-car-pair ((a int) (b int))
  :prop (= (value-num (value-car (list 'pair (make-num a) (make-num b)))) a)
  :by (grind value-car value-num make-num))

(tel-theorem value-add-mixed ((a int))
  :prop (equal (value-tag (value-add (make-num a) (make-nil))) 'err)
  :by (grind value-add value-tag make-num make-nil))

;;;; Theorems about concrete mini-Lisp programs

(tel-theorem run-literal ()
  :prop (= (value-num (mini-run (list 'lit 42))) 42)
  :by (decide))

(tel-theorem run-negative-literal ()
  :prop (= (value-num (mini-run (list 'lit -7))) -7)
  :by (decide))

(tel-theorem run-add ()
  :prop (= (value-num (mini-run
                       (list 'add (list 'lit 2) (list 'lit 3))))
           5)
  :by (decide))

(tel-theorem run-nested-arithmetic ()
  :prop (= (value-num (mini-run
                       (list 'add
                             (list 'mul (list 'lit 2) (list 'lit 3))
                             (list 'neg (list 'lit 4)))))
           2)
  :by (decide))

(tel-theorem run-sub-mul ()
  :prop (= (value-num (mini-run
                       (list 'sub
                             (list 'mul (list 'lit 6) (list 'lit 7))
                             (list 'lit 2))))
           40)
  :by (decide))

(tel-theorem run-if-true ()
  :prop (= (value-num (mini-run
                       (list 'if (list 'lit 0)
                             (list 'lit 1)
                             (list 'lit 2))))
           1)
  :by (decide))

(tel-theorem run-if-nil ()
  :prop (= (value-num (mini-run
                       (list 'if (list 'blit nil)
                             (list 'lit 1)
                             (list 'lit 2))))
           2)
  :by (decide))

(tel-theorem run-if-boolean-true ()
  :prop (= (value-num (mini-run
                       (list 'if (list 'blit t)
                             (list 'lit 1)
                             (list 'lit 2))))
           1)
  :by (decide))

(tel-theorem run-cons-car ()
  :prop (= (value-num (mini-run (list 'car (list 'cons (list 'lit 9) (list 'lit 8)))))
           9)
  :by (decide))

(tel-theorem run-cons-cdr ()
  :prop (= (value-num (mini-run (list 'cdr (list 'cons (list 'lit 9) (list 'lit 8)))))
           8)
  :by (decide))

(tel-theorem run-is-nil ()
  :prop (= (if (value-bool (mini-run (list 'is-nil (list 'blit nil)))) 1 0) 1)
  :by (decide))

(tel-theorem run-is-not-nil ()
  :prop (= (if (value-bool (mini-run (list 'is-nil (list 'lit 0)))) 1 0) 0)
  :by (decide))

(tel-theorem run-num-eq-true ()
  :prop (= (if (value-bool (mini-run (list 'eq (list 'lit 3) (list 'lit 3)))) 1 0) 1)
  :by (decide))

(tel-theorem run-num-eq-false ()
  :prop (= (if (value-bool (mini-run (list 'eq (list 'lit 3) (list 'lit 4)))) 1 0) 0)
  :by (decide))

(tel-theorem run-lam-identity ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'lam "x" (list 'var "x"))
                             (list 'lit 17))))
           17)
  :by (decide))

(tel-theorem run-lam-constant ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'lam "x" (list 'lit 5))
                             (list 'lit 99))))
           5)
  :by (decide))

(tel-theorem run-lam-adds-one ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'lam "x"
                                   (list 'add (list 'var "x") (list 'lit 1)))
                             (list 'lit 41))))
           42)
  :by (decide))

(tel-theorem run-shadowing ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'lam "x"
                                   (list 'app
                                         (list 'lam "x" (list 'var "x"))
                                         (list 'lit 2)))
                             (list 'lit 1))))
           2)
  :by (decide))

(tel-theorem run-lexical-scope ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'app
                                   (list 'lam "x"
                                         (list 'lam "y"
                                               (list 'add (list 'var "x")
                                                     (list 'var "y"))))
                                   (list 'lit 3))
                             (list 'lit 4))))
           7)
  :by (decide))

(tel-theorem run-factorial-0 ()
  :prop (= (value-num (mini-run (list 'app (fact-expr) (list 'lit 0)))) 1)
  :by (decide))

(tel-theorem run-factorial-5 ()
  :prop (= (value-num (mini-run (list 'app (fact-expr) (list 'lit 5)))) 120)
  :by (decide))

(tel-theorem run-factorial-6 ()
  :prop (= (value-num (mini-run (list 'app (fact-expr) (list 'lit 6)))) 720)
  :by (decide))

(tel-theorem run-sum-10 ()
  :prop (= (value-num (mini-run (list 'app (sum-expr) (list 'lit 10)))) 55)
  :by (decide))

(tel-theorem run-sum-20 ()
  :prop (= (value-num (mini-run (list 'app (sum-expr) (list 'lit 20)))) 210)
  :by (decide))

(tel-theorem run-length-3 ()
  :prop (= (value-num (mini-run
                       (list 'app (length-expr)
                             (list 'cons (list 'lit 1)
                                   (list 'cons (list 'lit 2)
                                         (list 'cons (list 'lit 3)
                                               (list 'blit nil)))))))
           3)
  :by (decide))

(tel-theorem run-length-empty ()
  :prop (= (value-num (mini-run
                       (list 'app (length-expr) (list 'blit nil))))
           0)
  :by (decide))

(tel-theorem run-recursive-fib ()
  :prop (= (value-num (mini-run
                       (list 'app
                             (list 'recfun "fib" "n"
                                   (list 'if (list 'eq (list 'var "n") (list 'lit 0))
                                         (list 'lit 0)
                                         (list 'if (list 'eq (list 'var "n")
                                                          (list 'lit 1))
                                               (list 'lit 1)
                                               (list 'add
                                                     (list 'app (list 'var "fib")
                                                           (list 'sub (list 'var "n")
                                                                 (list 'lit 1)))
                                                     (list 'app (list 'var "fib")
                                                           (list 'sub (list 'var "n")
                                                                 (list 'lit 2)))))))
                             (list 'lit 10))))
           55)
  :by (decide))

;;;; Error and fuel theorems

(tel-theorem run-unbound-variable ()
  :prop (equal (value-tag (mini-run (list 'var "x"))) 'err)
  :by (decide))

(tel-theorem run-car-of-number ()
  :prop (equal (value-tag (mini-run (list 'car (list 'lit 1)))) 'err)
  :by (decide))

(tel-theorem run-cdr-of-nil ()
  :prop (equal (value-tag (mini-run (list 'cdr (list 'blit nil)))) 'err)
  :by (decide))

(tel-theorem run-apply-non-closure ()
  :prop (equal (value-tag (mini-run
                           (list 'app (list 'lit 1) (list 'lit 2))))
                'err)
  :by (decide))

(tel-theorem run-division-not-evaluated ()
  :prop (equal (value-tag (mini-run
                           (list 'add (list 'lit 1)
                                 (list 'car (list 'lit 2)))))
                'err)
  :by (decide))

(tel-theorem run-no-fuel ()
  :prop (equal (value-tag (mini-eval 0 (list 'lit 1) nil)) 'err)
  :by (decide))

(tel-theorem run-one-step ()
  :prop (= (value-num (mini-eval 1 (list 'lit 1) nil)) 1)
  :by (decide))

(tel-theorem run-out-of-fuel ()
  :prop (equal (value-tag (mini-eval 1 (list 'add (list 'lit 1) (list 'lit 2)) nil))
               'err)
  :by (decide))

;;;; General theorems, for every input

(tel-theorem eval-any-literal ((n int))
  :prop (= (value-num (mini-eval 1 (list 'lit n) nil)) n)
  :by (simp mini-eval value-num))

(tel-theorem eval-any-bool ((b bool))
  :prop (equal (value-tag (mini-eval 1 (list 'blit b) nil)) 'boolean)
  :by (simp mini-eval value-tag))

(tel-theorem eval-add-literals ((a int) (b int))
  :prop (= (value-num (mini-eval 3
                                  (list 'add (list 'lit a) (list 'lit b))
                                  nil))
           (+ a b))
  :by (simp mini-eval value-add value-num))

(tel-theorem eval-sub-literals ((a int) (b int))
  :prop (= (value-num (mini-eval 3
                                  (list 'sub (list 'lit a) (list 'lit b))
                                  nil))
           (- a b))
  :by (simp mini-eval value-sub value-num))

(tel-theorem eval-mul-literals ((a int) (b int))
  :prop (= (value-num (mini-eval 3
                                  (list 'mul (list 'lit a) (list 'lit b))
                                  nil))
           (* a b))
  :by (simp mini-eval value-mul value-num))

(tel-theorem eval-neg-literal ((a int))
  :prop (= (value-num (mini-eval 2 (list 'neg (list 'lit a)) nil)) (- a))
  :by (simp mini-eval value-neg value-num))

(tel-theorem eval-if-nonzero ((n int))
  :prop (implies (/= n 0) :then
          (= (value-num (mini-eval 3
                                   (list 'if (list 'lit n)
                                         (list 'lit 1) (list 'lit 2))
                                   nil))
             1))
  :by ((intro h) (simp mini-eval value-is-nil value-num)))

(tel-theorem eval-if-nil ()
  :prop (= (value-num (mini-eval 3
                                 (list 'if (list 'blit nil)
                                       (list 'lit 1) (list 'lit 2))
                                 nil))
           2)
  :by (decide))

(tel-theorem eval-lam-identity ((n int))
  :prop (= (value-num (mini-eval 4
                                 (list 'app
                                       (list 'lam "x" (list 'var "x"))
                                       (list 'lit n))
                                 nil))
           n)
  :by (simp mini-eval env-lookup value-num))

(tel-theorem eval-cons-pair ((a int) (b int))
  :prop (= (value-num (mini-eval 3
                                 (list 'car
                                       (list 'cons (list 'lit a) (list 'lit b)))
                                 nil))
           a)
  :by (simp mini-eval value-car value-num))

(tel-theorem eval-unbound-is-error ((x string))
  :prop (equal (value-tag (mini-eval 1 (list 'var x) nil)) 'err)
  :by (simp mini-eval env-lookup value-tag))

(tel-theorem eval-zero-fuel-is-error ((e mexpr) (env (list (cons string value))))
  :prop (equal (value-tag (mini-eval 0 e env)) 'err)
  :by ((unfold mini-eval) (simp value-tag)))

(tel-theorem eval-error-absorbs-add ((a mexpr) (b mexpr)
                                    (env (list (cons string value))))
  :prop (equal (value-tag (value-add (make-err) (mini-eval 1 b env))) 'err)
  :by (simp value-add value-tag make-err))

;;;; A reader for surface-syntax mini-Lisp strings

(tel-type sexpr
  (or (snum int)
      (ssym string)
      (slist (list sexpr))))

(defun mini-space-char-p (c)
  "Return t when C is a whitespace character code."
  (or (= c 32) (= c 9) (= c 10) (= c 13)))
(tel-declare mini-space-char-p ((c nat)) :returns bool)

(defun mini-token-char-p (c)
  "Return t when C may appear in a number or symbol token."
  (or (and (<= 48 c) (<= c 57))
      (and (<= 65 c) (<= c 90))
      (and (<= 97 c) (<= c 122))
      (= c 95) (= c 45) (= c 63)))
(tel-declare mini-token-char-p ((c nat)) :returns bool)

(defun mini-skip-space (cs)
  "Drop leading whitespace characters from the character list CS."
  (if (null cs)
      nil
    (if (mini-space-char-p (car cs))
        (mini-skip-space (cdr cs))
      cs)))
(tel-declare mini-skip-space ((cs (list nat))) :returns (list nat)
  :termination-by (length cs))

(defun mini-take-token (cs acc)
  "Take a token from CS, accumulating its characters reversed in ACC."
  (if (null cs)
      (cons (reverse acc) nil)
    (if (mini-token-char-p (car cs))
        (mini-take-token (cdr cs) (cons (car cs) acc))
      (cons (reverse acc) cs))))
(tel-declare mini-take-token ((cs (list nat)) (acc (list nat)))
  :returns (cons (list nat) (list nat))
  :termination-by (length cs))

(defun mini-char-string (c)
  "Return the one-character token string for character code C."
  (cond ((= c 48) "0")
       ((= c 49) "1")
       ((= c 50) "2")
       ((= c 51) "3")
       ((= c 52) "4")
       ((= c 53) "5")
       ((= c 54) "6")
       ((= c 55) "7")
       ((= c 56) "8")
       ((= c 57) "9")
       ((= c 65) "A")
       ((= c 66) "B")
       ((= c 67) "C")
       ((= c 68) "D")
       ((= c 69) "E")
       ((= c 70) "F")
       ((= c 71) "G")
       ((= c 72) "H")
       ((= c 73) "I")
       ((= c 74) "J")
       ((= c 75) "K")
       ((= c 76) "L")
       ((= c 77) "M")
       ((= c 78) "N")
       ((= c 79) "O")
       ((= c 80) "P")
       ((= c 81) "Q")
       ((= c 82) "R")
       ((= c 83) "S")
       ((= c 84) "T")
       ((= c 85) "U")
       ((= c 86) "V")
       ((= c 87) "W")
       ((= c 88) "X")
       ((= c 89) "Y")
       ((= c 90) "Z")
       ((= c 97) "a")
       ((= c 98) "b")
       ((= c 99) "c")
       ((= c 100) "d")
       ((= c 101) "e")
       ((= c 102) "f")
       ((= c 103) "g")
       ((= c 104) "h")
       ((= c 105) "i")
       ((= c 106) "j")
       ((= c 107) "k")
       ((= c 108) "l")
       ((= c 109) "m")
       ((= c 110) "n")
       ((= c 111) "o")
       ((= c 112) "p")
       ((= c 113) "q")
       ((= c 114) "r")
       ((= c 115) "s")
       ((= c 116) "t")
       ((= c 117) "u")
       ((= c 118) "v")
       ((= c 119) "w")
       ((= c 120) "x")
       ((= c 121) "y")
       ((= c 122) "z")
       ((= c 95) "_")
       ((= c 45) "-")
       ((= c 63) "?")
      (t "")))
(tel-declare mini-char-string ((c nat)) :returns string)

(defun mini-chars->string (cs)
  "Return the string whose character codes are CS."
  (if (null cs)
      ""
    (concat (mini-char-string (car cs)) (mini-chars->string (cdr cs)))))
(tel-declare mini-chars->string ((cs (list nat))) :returns string
  :termination-by (length cs))

(defun mini-digit-value (c)
  "Return the decimal digit value of char code C, or zero."
  (if (and (<= 48 c) (<= c 57))
      (- c 48)
    0))
(tel-declare mini-digit-value ((c nat)) :returns nat)

(defun mini-parse-u-rev (cs)
  "Parse the decimal value of reversed digit characters CS."
  (if (null cs)
      0
    (+ (mini-digit-value (car cs))
       (* 10 (mini-parse-u-rev (cdr cs))))))
(tel-declare mini-parse-u-rev ((cs (list nat))) :returns int
  :termination-by (length cs))

(defun mini-parse-int-token (cs)
  "Parse the integer token CS, allowing a leading minus sign."
  (if (null cs)
      0
    (if (= (car cs) 45)
        (- (mini-parse-u-rev (reverse (cdr cs))))
      (mini-parse-u-rev (reverse cs)))))
(tel-declare mini-parse-int-token ((cs (list nat))) :returns int)

(defun mini-numeric-token-p (cs)
  "Return t when CS begins with a digit or a minus sign."
  (if (null cs)
      nil
    (let ((c (car cs)))
      (or (and (<= 48 c) (<= c 57))
          (= c 45)))))
(tel-declare mini-numeric-token-p ((cs (list nat))) :returns bool)

(defun mini-token-sexpr (cs)
  "Return the sexpr for token characters CS."
  (if (mini-numeric-token-p cs)
      (list 'snum (mini-parse-int-token cs))
    (list 'ssym (mini-chars->string cs))))
(tel-declare mini-token-sexpr ((cs (list nat))) :returns sexpr)

(defun mini-parse-expr (cs fuel)
  "Parse one sexpr from CS with at most FUEL steps."
  (if (= fuel 0)
      nil
    (let ((cs (mini-skip-space cs)))
      (if (null cs)
          nil
        (let ((c (car cs)))
          (cond
           ((= c 40)
            (mini-parse-list (cdr cs) (- fuel 1) nil))
           ((= c 41) nil)
           (t
            (let ((taken (mini-take-token cs nil)))
              (if (null (car taken))
                  nil
                (cons (mini-token-sexpr (car taken)) (cdr taken)))))))))))
(tel-declare mini-parse-expr ((cs (list nat)) (fuel nat))
  :returns (or null (cons sexpr (list nat)))
  :termination-by fuel)

(defun mini-parse-list (cs fuel acc)
  "Parse list items from CS until a closing parenthesis."
  (if (= fuel 0)
      nil
    (let ((cs (mini-skip-space cs)))
      (if (null cs)
          nil
        (if (= (car cs) 41)
            (cons (list 'slist (reverse acc)) (cdr cs))
          (let ((r (mini-parse-expr cs (- fuel 1))))
            (if (null r)
                nil
              (mini-parse-list (cdr r) (- fuel 1) (cons (car r) acc)))))))))
(tel-declare mini-parse-list ((cs (list nat)) (fuel nat) (acc (list sexpr)))
  :returns (or null (cons sexpr (list nat)))
  :termination-by fuel)

(defun mini-convert-binary (op a b fuel)
  "Convert binary form OP with operands A, B into an expression."
  (if (= fuel 0)
      nil
    (let ((ea (mini-sexpr-to-expr a (- fuel 1))))
    (if (null ea)
        nil
      (let ((eb (mini-sexpr-to-expr b (- fuel 1))))
        (if (null eb)
            nil
          (cond
           ((string= op "add") (list 'add ea eb))
           ((string= op "sub") (list 'sub ea eb))
           ((string= op "mul") (list 'mul ea eb))
           ((string= op "cons") (list 'cons ea eb))
           ((string= op "eq") (list 'eq ea eb))
           ((string= op "app") (list 'app ea eb))
           (t nil))))))))
(tel-declare mini-convert-binary
  ((op string) (a sexpr) (b sexpr) (fuel nat))
  :returns (or null mexpr) :termination-by fuel)

(defun mini-convert-unary (op a fuel)
  "Convert unary form OP with operand A into an expression."
  (if (= fuel 0)
      nil
    (let ((ea (mini-sexpr-to-expr a (- fuel 1))))
    (if (null ea)
        nil
      (cond
       ((string= op "neg") (list 'neg ea))
       ((string= op "car") (list 'car ea))
       ((string= op "cdr") (list 'cdr ea))
       ((string= op "is-nil") (list 'is-nil ea))
       (t nil))))))
(tel-declare mini-convert-unary
  ((op string) (a sexpr) (fuel nat))
  :returns (or null mexpr) :termination-by fuel)

(defun mini-convert-if (a b c fuel)
  "Convert an if form with operands A, B, C into an expression."
  (if (= fuel 0)
      nil
    (let ((ea (mini-sexpr-to-expr a (- fuel 1))))
    (if (null ea)
        nil
      (let ((eb (mini-sexpr-to-expr b (- fuel 1))))
        (if (null eb)
            nil
          (let ((ec (mini-sexpr-to-expr c (- fuel 1))))
            (if (null ec)
                nil
              (list 'if ea eb ec)))))))))
(tel-declare mini-convert-if
  ((a sexpr) (b sexpr) (c sexpr) (fuel nat))
  :returns (or null mexpr) :termination-by fuel)

(defun mini-form-to-expr (items fuel)
  "Convert a parenthesized surface form ITEMS into an expression."
  (if (= fuel 0)
      nil
    (pcase items
      (`((ssym ,op) ,a ,b)
       (cond
        ((string= op "lam")
         (pcase a
           (`(ssym ,name)
            (let ((eb (mini-sexpr-to-expr b (- fuel 1))))
              (if (null eb) nil (list 'lam name eb))))
           (_ nil)))
        (t (mini-convert-binary op a b (- fuel 1)))))
      (`((ssym ,op) ,a)
       (mini-convert-unary op a (- fuel 1)))
      (`((ssym ,op) ,a ,b ,c)
       (cond
        ((string= op "if") (mini-convert-if a b c (- fuel 1)))
        ((string= op "recfun")
         (pcase a
           (`(ssym ,name)
            (pcase b
              (`(ssym ,param)
               (let ((eb (mini-sexpr-to-expr c (- fuel 1))))
                 (if (null eb) nil (list 'recfun name param eb))))
              (_ nil)))
           (_ nil)))
        (t nil)))
      (_ nil))))
(tel-declare mini-form-to-expr ((items (list sexpr)) (fuel nat))
  :returns (or null mexpr) :termination-by fuel)

(defun mini-sexpr-to-expr (sx fuel)
  "Convert the parsed sexpr SX into a mini-Lisp expression."
  (if (= fuel 0)
      nil
    (pcase sx
      (`(snum ,n) (list 'lit n))
      (`(ssym ,x)
       (cond ((string= x "nil") (list 'blit nil))
             ((string= x "t") (list 'blit t))
             (t (list 'var x))))
      (`(slist ,items) (mini-form-to-expr items (- fuel 1))))))
(tel-declare mini-sexpr-to-expr ((sx sexpr) (fuel nat))
  :returns (or null mexpr) :termination-by fuel)

(defun mini-read-string (s)
  "Read one surface-syntax mini-Lisp expression from S, or nil on error."
  (let* ((cs (string-to-list s))
         (fuel (* 10 (+ 1 (length cs)))))
    (let ((r (mini-parse-expr cs fuel)))
      (if (null r)
          nil
        (if (null (mini-skip-space (cdr r)))
            (mini-sexpr-to-expr (car r) fuel)
          nil)))))
(tel-declare mini-read-string ((s string)) :returns (or null mexpr))

(defun mini-run-string (s)
  "Read and evaluate the surface-syntax mini-Lisp program S."
  (pcase (mini-read-string s)
    ('nil (make-err))
    (e (mini-run e))))
(tel-declare mini-run-string ((s string)) :returns value)

(defun mini-demo-source ()
  "Return the higher-order factorial-map-sum demo as source text."
  "(app (recfun sum xs (if (is-nil xs) 0 (add (car xs) (app sum (cdr xs))))) (app (app (recfun map f (lam xs (if (is-nil xs) nil (cons (app f (car xs)) (app (app map f) (cdr xs)))))) (recfun fact n (if (eq n 0) 1 (mul n (app fact (sub n 1)))))) (cons 1 (cons 2 (cons 3 (cons 4 (cons 5 nil)))))))")
(tel-declare mini-demo-source () :returns string)

(tel-theorem run-string-map-factorials-sum ()
  :prop (= (value-num (mini-run-string (mini-demo-source))) 153)
  :by (decide))

(tel-theorem run-string-parse-error ()
  :prop (equal (value-tag (mini-run-string "(add 1")) 'err)
  :by (decide))

(tel-theorem run-string-simple ()
  :prop (= (value-num (mini-run-string "(add 2 3)")) 5)
  :by (decide))

;;; mini-lisp.el ends here
