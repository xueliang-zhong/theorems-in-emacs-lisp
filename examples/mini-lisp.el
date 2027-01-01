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

(defun int-list-expr (xs)
  "Return a mini-Lisp expression for the list of integers XS."
  (if (null xs)
      (list 'blit nil)
    (list 'cons (list 'lit (car xs)) (int-list-expr (cdr xs)))))
(tel-declare int-list-expr ((xs (list int))) :returns mexpr
  :termination-by (length xs))

(defun map-expr ()
  "Return a curried higher-order map closure expression."
  (list 'recfun "map" "f"
        (list 'lam "xs"
              (list 'if (list 'is-nil (list 'var "xs"))
                    (list 'blit nil)
                    (list 'cons
                          (list 'app (list 'var "f")
                                (list 'car (list 'var "xs")))
                          (list 'app
                                (list 'app (list 'var "map") (list 'var "f"))
                                (list 'cdr (list 'var "xs"))))))))
(tel-declare map-expr () :returns mexpr)

(defun map-factorials-sum-expr ()
  "Return a demo program: sum of n! for n in (1 2 3 4 5), using map.
It passes the recursive factorial closure as a first-class value to a
curried higher-order map, then sums the resulting list with another
recursive closure."
  (list 'app
        (list 'recfun "sum" "xs"
              (list 'if (list 'is-nil (list 'var "xs"))
                    (list 'lit 0)
                    (list 'add (list 'car (list 'var "xs"))
                          (list 'app (list 'var "sum")
                                (list 'cdr (list 'var "xs"))))))
        (list 'app
              (list 'app (map-expr) (fact-expr))
              (int-list-expr '(1 2 3 4 5)))))
(tel-declare map-factorials-sum-expr () :returns mexpr)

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

(tel-theorem run-map-factorials-sum ()
  :prop (= (value-num (mini-run (map-factorials-sum-expr))) 153)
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

;;; mini-lisp.el ends here
