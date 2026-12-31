;;; compiler-constant-folding.el --- Constant folding and algebraic simplification -*- lexical-binding: t; -*-

;; A classic compiler pass folds constant subexpressions at compile time
;; and applies algebraic identities such as x + 0 = x and x * 1 = x.
;; Here the pass works on a small expression AST, and expr-fold-correct
;; proves that folding never changes the value of an expression.

(require 'tel)

(tel-type aexpr (or (lit int) (add aexpr aexpr) (mul aexpr aexpr) (neg aexpr)))

(defun expr-eval (e)
  "Return the value of the arithmetic expression E."
  (pcase e
    (`(lit ,n) n)
    (`(add ,a ,b) (+ (expr-eval a) (expr-eval b)))
    (`(mul ,a ,b) (* (expr-eval a) (expr-eval b)))
    (`(neg ,a) (- (expr-eval a)))))
(tel-declare expr-eval ((e aexpr)) :returns int)

(defun fold-neg (a)
  "Fold negation of the already folded expression A."
  (pcase a
    (`(lit ,n) (list 'lit (- n)))
    (`(neg ,x) x)
    (_ (list 'neg a))))
(tel-declare fold-neg ((a aexpr)) :returns aexpr)

(defun fold-add (a b)
  "Fold the addition of the already folded expressions A and B."
  (pcase a
    (`(lit ,x)
     (pcase b
       (`(lit ,y) (list 'lit (+ x y)))
       (_ (if (= x 0) b (list 'add a b)))))
    (_
     (pcase b
       (`(lit ,y) (if (= y 0) a (list 'add a b)))
       (_ (list 'add a b))))))
(tel-declare fold-add ((a aexpr) (b aexpr)) :returns aexpr)

(defun fold-mul (a b)
  "Fold the multiplication of the already folded expressions A and B."
  (pcase a
    (`(lit ,x)
     (pcase b
       (`(lit ,y) (list 'lit (* x y)))
       (_ (cond ((= x 0) (list 'lit 0))
                ((= x 1) b)
                (t (list 'mul a b))))))
    (_
     (pcase b
       (`(lit ,y)
        (cond ((= y 0) (list 'lit 0))
              ((= y 1) a)
              (t (list 'mul a b))))
       (_ (list 'mul a b))))))
(tel-declare fold-mul ((a aexpr) (b aexpr)) :returns aexpr)

(defun expr-fold (e)
  "Return the constant-folded expression E."
  (pcase e
    (`(lit ,n) e)
    (`(neg ,a) (fold-neg (expr-fold a)))
    (`(add ,a ,b) (fold-add (expr-fold a) (expr-fold b)))
    (`(mul ,a ,b) (fold-mul (expr-fold a) (expr-fold b)))))
(tel-declare expr-fold ((e aexpr)) :returns aexpr)

(tel-theorem fold-neg-correct ((a aexpr))
  :prop (= (expr-eval (fold-neg a)) (- (expr-eval a)))
  :by ((cases a
         ((lit n) (grind fold-neg expr-eval))
         ((neg x) (grind fold-neg expr-eval))
         ((add x y) (grind fold-neg expr-eval))
         ((mul x y) (grind fold-neg expr-eval)))))

(tel-theorem fold-add-correct ((a aexpr) (b aexpr))
  :prop (= (expr-eval (fold-add a b))
           (+ (expr-eval a) (expr-eval b)))
  :by ((cases a
         ((lit x)
          (cases b
            ((lit y) (grind fold-add expr-eval))
            ((add u v) (grind fold-add expr-eval))
            ((mul u v) (grind fold-add expr-eval))
            ((neg u) (grind fold-add expr-eval))))
         ((add u v)
          (cases b
            ((lit y) (grind fold-add expr-eval))
            ((add x z) (grind fold-add expr-eval))
            ((mul x z) (grind fold-add expr-eval))
            ((neg x) (grind fold-add expr-eval))))
         ((mul u v)
          (cases b
            ((lit y) (grind fold-add expr-eval))
            ((add x z) (grind fold-add expr-eval))
            ((mul x z) (grind fold-add expr-eval))
            ((neg x) (grind fold-add expr-eval))))
         ((neg u)
          (cases b
            ((lit y) (grind fold-add expr-eval))
            ((add x z) (grind fold-add expr-eval))
            ((mul x z) (grind fold-add expr-eval))
            ((neg x) (grind fold-add expr-eval)))))))

(tel-theorem fold-mul-correct ((a aexpr) (b aexpr))
  :prop (= (expr-eval (fold-mul a b))
           (* (expr-eval a) (expr-eval b)))
  :by ((cases a
         ((lit x)
          (cases b
            ((lit y) (grind fold-mul expr-eval))
            ((add u v) (grind fold-mul expr-eval))
            ((mul u v) (grind fold-mul expr-eval))
            ((neg u) (grind fold-mul expr-eval))))
         ((add u v)
          (cases b
            ((lit y) (grind fold-mul expr-eval))
            ((add x z) (grind fold-mul expr-eval))
            ((mul x z) (grind fold-mul expr-eval))
            ((neg x) (grind fold-mul expr-eval))))
         ((mul u v)
          (cases b
            ((lit y) (grind fold-mul expr-eval))
            ((add x z) (grind fold-mul expr-eval))
            ((mul x z) (grind fold-mul expr-eval))
            ((neg x) (grind fold-mul expr-eval))))
         ((neg u)
          (cases b
            ((lit y) (grind fold-mul expr-eval))
            ((add x z) (grind fold-mul expr-eval))
            ((mul x z) (grind fold-mul expr-eval))
            ((neg x) (grind fold-mul expr-eval)))))))

(tel-theorem expr-fold-correct ((e aexpr))
  :prop (= (expr-eval (expr-fold e)) (expr-eval e))
  :by (induction e
        ((lit n) (simp expr-fold))
        ((neg a ih)
         (simp expr-fold)
         (rw fold-neg-correct)
         (rw ih)
         (rw expr-eval))
        ((add a b iha ihb)
         (simp expr-fold)
         (rw fold-add-correct)
         (rw iha)
         (rw ihb)
         (rw expr-eval))
        ((mul a b iha ihb)
         (simp expr-fold)
         (rw fold-mul-correct)
         (rw iha)
         (rw ihb)
         (rw expr-eval))))

(tel-theorem expr-fold-example ()
  :prop (= (expr-eval (expr-fold '(add (mul (lit 2) (lit 3))
                                       (mul (lit 1) (lit 4)))))
           10)
  :by (decide))

;;; compiler-constant-folding.el ends here
