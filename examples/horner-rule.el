;;; horner-rule.el --- TAOCP Vol. 2, 4.6.4: Horner's rule -*- lexical-binding: t; -*-

;; D. E. Knuth, The Art of Computer Programming, Vol. 2, Section 4.6.4
;; (Evaluation of Polynomials), Horner's rule:
;;
;;   a_n x^n + a_{n-1} x^(n-1) + ... + a_0
;;   = (((a_n x + a_{n-1}) x + ... ) x + a_0).
;;
;; `horner-acc' is the left-to-right accumulator loop for high-to-low
;; coefficient lists; `poly-eval' is the direct sum of coefficient times
;; power of x.  `horner-correct' proves the two agree for all coefficients
;; and all x.  The concrete check evaluates 2x^2 + 3x + 4 at x = 10 = 234.

(require 'tel)


(defun power (x n)
  (if (= n 0) 1 (* x (power x (- n 1)))))
(tel-declare power ((x nat) (n nat)) :returns nat :termination-by n)

(defun horner-acc (coeffs x acc)
  (if (null coeffs)
      acc
    (horner-acc (cdr coeffs) x (+ (* acc x) (car coeffs)))))
(tel-declare horner-acc ((coeffs (list nat)) (x nat) (acc nat)) :returns nat
  :termination-by (length coeffs))

(defun horner (coeffs x)
  (if (null coeffs) 0 (horner-acc coeffs x 0)))
(tel-declare horner ((coeffs (list nat)) (x nat)) :returns nat)

(defun poly-eval (coeffs x)
  (if (null coeffs)
      0
    (+ (* (car coeffs) (power x (length (cdr coeffs))))
       (poly-eval (cdr coeffs) x))))
(tel-declare poly-eval ((coeffs (list nat)) (x nat)) :returns nat
  :termination-by (length coeffs))

(tel-theorem power-succ ((x nat) (n nat))
  :prop (= (power x (+ n 1)) (* x (power x n)))
  :by ((rw (power x (+ n 1)))
       (have ne (not (= (+ n 1) 0)) :by (omega))
       (simp ne)))

(tel-theorem horner-acc-spec ((coeffs (list nat)) (x nat) (acc nat))
  :prop (= (horner-acc coeffs x acc)
           (+ (* acc (power x (length coeffs))) (poly-eval coeffs x)))
  :by ((induction coeffs :generalizing (acc)
         (nil (simp horner-acc poly-eval power))
         ((cons a rest ih)
          (rw (horner-acc (cons a rest) x acc))
          (simp)
          (have ih2 :from (ih (+ (* acc x) a)))
          (rw ih2)
          (rw (poly-eval (cons a rest) x))
          (simp)
          (have ps :from (power-succ x (length rest)))
          (rw ps)
          (grind *)))))

(tel-theorem horner-correct ((coeffs (list nat)) (x nat))
  :prop (= (horner coeffs x) (poly-eval coeffs x))
  :by ((by-cases empty (null coeffs)
         (t (rw horner)
            (simp empty)
            (simp poly-eval))
         (nil (rw horner)
              (simp empty)
              (have spec :from (horner-acc-spec coeffs x 0))
              (rw spec)
              (simp)))))

(tel-theorem horner-example ()
  :prop (= (horner (list 2 3 4) 10) 234)
  :by (decide))

;;; horner-rule.el ends here
