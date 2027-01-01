;;; abel-summation-by-parts.el --- Abel's discrete summation by parts -*- lexical-binding: t; -*-

;; Abel's summation by parts (Abel's transformation) is the discrete
;; product rule written as a telescoping sum.  For sequences f, g of
;; integers and n >= 0:
;;
;;   f(n) g(n) - f(0) g(0)
;;     = sum_{k=0}^{n-1} (f(k+1) - f(k)) g(k+1)
;;       + sum_{k=0}^{n-1} f(k) (g(k+1) - g(k)).
;;
;; The proof is induction on n.  The two sums on the right are computed
;; by `abel-left' and `abel-right' over the general `sum-range'
;; functional.  Abel used this identity to pass between a series and
;; its partial summation, and it is the finite form behind Abel's
;; inequality and Abel's limit theorem.

(require 'tel)

(defun sum-range (f n)
  "Return the sum of f(k) for k from 0 to N - 1."
  (if (= n 0)
      0
    (+ (funcall f (- n 1)) (sum-range f (- n 1)))))
(tel-declare sum-range ((f (function (nat) int)) (n nat)) :returns int
  :termination-by n)

(tel-theorem sum-range-zero ((f (function (nat) int)))
  :prop (= (sum-range f 0) 0)
  :by (simp sum-range))

(tel-theorem sum-range-succ ((f (function (nat) int)) (n nat))
  :prop (= (sum-range f (+ n 1)) (+ (funcall f n) (sum-range f n)))
  :by ((rw (sum-range f (+ n 1)))
       (have ne (not (= (+ n 1) 0)) :by (omega))
       (simp ne)))

(defun abel-left (f g n)
  "Return the sum of (f(k+1) - f(k)) g(k+1) for k from 0 to N - 1."
  (sum-range (lambda (k) (* (- (funcall f (+ k 1)) (funcall f k))
                            (funcall g (+ k 1)))) n))
(tel-declare abel-left ((f (function (nat) int)) (g (function (nat) int)) (n nat))
  :returns int)

(defun abel-right (f g n)
  "Return the sum of f(k) (g(k+1) - g(k)) for k from 0 to N - 1."
  (sum-range (lambda (k) (* (funcall f k)
                            (- (funcall g (+ k 1)) (funcall g k)))) n))
(tel-declare abel-right ((f (function (nat) int)) (g (function (nat) int)) (n nat))
  :returns int)

(tel-theorem abel-summation-by-parts
    ((f (function (nat) int)) (g (function (nat) int)) (n nat))
  :prop (= (- (* (funcall f n) (funcall g n))
              (* (funcall f 0) (funcall g 0)))
           (+ (abel-left f g n) (abel-right f g n)))
  :by (induction n
        (zero (simp abel-left abel-right sum-range))
        ((succ n ih)
         (simp abel-left abel-right :at ih)
         (simp abel-left abel-right)
         (rw sum-range-succ)
         (rw sum-range-succ)
         (grind))))

;;; abel-summation-by-parts.el ends here
