;;; zu-chongzhi-pi.el --- Zu Chongzhi's 355/113 and a Farey neighbor certificate -*- lexical-binding: t; -*-

;; Zu Chongzhi (429-500) gave the estimate
;;
;;     3.1415926 < pi < 3.1415927
;;
;; and the famous approximation
;;
;;     355/113 = 3.1415929203539823...  (密率),
;;
;; alongside 22/7 (约率).  This file is self-contained (no Mathlib): it
;; proves the integer and rational arithmetic certificate behind 355/113.
;;
;; The key two fractions around pi are
;;
;;     333/106 = 3.141509433962264... < pi < 355/113.
;;
;; They are consecutive convergents of pi and Farey neighbors:
;;
;;     355 * 106 - 333 * 113 = 1.
;;
;; If a rational p/q lies strictly between them, then with positive integers
;;
;;     a = 106 p - 333 q,     b = 355 q - 113 p,
;;
;; we have q = 113 a + 106 b >= 113 + 106 = 219.  Thus no fraction with
;; denominator at most 113 lies strictly between 333/106 and 355/113.  In
;; particular, once pi is placed in the interval
;;
;;     333/106 < 3.1415926 < pi < 3.1415927 < 355/113,
;;
;; 355/113 is the best rational approximation to pi with denominator <= 113.
;; The last interval and the resulting statement about the actual real
;; number `Real.pi` are proved in examples/mathlib-zu-pi.el, which imports
;; Mathlib.  Here we prove the finite integer/rational certificate without
;; any external library.

(require 'tel)

;; Farey neighbor determinant: 355*106 - 333*113 = 1.
(tel-theorem zu-farey-determinant ()
  :prop (= (- (* 355 106) (* 333 113)) 1)
  :by (decide))

;; The integer heart of the denominator bound: if p/q lies strictly between
;; 333/106 and 355/113, then 219 <= q.  The identity expresses q as the sum
;; of two positive integer combinations of the cross-differences.
(tel-theorem zu-farey-denominator-bound ((p int) (q int))
  :prop (implies (> q 0)
                 (< (* 333 q) (* 106 p))
                 (< (* 113 p) (* 355 q))
                 :then (>= q 219))
  :by ((intro hq hlo hhi)
       (have hqeq
             (= q (+ (* 113 (- (* 106 p) (* 333 q)))
                     (* 106 (- (* 355 q) (* 113 p)))))
             :by (grind))
       (omega)))

;; The same rational interval facts, with exact rational arithmetic:
;; 355/113 - 1/3000000 < 3.1415926 < 3.1415927 < 355/113, and
;; 333/106 < 3.1415926.  Together with the quasi-pi interval for pi, this
;; says 355/113 is within 1/3000000 of pi and that the closest possible
;; competing fractions would need denominator at least 219.
(tel-theorem zu-error-interval ()
  :prop (and
         (rat-lt (rat-sub (rat 355 113) (rat 1 3000000))
                 (rat 31415926 10000000))
         (rat-lt (rat 31415927 10000000)
                 (rat-add (rat 355 113) (rat 1 3000000)))
         (rat-lt (rat 333 106) (rat 31415926 10000000))
         (rat-lt (rat 31415927 10000000) (rat 355 113)))
  :by ((rw (lean "Rat.add_def") (lean "Rat.sub_def")) (decide)))

;;; zu-chongzhi-pi.el ends here
