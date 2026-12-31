;;; quasi-pi.el --- Machin's formula and exact rational bounds for pi -*- lexical-binding: t; -*-

;; This file is self-contained: it uses only TEL and exact rational numbers
;; (`rat`, Lean's `Rat`), with no Mathlib or other external Lean library.
;; It is called quasi-pi because it checks the finite rational arithmetic
;; certificate of a calculus proof of pi, not the analytic facts themselves.
;;
;; Machin's formula (1706) is
;;
;;     pi / 4 = 4 arctan(1/5) - arctan(1/239).
;;
;; For |x| <= 1, the Taylor series of arctan at 0 is
;;
;;     arctan(x) = x - x^3/3 + x^5/5 - x^7/7 + ... .
;;
;; At x = 1/5 and x = 1/239 the terms alternate and decrease in absolute
;; value, so consecutive partial sums bracket arctan(x).  We define the
;; partial sums in TEL itself:
;;
;;     arctan-partial-sum(r, n) = sum_{k=0}^{n-1} (-1)^k /
;;                                       ((2k+1) r^(2k+1))).
;;
;; Six terms for arctan(1/5), seven for the other bracket, and respectively
;; four and three for arctan(1/239), give
;;
;;     S5(6) < arctan(1/5) < S5(7),
;;     S239(4) < arctan(1/239) < S239(3).
;;
;; Combining the brackets through Machin's formula (reversing the second one
;; because of the minus sign) gives
;;
;;     31415926/10000000 < pi < 31415927/10000000,
;;
;; i.e. 3.1415926 < pi < 3.1415927.  The theorems below prove the exact
;; values of the partial sums, their bracket ordering, and the final rational
;; bounds by `decide'; Machin's formula, the Taylor expansion and the
;; alternating-series estimate are here assumptions stated in comments.
;; See examples/mathlib-pi.el for the Mathlib version that proves theorems
;; about the actual real number `Real.pi`.

(require 'tel)

(defun arctan-partial-sum (r n)
  "Return the first N terms of the alternating series for arctan(1/R)."
  (if (= n 0)
      (rat-of-int 0)
    (rat-add (arctan-partial-sum r (- n 1))
             (rat-div (rat (if (= (% n 2) 1) 1 -1) 1)
                      (rat (* (1+ (* 2 (- n 1)))
                              (expt r (1+ (* 2 (- n 1)))))
                           1)))))
(tel-declare arctan-partial-sum ((r nat) (n nat)) :returns rat
  :termination-by n)

;; The recursive definition really computes the four fractions used below.
(tel-theorem machin-partial-sum-values ()
  :prop
  (and
   (equal (arctan-partial-sum 5 6) (rat 6679449362 33837890625))
   (equal (arctan-partial-sum 5 7) (rat 2170821043343 10997314453125))
   (equal (arctan-partial-sum 239 4) (rat 19569249503065996 4677077924340368295))
   (equal (arctan-partial-sum 239 3) (rat 48941844013 11697168977985)))
  :by (decide))

;; The alternating-series brackets: even partial sums are below, odd above.
(tel-theorem machin-series-partial-sums ()
  :prop
  (and (rat-le (arctan-partial-sum 5 6) (arctan-partial-sum 5 7))
       (rat-le (arctan-partial-sum 239 4) (arctan-partial-sum 239 3)))
  :by (decide))

;; 16*S5(6) - 4*S239(3) and 16*S5(7) - 4*S239(4):
;; the two rational bounds on pi coming from Machin's formula.
(tel-theorem machin-pi-bounds ()
  :prop
  (and
   (rat-le (rat 31415926 10000000)
           (rat-sub (rat-mul 16 (arctan-partial-sum 5 6))
                    (rat-mul 4 (arctan-partial-sum 239 3))))
   (rat-le (rat-sub (rat-mul 16 (arctan-partial-sum 5 7))
                    (rat-mul 4 (arctan-partial-sum 239 4)))
           (rat 31415927 10000000)))
  :by ((rw (lean "Rat.sub_def") (lean "Rat.mul_def")) (decide)))

;;; quasi-pi.el ends here
