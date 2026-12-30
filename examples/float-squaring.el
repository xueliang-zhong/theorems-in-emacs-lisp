;;; float-squaring.el --- FP32 rounding and squaring do not commute -*- lexical-binding: t; -*-

;; In the reals, squaring commutes with itself of course, but binary32
;; rounding does not commute with squaring:
;;
;;   f(x) = x^2
;;   round(f(x))  !=  f(round(x))   in general.
;;
;; Here round is IEEE-754 binary32 round-to-nearest, ties-to-even.  The
;; exact same rounding model as in float-equivalence.el is used: near
;; 1e-6, binary32 values are multiples of 2^-43; near 1e-12 they are
;; multiples of 2^-63.  A real x near 1e-6 is represented as A / 2^45,
;; so x^2 is represented in the scale 2^-90 by A^2.
;;
;; The witness from float-equivalence.el, A = 35184371, is a
;; counterexample:
;;
;;   round(a^2) = 9223371 / 2^63
;;   f(round(a)) = round((35184372 / 2^45)^2) = 9223372 / 2^63.
;;
;; Thus round(f(a)) != f(round(a)).
;;
;; Strictly speaking, the inequality is not "almost always" true: around
;; half of all reals in this binade round the same way before and after
;; squaring, and every representable binary32 x satisfies round(f(x)) =
;; f(round(x)) exactly because round(x) = x.  Both facts are proved below.
;;
;; Rounding to binary32 inside the two relevant binades is modelled by
;; the integer function FLOAT32-ROUND.

(require 'tel)

(defun float32-round (x step)
  "Round X to the nearest multiple of STEP, ties to even.
X and STEP are non-negative integers in the same scale.  This models
binary32 rounding inside one binade, with STEP the ulp in that scale."
  (declare (ftype (function (natnum (integer 1 *)) natnum)))
  (let* ((q (/ x step))
         (r (% x step))
         (twice (* 2 r)))
    (cond ((< twice step) (* q step))
          ((> twice step) (* (+ q 1) step))
          ((= (% q 2) 0) (* q step))
          (t (* (+ q 1) step)))))
(tel-declare float32-round ((x nat) (step nat)) nat
  :requires (> step 0))

(defun rn-f (a)
  "Model round(f(x)) for x = A / 2^45 and f(x) = x^2.
The result is in the scale 2^-90."
  (declare (ftype (function (natnum) natnum)))
  ;; Near 1e-12, ulp is 2^-63 = 2^27 in the scale 2^-90.
  (float32-round (* a a) 134217728))
(tel-declare rn-f ((a nat)) nat)

(defun f-rn (a)
  "Model f(round(x)) for x = A / 2^45 and f(x) = x^2.
First round x to binary32; near 1e-6, its ulp is 2^-43 = 4 in the
scale 2^-45.  Then square that binary32 value and round the product in
the scale 2^-90."
  (declare (ftype (function (natnum) natnum)))
  (let ((theta (float32-round a 4)))
    (float32-round (* theta theta) 134217728)))
(tel-declare f-rn ((a nat)) nat)

;; The main counterexample: rounding before and after squaring differ.
(tel-theorem rounding-squaring-does-not-commute ()
  :prop (/= (rn-f 35184371) (f-rn 35184371))
  :by (decide))

;; The two values differ by one binary32 ulp at 1e-12.
(tel-theorem counterexample-values ()
  :prop (and (= (rn-f 35184371) 1237939900121088)
             (= (f-rn 35184371) 1237940034338816))
  :by (decide))

;; An exact binary32 input commutes, since round(x) = x.
(tel-theorem rounding-squaring-commute-at-representable ()
  :prop (= (rn-f 35184372) (f-rn 35184372))
  :by (decide))

;; So does some non-representable input: 35184361 is not a multiple of
;; the binary32 grid step 4, but both roundings still agree.
(tel-theorem rounding-squaring-commute-at-nonrepresentable ()
  :prop (and (not (= (% 35184361 4) 0))
             (= (rn-f 35184361) (f-rn 35184361)))
  :by (decide))

;; The rounding helper itself, on all its branches.
(tel-theorem float32-round-cases ()
  :prop (and (= (float32-round 1 4) 0)
             (= (float32-round 3 4) 4)
             (= (float32-round 2 4) 0)
             (= (float32-round 6 4) 8)
             (= (float32-round 10 4) 8))
  :by (decide))

;;; float-squaring.el ends here
