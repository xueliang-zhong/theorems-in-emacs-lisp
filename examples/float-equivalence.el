;;; float-equivalence.el --- 1e-6f and 1e-12f thresholds are not equivalent -*- lexical-binding: t; -*-

;; The C code
;;
;;   float theta = a_theoretical_value;
;;   float theta_squared = a_theoretical_value_squared;
;;   // mathematically theta_squared == theta * theta
;;   if (theta >= 1e-6f)         { /* VERSION 1 */ }
;;   if (theta_squared >= 1e-12f) { /* VERSION 2 */ }
;;
;; does not always make the same decision in versions 1 and 2.
;;
;; A binary32 near 1e-6 is a multiple of 2^-43, and one near 1e-12 is a
;; multiple of 2^-63.  Take the exact real number
;;
;;   a = 35184371 / 2^45 = 9.999999690535333e-7.
;;
;; Its square is a^2 = 35184371^2 / 2^90.  In binary32:
;;
;;   theta         = round(a)   = 35184372 / 2^45 = 0x1.0c6f7ap-20 = 1e-6f,
;;   theta_squared = round(a^2) = 9223371 / 2^63  = 0x1.197996p-40,
;;
;; while the C literal 1e-12f is 2305843 / 2^61 = 9223372 / 2^63.
;; Thus theta >= 1e-6f is true, but theta_squared >= 1e-12f is false.
;;
;; The model below uses integers only.  A real number a is represented by
;; A = a * 2^45, and a^2 is represented by A^2 = a^2 * 2^90.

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

(defun version1-p (a)
  "Model VERSION 1 for real a = A / 2^45; return t if theta >= 1e-6f."
  (declare (ftype (function (natnum) boolean)))
  ;; Near 1e-6, ulp is 2^-43, which is step 2^2 in the scale 2^-45.
  (>= (float32-round a 4) 35184372))
(tel-declare version1-p ((a nat)) bool)

(defun version2-p (a)
  "Model VERSION 2 for real a = A / 2^45; return t if theta_squared >= 1e-12f."
  (declare (ftype (function (natnum) boolean)))
  ;; A^2 is a^2 in the scale 2^-90.  Near 1e-12, ulp is 2^-63 = 2^27 there.
  ;; The binary32 value of 1e-12 is 2305843 / 2^61 = 2305843 * 2^29 / 2^90.
  (>= (float32-round (* a a) 134217728) 1237940034338816))
(tel-declare version2-p ((a nat)) bool)

(tel-theorem float-thresholds-differ-at-a ()
  :prop (and (version1-p 35184371)
             (not (version2-p 35184371)))
  :by (decide))

;; At a = 1e-6f, both tests accept: the second is an exact equality.
(tel-theorem both-thresholds-accept-at-1e-6f ()
  :prop (and (version1-p 35184372)
             (version2-p 35184372))
  :by (decide))

;; The rounding cases: below, above, and both sides of a tie.
(tel-theorem float32-round-cases ()
  :prop (and (= (float32-round 1 4) 0)
             (= (float32-round 3 4) 4)
             (= (float32-round 2 4) 0)
             (= (float32-round 6 4) 8)
             (= (float32-round 10 4) 8))
  :by (decide))

;; The two rounded float values, stated directly, for inspection.
(tel-theorem theta-rounds-to-1e-6f ()
  :prop (= (float32-round 35184371 4) 35184372)
  :by (decide))

(tel-theorem theta-squared-rounds-below-1e-12f ()
  :prop (= (float32-round (* 35184371 35184371) 134217728)
           1237939900121088)
  :by (decide))

;;; float-equivalence.el ends here
