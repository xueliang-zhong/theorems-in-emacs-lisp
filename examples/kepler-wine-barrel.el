;;; kepler-wine-barrel.el --- Kepler's wine barrel optimization problem -*- lexical-binding: t; -*-

;; Kepler's wine barrel problem (1615), one of the first calculus
;; optimization problems.  A cylinder is cut from a sphere of radius R,
;; coaxially, with its two circular faces on the sphere.  If the
;; cylinder has radius r and half-height h, then
;;
;;     r^2 + h^2 = R^2.
;;
;; Its volume is V = 2 pi r^2 h.  Squaring removes both pi and the
;; square roots:
;;
;;     V^2 / (4 pi^2) = (r^2)^2 h^2.
;;
;; Write a = r^2 and b = h^2, so a + b = R^2.  Maximizing V is the same
;; as maximizing a^2 b on the segment a + b = R^2.  Treating b = R^2 - a
;; as fixed by the constraint, the calculus derivative is
;;
;;     d/da (a^2 (R^2 - a)) = 2a(R^2 - a) - a^2 = a(2b - a).
;;
;; This is positive for 0 < a < 2b and negative for a > 2b, so the unique
;; maximum has a = 2b: the cylinder's radius squared is twice the square
;; of its half-height (equivalently r^2 = 2 R^2 / 3 and h^2 = R^2 / 3).
;;
;; We formalize this with exact integer arithmetic.  `barrel-slope' is
;; the derivative above, scaled by the constraint.  `barrel-difference'
;; expands the finite difference, and the main theorems prove the
;; calculus conclusion globally: for every admissible pair a, b >= 0,
;;
;;     27 a^2 b <= 4 (a + b)^3,
;;
;; with equality exactly when a = 2b.  The factorization behind the proof
;; is
;;
;;     4 (a + b)^3 - 27 a^2 b = (a - 2b)^2 (4a + b).
;;
;; No square roots, limits, or real numbers are needed for this exact
;; optimization once the calculus candidate a = 2b has been found.

(require 'tel)

(defun barrel-squared-volume (r2 h2)
  "Return R2^2 * H2, proportional to the square of an inscribed cylinder's volume.
R2 is the squared cylinder radius and H2 the squared half-height."
  (* (* r2 r2) h2))
(tel-declare barrel-squared-volume ((r2 int) (h2 int)) :returns int)

(defun barrel-slope (r2 h2)
  "Return the derivative with respect to R2 when R2 + H2 is held constant.
For f(R2, H2) = R2^2 * H2 with H2 = N - R2, this is R2 * (2 H2 - R2)."
  (* r2 (- (* 2 h2) r2)))
(tel-declare barrel-slope ((r2 int) (h2 int)) :returns int)

(defun barrel-difference (r2 h2 d)
  "Return f(R2 + D, H2 - D) - f(R2, H2) for the squared-volume factor f."
  (- (barrel-squared-volume (+ r2 d) (- h2 d))
     (barrel-squared-volume r2 h2)))
(tel-declare barrel-difference ((r2 int) (h2 int) (d int)) :returns int)

;;;; The derivative and its sign

;; The finite difference starts with D times the derivative, followed by
;; the quadratic correction D^2 (H2 - 2 R2) and the cubic term -D^3.
(tel-theorem barrel-difference-expansion ((r2 int) (h2 int) (d int))
  :prop (= (barrel-difference r2 h2 d)
           (- (+ (* d (barrel-slope r2 h2))
                 (* (* d d) (- h2 (* 2 r2))))
              (* (* d d) d)))
  :by ((simp barrel-difference barrel-squared-volume barrel-slope)
       (grind)))

(tel-theorem barrel-slope-zero-at-optimum ((h2 int))
  :prop (= (barrel-slope (* 2 h2) h2) 0)
  :by ((simp barrel-slope)))

(tel-theorem barrel-slope-positive-before-optimum
    ((r2 int) (h2 int))
  :prop (implies (< 0 r2) (< r2 (* 2 h2))
                 :then (> (barrel-slope r2 h2) 0))
  :by ((intro positive before)
       (have gap (> (- (* 2 h2) r2) 0) :by (omega))
       (have product (> (* r2 (- (* 2 h2) r2)) 0)
             :by (lean "exact Int.mul_pos (by omega) (by omega)"))
       (simpa barrel-slope :using product)))

(tel-theorem barrel-slope-negative-after-optimum
    ((r2 int) (h2 int))
  :prop (implies (< 0 r2) (< (* 2 h2) r2)
                 :then (< (barrel-slope r2 h2) 0))
  :by ((intro positive after)
       (have gap (< (- (* 2 h2) r2) 0) :by (omega))
       (have product (< (* r2 (- (* 2 h2) r2)) 0)
             :by (lean "exact Int.mul_neg_of_pos_of_neg (by omega) (by omega)"))
       (simpa barrel-slope :using product)))

;;;; Squares are nonnegative, and a square is zero only at zero

(tel-theorem int-square-nonnegative ((x int))
  :prop (<= 0 (* x x))
  :by ((by-cases nonnegative (<= 0 x)
         (t (have h (<= 0 (* x x))
                   :by (lean "exact Int.mul_nonneg (by omega) (by omega)"))
            (exact h))
         (nil (have h (<= 0 (* x x))
                    :by (lean "exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)"))
              (exact h)))))

(tel-theorem int-mul-self-zero ((x int))
  :prop (implies (= (* x x) 0) :then (= x 0))
  :by ((intro h)
       (have zero (= x 0)
             :by (lean "exact (Int.mul_eq_zero.mp h).elim id id"))
       (exact zero)))

;;;; The global maximum and its uniqueness

(tel-theorem barrel-factorization ((r2 int) (h2 int))
  :prop (= (- (* 4 (* (+ r2 h2) (* (+ r2 h2) (+ r2 h2))))
              (* 27 (barrel-squared-volume r2 h2)))
           (* (* (- r2 (* 2 h2)) (- r2 (* 2 h2)))
              (+ (* 4 r2) h2)))
  :by ((simp barrel-squared-volume)
       (grind)))

(tel-theorem barrel-volume-bound ((r2 int) (h2 int))
  :prop (implies (<= 0 r2) (<= 0 h2)
                 :then (<= (* 27 (barrel-squared-volume r2 h2))
                           (* 4 (* (+ r2 h2) (* (+ r2 h2) (+ r2 h2))))))
  :by ((intro r2-nonnegative h2-nonnegative)
       (have factor :from (barrel-factorization r2 h2))
       (have square (<= 0 (* (- r2 (* 2 h2)) (- r2 (* 2 h2))))
             :by (exact (int-square-nonnegative (- r2 (* 2 h2)))))
       (have linear (<= 0 (+ (* 4 r2) h2)) :by (omega))
       (have product (<= 0 (* (* (- r2 (* 2 h2)) (- r2 (* 2 h2)))
                             (+ (* 4 r2) h2)))
             :by (lean "exact Int.mul_nonneg (by omega) (by omega)"))
       (omega)))

(tel-theorem barrel-volume-equality-characterization
    ((r2 int) (h2 int))
  :prop (implies (<= 0 r2) (<= 0 h2)
                 (= (* 27 (barrel-squared-volume r2 h2))
                    (* 4 (* (+ r2 h2) (* (+ r2 h2) (+ r2 h2)))))
                 :then (= r2 (* 2 h2)))
  :by ((intro r2-nonnegative h2-nonnegative equal)
       (have factor :from (barrel-factorization r2 h2))
       (have zero (= (* (* (- r2 (* 2 h2)) (- r2 (* 2 h2)))
                       (+ (* 4 r2) h2))
                     0)
             :by (omega))
       (have split (or (= (* (- r2 (* 2 h2)) (- r2 (* 2 h2))) 0)
                       (= (+ (* 4 r2) h2) 0))
             :by (lean "exact Int.mul_eq_zero.mp (by assumption)"))
       (cases split
         ((inl zero-square)
          (have no-square (= (- r2 (* 2 h2)) 0)
                :by (exact (int-mul-self-zero (- r2 (* 2 h2)) zero-square)))
          (omega))
         ((inr zero-linear)
          (omega)))))

(tel-theorem barrel-optimum-attains-bound ((h2 int))
  :prop (implies (<= 0 h2)
                 :then (= (* 27 (barrel-squared-volume (* 2 h2) h2))
                          (* 4 (* (+ (* 2 h2) h2)
                                  (* (+ (* 2 h2) h2) (+ (* 2 h2) h2))))))
  :by ((intro h2-nonnegative)
       (simp barrel-squared-volume)
       (grind)))

;;;; A concrete sphere, and the optimum in geometric terms

;; For the sphere of radius 3, R^2 = 9.  The optimal cylinder has
;; r^2 = 6 and h^2 = 3 (radius sqrt(6), half-height sqrt(3)).  Its
;; squared-volume factor is 6^2 * 3 = 108, meeting the sharp bound
;; 4 * 9^3 / 27 = 108.
(tel-theorem barrel-sphere-radius-three ()
  :prop (and (= (barrel-squared-volume 6 3) 108)
             (= (* 27 (barrel-squared-volume 6 3))
                (* 4 (* 9 (* 9 9))))
             (< (barrel-squared-volume 4 5) 108)
             (< (barrel-squared-volume 8 1) 108)
             (< (barrel-squared-volume 9 0) 108))
  :by (decide))

;;; kepler-wine-barrel.el ends here
