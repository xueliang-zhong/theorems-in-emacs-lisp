;;; bezier-curve.el --- Cubic Bezier curves by de Casteljau's algorithm -*- lexical-binding: t; -*-

;; A cubic Bezier curve is fixed by four scalar control points
;; p0, p1, p2, p3.  At the parameter u / d (with 0 <= u <= d), de
;; Casteljau's algorithm repeatedly takes linear interpolations
;;
;;     lerp(a, b) = a * (1 - u/d) + b * (u/d).
;;
;; We keep everything integral: `bezier-lerp' returns d times the
;; interpolation, so three levels of `bezier-cubic' return d^3 times the
;; curve point.  This is exact rational arithmetic with denominator d^3,
;; and no division is needed.
;;
;; We prove the standard geometric properties of a cubic Bezier curve:
;;
;; - it passes through its first control point at u = 0 and its last
;;   control point at u = d;
;; - reversing the control points reverses the parameter;
;; - it is affine invariant: an affine map of the control points maps
;;   the whole curve by the same affine map;
;; - its Bernstein weights sum to one (constant curves stay constant).
;;
;; The same identities hold coordinate by coordinate in 2D or 3D, which
;; is why the scalar formulation suffices.

(require 'tel)

(defun bezier-lerp (a b u d)
  "Return D times the interpolation of A and B at parameter U / D."
  (+ (* a (- d u)) (* b u)))
(tel-declare bezier-lerp ((a int) (b int) (u nat) (d nat)) :returns int
  :requires (<= u d))

(defun bezier-cubic (p0 p1 p2 p3 u d)
  "Return D^3 times the cubic Bezier point at parameter U / D.
The control points are P0, P1, P2, P3, and 0 <= U <= D."
  (bezier-lerp
   (bezier-lerp (bezier-lerp p0 p1 u d)
                (bezier-lerp p1 p2 u d)
                u d)
   (bezier-lerp (bezier-lerp p1 p2 u d)
                (bezier-lerp p2 p3 u d)
                u d)
   u d))
(tel-declare bezier-cubic
  ((p0 int) (p1 int) (p2 int) (p3 int) (u nat) (d nat))
  :returns int
  :requires (<= u d))

(tel-theorem bezier-left-endpoint
    ((p0 int) (p1 int) (p2 int) (p3 int) (d nat))
  :prop (= (bezier-cubic p0 p1 p2 p3 0 d)
           (* p0 (* d (* d d))))
  :by ((simp bezier-cubic bezier-lerp)
       (grind)))

(tel-theorem bezier-right-endpoint
    ((p0 int) (p1 int) (p2 int) (p3 int) (d nat))
  :prop (= (bezier-cubic p0 p1 p2 p3 d d)
           (* p3 (* d (* d d))))
  :by ((simp bezier-cubic bezier-lerp)
       (grind)))

(tel-theorem bezier-symmetry
    ((p0 int) (p1 int) (p2 int) (p3 int) (u nat) (d nat))
  :prop (implies (<= u d) :then
                (= (bezier-cubic p0 p1 p2 p3 u d)
                   (bezier-cubic p3 p2 p1 p0 (- d u) d)))
  :by ((intro h)
       (have h2 (<= (- d u) d) :by (omega))
       (simp bezier-cubic bezier-lerp h2)
       (grind)))

(tel-theorem bezier-affine-invariance
    ((p0 int) (p1 int) (p2 int) (p3 int)
     (a int) (b int) (u nat) (d nat))
  :prop (implies (<= u d) :then
                (= (bezier-cubic (+ (* a p0) b) (+ (* a p1) b)
                                 (+ (* a p2) b) (+ (* a p3) b) u d)
                   (+ (* a (bezier-cubic p0 p1 p2 p3 u d))
                      (* b (* d (* d d))))))
  :by ((intro h)
       (simp bezier-cubic bezier-lerp)
       (grind)))

(tel-theorem bezier-constant
    ((c int) (u nat) (d nat))
  :prop (implies (<= u d) :then
                (= (bezier-cubic c c c c u d)
                   (* c (* d (* d d)))))
  :by ((intro h)
       (simp bezier-cubic bezier-lerp)
       (grind)))

(tel-theorem bezier-midpoint-example ()
  :prop (and (= (bezier-cubic 0 0 0 0 1 2) 0)
             (= (bezier-cubic 0 1 2 3 1 2) 12)
             (= (bezier-cubic 3 2 1 0 0 2) 24)
             (= (bezier-cubic 0 1 2 3 2 2) 24))
  :by (decide))

;;; bezier-curve.el ends here
