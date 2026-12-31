;;; midpoint-circle.el --- Midpoint circle rasterization -*- lexical-binding: t; -*-

;; The midpoint circle algorithm fills a circle by computing one octant
;; and reflecting it across both axes and both diagonals.  The point
;; (x, y) on a circle around the origin has the eight symmetric images
;;
;;     (+-x, +-y), (+-y, +-x),
;;
;; all at the same squared distance x^2 + y^2 from the center.
;;
;; For the decision rule, let
;;
;;     F(X, Y) = X^2 + Y^2 - r^2
;;
;; be the implicit circle function.  From the current pixel (x, y) the
;; midpoint between the east and southeast candidates is
;; (x + 1, y - 1/2).  We keep four times its residual,
;;
;;     D(x, y) = 4 * (x + 1)^2 + (2y - 1)^2 - 4 * r^2.
;;
;; If D < 0 the midpoint is inside the circle, so the east pixel
;; (x + 1, y) is chosen; otherwise the southeast pixel (x + 1, y - 1)
;; is chosen.  We prove the two exact update identities
;;
;;     D(x + 1, y)     = D(x, y) + 8x + 12,
;;     D(x + 1, y - 1) = D(x, y) + 8(x - y) + 20,
;;
;; and the initial value D(0, r) = 5 - 4r.  These are the integers of
;; the textbook midpoint algorithm, with no fractions.

(require 'tel)

(tel-type pt (or (pt int int)))

(defun pt-x (p)
  "Return the x coordinate of the point P."
  (pcase p
    (`(pt ,x ,_) x)))
(tel-declare pt-x ((p pt)) :returns int)

(defun pt-y (p)
  "Return the y coordinate of the point P."
  (pcase p
    (`(pt ,_ ,y) y)))
(tel-declare pt-y ((p pt)) :returns int)

(defun circle-norm2 (p)
  "Return the squared distance of the point P from the origin."
  (pcase p
    (`(pt ,x ,y) (+ (* x x) (* y y)))))
(tel-declare circle-norm2 ((p pt)) :returns int)

(defun circle-octant-points (x y)
  "Return the eight reflections of (X, Y) around the axes and diagonals."
  (list (list 'pt x y)
        (list 'pt y x)
        (list 'pt (- y) x)
        (list 'pt (- x) y)
        (list 'pt (- x) (- y))
        (list 'pt (- y) (- x))
        (list 'pt y (- x))
        (list 'pt x (- y))))
(tel-declare circle-octant-points ((x int) (y int)) :returns (list pt))

(tel-theorem circle-octant-points-count ((x int) (y int))
  :prop (= (length (circle-octant-points x y)) 8)
  :by (simp circle-octant-points))

(tel-theorem circle-octant-points-equidistant
    ((x int) (y int) (p pt))
  :prop (implies (member p (circle-octant-points x y))
                 :then (= (circle-norm2 p) (+ (* x x) (* y y))))
  :by ((intro h)
       (cases p ((pt px py)
        (simp circle-octant-points :at h)
        (simp circle-norm2)
        (grind)))))

(defun circle-midpoint-residual (x y r)
  "Return four times the midpoint residual at pixel (X, Y) for radius R."
  (- (+ (* 4 (+ x 1) (+ x 1))
        (* (- (* 2 y) 1) (- (* 2 y) 1)))
     (* 4 r r)))
(tel-declare circle-midpoint-residual
  ((x int) (y int) (r int))
  :returns int)

(tel-theorem circle-midpoint-initial ((r int))
  :prop (= (circle-midpoint-residual 0 r r) (- 5 (* 4 r)))
  :by ((simp circle-midpoint-residual)
       (grind)))

(tel-theorem circle-midpoint-update-east
    ((x int) (y int) (r int))
  :prop (= (circle-midpoint-residual (+ x 1) y r)
           (+ (circle-midpoint-residual x y r)
              (+ (* 8 x) 12)))
  :by ((simp circle-midpoint-residual)
       (grind)))

(tel-theorem circle-midpoint-update-southeast
    ((x int) (y int) (r int))
  :prop (= (circle-midpoint-residual (+ x 1) (- y 1) r)
           (+ (circle-midpoint-residual x y r)
              (+ (* 8 (- x y)) 20)))
  :by ((simp circle-midpoint-residual)
       (grind)))

(defun circle-next (x y d)
  "Return the next pixel from (X, Y) using scaled midpoint residual D."
  (if (< d 0)
      (list 'pt (+ x 1) y)
    (list 'pt (+ x 1) (- y 1))))
(tel-declare circle-next ((x int) (y int) (d int)) :returns pt)

(tel-theorem circle-midpoint-branch-east
    ((x int) (y int) (r int))
  :prop (implies (< (circle-midpoint-residual x y r) 0)
                 :then (equal (circle-next x y (circle-midpoint-residual x y r))
                              (list 'pt (+ x 1) y)))
  :by ((intro h)
       (simp circle-next h)))

(tel-theorem circle-midpoint-branch-southeast
    ((x int) (y int) (r int))
  :prop (implies (not (< (circle-midpoint-residual x y r) 0))
                 :then (equal (circle-next x y (circle-midpoint-residual x y r))
                              (list 'pt (+ x 1) (- y 1))))
  :by ((intro h)
       (simp circle-next h)))

(tel-theorem circle-midpoint-example ()
  :prop (and (= (circle-midpoint-residual 0 5 5) -15)
             (= (circle-midpoint-residual 1 5 5) -3)
             (= (circle-midpoint-residual 2 5 5) 17)
             (= (circle-midpoint-residual 3 4 5) 13)
             (equal (circle-next 2 5 17) (list 'pt 3 4))
             (= (+ (* 3 3) (* 4 4)) (* 5 5)))
  :by (decide))

;;; midpoint-circle.el ends here
