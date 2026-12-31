;;; reflection-transform.el --- 2D reflection across a line through the origin -*- lexical-binding: t; -*-

;; A 2D vector is written (vec x y).  Let n = (a, b) be a normal to a
;; mirror line through the origin.  The reflection of v = (x, y) in the
;; line is
;;
;;     R(v) = v - 2 (v . n) / (n . n) * n.
;;
;; To stay in integer arithmetic we return the scaled vector
;;
;;     S(v) = (a^2 + b^2) R(v)
;;          = ((b^2 - a^2) x - 2ab y,  -2ab x + (a^2 - b^2) y).
;;
;; With s = a^2 + b^2, we prove the geometric laws of reflection:
;;
;; - reflecting twice is the identity up to scale: S(S(v)) = s^2 v;
;; - the mirror direction (b, -a) is fixed by S, scaled by s;
;; - the normal (a, b) is reversed by S, scaled by -s;
;; - S preserves dot products up to s^2, hence preserves squared lengths
;;   up to the same factor.
;;
;; For an actual unit normal (a^2 + b^2 = 1) these are the usual
;; involutive, orthogonal reflection identities.

(require 'tel)

(tel-type vec (or (vec int int)))

(defun vec-scale (k v)
  "Return the vector V multiplied by the scalar K."
  (pcase v
    (`(vec ,x ,y) (list 'vec (* k x) (* k y)))))
(tel-declare vec-scale ((k int) (v vec)) :returns vec)

(defun vec-dot (u v)
  "Return the dot product of the vectors U and V."
  (pcase u
    (`(vec ,ux ,uy)
     (pcase v
       (`(vec ,vx ,vy) (+ (* ux vx) (* uy vy)))))))
(tel-declare vec-dot ((u vec) (v vec)) :returns int)

(defun reflect2 (a b v)
  "Return (a^2 + b^2) times the reflection of V in the line normal to (A, B)."
  (pcase v
    (`(vec ,x ,y)
     (list 'vec
           (- (* (- (* b b) (* a a)) x) (* (* 2 a b) y))
           (- (* (- (* a a) (* b b)) y) (* (* 2 a b) x))))))
(tel-declare reflect2 ((a int) (b int) (v vec)) :returns vec)

(defun reflect2-twice-spec (a b v)
  "Return S(S(v)), where S is the scaled reflection for normal (A, B)."
  (reflect2 a b (reflect2 a b v)))
(tel-declare reflect2-twice-spec
  ((a int) (b int) (v vec))
  :returns vec)

(tel-theorem reflect2-twice ((a int) (b int) (v vec))
  :prop (equal (reflect2-twice-spec a b v)
               (vec-scale (* (+ (* a a) (* b b)) (+ (* a a) (* b b)))
                          v))
  :by ((cases v ((vec x y)
        (simp reflect2 reflect2-twice-spec vec-scale)
        (grind)))))

(tel-theorem reflect2-fixes-mirror-direction ((a int) (b int))
  :prop (equal (reflect2 a b (list 'vec b (- a)))
               (vec-scale (+ (* a a) (* b b))
                          (list 'vec b (- a))))
  :by ((simp reflect2 vec-scale)
       (grind)))

(tel-theorem reflect2-flips-normal ((a int) (b int))
  :prop (equal (reflect2 a b (list 'vec a b))
               (vec-scale (- (+ (* a a) (* b b)))
                          (list 'vec a b)))
  :by ((simp reflect2 vec-scale)
       (grind)))

(tel-theorem reflect2-dot ((a int) (b int) (u vec) (v vec))
  :prop (= (vec-dot (reflect2 a b u) (reflect2 a b v))
           (* (* (+ (* a a) (* b b)) (+ (* a a) (* b b)))
              (vec-dot u v)))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp reflect2 vec-dot)
                  (grind)))))))

(tel-theorem reflect2-norm ((a int) (b int) (v vec))
  :prop (= (vec-dot (reflect2 a b v) (reflect2 a b v))
           (* (* (+ (* a a) (* b b)) (+ (* a a) (* b b)))
              (vec-dot v v)))
  :by ((simp reflect2-dot)))

(tel-theorem reflect2-examples ()
  :prop (and (equal (reflect2 0 1 (list 'vec 3 4)) (list 'vec 3 -4))
             (equal (reflect2 1 -1 (list 'vec 3 4)) (list 'vec 8 6))
             (equal (vec-dot (list 'vec 3 4) (list 'vec 3 4)) 25)
             (equal (reflect2-twice-spec 1 -1 (list 'vec 3 4))
                    (vec-scale 4 (list 'vec 3 4))))
  :by (decide))

;;; reflection-transform.el ends here
