;;; pythagorean-theorem.el --- Pythagorean theorem with linear algebra tools -*- lexical-binding: t; -*-

;; We prove the Pythagorean theorem in the integer plane using tools from
;; linear algebra rather than a picture or a dissection:
;;
;; - the polarization identity expands the squared length of a sum and a
;;   difference of vectors;
;; - orthogonality is expressed by the inner product (dot product) being
;;   zero, and gives both the Pythagorean identity and its converse;
;; - every vector decomposes orthogonally with respect to a fixed vector,
;;   without division, and the Pythagorean identity applies to that
;;   decomposition;
;; - Lagrange's identity writes the Gram determinant
;;
;;       |u|^2 |v|^2 - (u . v)^2 = (u x v)^2
;;
;;   and yields the Cauchy-Schwarz inequality for plane vectors;
;; - the quarter-turn rotation is an orthogonal transformation, so it
;;   preserves inner products and squared lengths;
;; - complex multiplication is multiplicative for the squared norm, and
;;   applying it to z^2 produces the classical Pythagorean triples
;;   (m^2 - n^2, 2mn, m^2 + n^2) from Gaussian integers.
;;
;; All statements are exact integer polynomial identities, so they hold
;; for every integer vector, not only for the examples at the end.

(require 'tel)

(tel-type vec (or (vec int int)))

(defun vec-add (u v)
  "Return the vector sum of U and V."
  (pcase u
    (`(vec ,ux ,uy)
     (pcase v
       (`(vec ,vx ,vy) (list 'vec (+ ux vx) (+ uy vy)))))))
(tel-declare vec-add ((u vec) (v vec)) :returns vec)

(defun vec-sub (u v)
  "Return the vector difference U - V."
  (pcase u
    (`(vec ,ux ,uy)
     (pcase v
       (`(vec ,vx ,vy) (list 'vec (- ux vx) (- uy vy)))))))
(tel-declare vec-sub ((u vec) (v vec)) :returns vec)

(defun vec-scale (k v)
  "Return the vector V multiplied by the scalar K."
  (pcase v
    (`(vec ,x ,y) (list 'vec (* k x) (* k y)))))
(tel-declare vec-scale ((k int) (v vec)) :returns vec)

(defun vec-dot (u v)
  "Return the dot product of U and V."
  (pcase u
    (`(vec ,ux ,uy)
     (pcase v
       (`(vec ,vx ,vy) (+ (* ux vx) (* uy vy)))))))
(tel-declare vec-dot ((u vec) (v vec)) :returns int)

(defun vec-cross (u v)
  "Return the signed area of the parallelogram spanned by U and V."
  (pcase u
    (`(vec ,ux ,uy)
     (pcase v
       (`(vec ,vx ,vy) (- (* ux vy) (* uy vx)))))))
(tel-declare vec-cross ((u vec) (v vec)) :returns int)

(defun vec-norm2 (v)
  "Return the squared length of the vector V."
  (vec-dot v v))
(tel-declare vec-norm2 ((v vec)) :returns int)

(defun vec-rot90 (v)
  "Return V rotated counterclockwise by a right angle."
  (pcase v
    (`(vec ,x ,y) (list 'vec (- y) x))))
(tel-declare vec-rot90 ((v vec)) :returns vec)

;;;; Polarization: expanding squares of sums and differences

(tel-theorem vec-norm2-add ((u vec) (v vec))
  :prop (= (vec-norm2 (vec-add u v))
           (+ (+ (vec-norm2 u) (vec-norm2 v))
              (* 2 (vec-dot u v))))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-norm2 vec-add vec-dot)
                  (grind)))))))

(tel-theorem vec-norm2-sub ((u vec) (v vec))
  :prop (= (vec-norm2 (vec-sub u v))
           (- (+ (vec-norm2 u) (vec-norm2 v))
              (* 2 (vec-dot u v))))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-norm2 vec-sub vec-dot)
                  (grind)))))))

;;;; The Pythagorean theorem and its converse

;; If u and v are the legs of a right triangle, with right angle where
;; they meet, then u - v is the hypotenuse vector.
(tel-theorem pythagorean-theorem ((u vec) (v vec))
  :prop (implies (= (vec-dot u v) 0)
                 :then (= (vec-norm2 (vec-sub u v))
                          (+ (vec-norm2 u) (vec-norm2 v))))
  :by ((intro orthogonal)
       (have expanded :from (vec-norm2-sub u v))
       (rw orthogonal :at expanded)
       (simpa expanded)))

(tel-theorem pythagorean-converse ((u vec) (v vec))
  :prop (implies (= (vec-norm2 (vec-sub u v))
                    (+ (vec-norm2 u) (vec-norm2 v)))
                 :then (= (vec-dot u v) 0))
  :by ((intro hypotenuse)
       (have expanded :from (vec-norm2-sub u v))
       (rw hypotenuse :at expanded)
       (grind)))

;;;; Orthogonal decomposition with respect to a fixed vector

(defun vec-scaled-projection (u v)
  "Return (U . V) times U, the projection scaled by |U|^2."
  (vec-scale (vec-dot u v) u))
(tel-declare vec-scaled-projection ((u vec) (v vec)) :returns vec)

(defun vec-orthogonal-part (u v)
  "Return |U|^2 V minus its scaled projection along U."
  (vec-sub (vec-scale (vec-norm2 u) v)
           (vec-scaled-projection u v)))
(tel-declare vec-orthogonal-part ((u vec) (v vec)) :returns vec)

(tel-theorem vec-orthogonal-part-is-orthogonal ((u vec) (v vec))
  :prop (= (vec-dot u (vec-orthogonal-part u v)) 0)
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-orthogonal-part vec-scaled-projection
                        vec-sub vec-scale vec-dot vec-norm2)
                  (grind)))))))

(tel-theorem vec-scaled-projection-orthogonal-part ((u vec) (v vec))
  :prop (= (vec-dot (vec-scaled-projection u v)
                    (vec-orthogonal-part u v))
           0)
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-orthogonal-part vec-scaled-projection
                        vec-sub vec-scale vec-dot vec-norm2)
                  (grind)))))))

(tel-theorem vec-orthogonal-decomposition ((u vec) (v vec))
  :prop (equal (vec-add (vec-scaled-projection u v)
                        (vec-orthogonal-part u v))
               (vec-scale (vec-norm2 u) v))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-orthogonal-part vec-scaled-projection
                        vec-add vec-sub vec-scale vec-dot vec-norm2)
                  (grind)))))))

;; Applying the Pythagorean theorem to the orthogonal decomposition gives
;; the usual theorem that the squared length splits into the squares of
;; the projection and the perpendicular component.
(tel-theorem orthogonal-decomposition-pythagorean ((u vec) (v vec))
  :prop (= (vec-norm2 (vec-add (vec-scaled-projection u v)
                               (vec-orthogonal-part u v)))
           (+ (vec-norm2 (vec-scaled-projection u v))
              (vec-norm2 (vec-orthogonal-part u v))))
  :by ((have expanded :from
             (vec-norm2-add (vec-scaled-projection u v)
                            (vec-orthogonal-part u v)))
       (have orthogonal :from
             (vec-scaled-projection-orthogonal-part u v))
       (rw orthogonal :at expanded)
       (simpa expanded)))

(tel-theorem vec-norm2-scale ((k int) (v vec))
  :prop (= (vec-norm2 (vec-scale k v))
           (* (* k k) (vec-norm2 v)))
  :by ((cases v ((vec x y)
        (simp vec-norm2 vec-scale vec-dot)
        (grind)))))

;;;; Gram determinant, Lagrange identity and Cauchy-Schwarz

(tel-theorem lagrange-identity ((u vec) (v vec))
  :prop (= (* (vec-norm2 u) (vec-norm2 v))
           (+ (* (vec-dot u v) (vec-dot u v))
              (* (vec-cross u v) (vec-cross u v))))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-norm2 vec-dot vec-cross)
                  (grind)))))))

(tel-theorem int-square-nonnegative ((x int))
  :prop (<= 0 (* x x))
  :by ((by-cases nonnegative (<= 0 x)
         (t (have h (<= 0 (* x x))
                   :by (lean "exact Int.mul_nonneg (by omega) (by omega)"))
            (exact h))
         (nil (have h (<= 0 (* x x))
                    :by (lean "exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)"))
              (exact h)))))

(tel-theorem vec-cauchy-schwarz ((u vec) (v vec))
  :prop (<= (* (vec-dot u v) (vec-dot u v))
            (* (vec-norm2 u) (vec-norm2 v)))
  :by ((have lagrange :from (lagrange-identity u v))
       (have square (<= 0 (* (vec-cross u v) (vec-cross u v)))
             :by (exact (int-square-nonnegative (vec-cross u v))))
       (grind)))

;;;; The quarter-turn is an orthogonal transformation

(tel-theorem vec-rot90-dot ((u vec) (v vec))
  :prop (= (vec-dot (vec-rot90 u) (vec-rot90 v))
           (vec-dot u v))
  :by ((cases u ((vec ux uy)
        (cases v ((vec vx vy)
                  (simp vec-rot90 vec-dot)
                  (grind)))))))

(tel-theorem vec-rot90-norm2 ((v vec))
  :prop (= (vec-norm2 (vec-rot90 v)) (vec-norm2 v))
  :by ((simp vec-norm2)
       (rw (vec-rot90-dot v v))))

(tel-theorem vec-rot90-twice ((v vec))
  :prop (equal (vec-rot90 (vec-rot90 v))
               (vec-scale (- 1) v))
  :by ((cases v ((vec x y)
        (simp vec-rot90 vec-scale)))))

(tel-theorem vec-rot90-perpendicular ((v vec))
  :prop (= (vec-dot v (vec-rot90 v)) 0)
  :by ((cases v ((vec x y)
        (simp vec-rot90 vec-dot)
        (grind)))))

;;;; Complex numbers and Pythagorean triples

(tel-type cplx (or (cplx int int)))

(defun cplx-mul (z w)
  "Return the product of the Gaussian integers Z and W."
  (pcase z
    (`(cplx ,zr ,zi)
     (pcase w
       (`(cplx ,wr ,wi)
        (list 'cplx (- (* zr wr) (* zi wi))
              (+ (* zr wi) (* zi wr))))))))
(tel-declare cplx-mul ((z cplx) (w cplx)) :returns cplx)

(defun cplx-norm2 (z)
  "Return the squared complex modulus of Z."
  (pcase z
    (`(cplx ,r ,i) (+ (* r r) (* i i)))))
(tel-declare cplx-norm2 ((z cplx)) :returns int)

(tel-theorem cplx-norm2-mul ((z cplx) (w cplx))
  :prop (= (cplx-norm2 (cplx-mul z w))
           (* (cplx-norm2 z) (cplx-norm2 w)))
  :by ((cases z ((cplx zr zi)
        (cases w ((cplx wr wi)
                  (simp cplx-norm2 cplx-mul)
                  (grind)))))))

;; Squaring z = m + ni gives (m^2 - n^2) + 2mn i.  Because the squared
;; norm is multiplicative, its squared norm is (m^2 + n^2)^2, which is the
;; Pythagorean identity for the integer legs m^2 - n^2 and 2mn.
(tel-theorem gaussian-pythagorean-triple ((m int) (n int))
  :prop (= (+ (* (- (* m m) (* n n)) (- (* m m) (* n n)))
              (* (* 2 m n) (* 2 m n)))
           (* (+ (* m m) (* n n)) (+ (* m m) (* n n))))
  :by ((have multiplicativity :from
             (cplx-norm2-mul (list 'cplx m n) (list 'cplx m n)))
       (simp cplx-norm2 cplx-mul :at multiplicativity)
       (grind)))

;;;; Concrete checks

(tel-theorem pythagorean-examples ()
  :prop (and (= (vec-dot (list 'vec 3 0) (list 'vec 0 4)) 0)
             (= (vec-norm2 (list 'vec 3 -4)) 25)
             (= (+ (vec-norm2 (list 'vec 3 0))
                   (vec-norm2 (list 'vec 0 4)))
                25)
             (= (vec-dot (list 'vec 3 4) (list 'vec -4 3)) 0)
             (= (vec-norm2 (list 'vec 3 4)) 25)
             (= (vec-norm2 (list 'vec -4 3)) 25)
             (= (vec-norm2 (vec-sub (list 'vec 3 4)
                                    (list 'vec -4 3)))
                50)
             (= (vec-norm2 (vec-rot90 (list 'vec 3 4))) 25)
             (= (+ (* (- (* 2 2) (* 1 1)) (- (* 2 2) (* 1 1)))
                   (* (* 2 2 1) (* 2 2 1)))
                (* (+ (* 2 2) (* 1 1)) (+ (* 2 2) (* 1 1))))
             (= (+ (* 3 3) (* 4 4)) (* 5 5))
             (= (+ (* 5 5) (* 12 12)) (* 13 13)))
  :by (decide))

;;; pythagorean-theorem.el ends here
