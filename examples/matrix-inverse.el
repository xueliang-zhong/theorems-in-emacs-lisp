;;; matrix-inverse.el --- The adjugate and inverse of a 2x2 matrix -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; Its adjugate is
;;
;;     [  d  -b ]
;;     [ -c   a ].
;;
;; We prove the famous two-sided adjugate identity
;;
;;     A adj(A) = adj(A) A = det(A) I,
;;
;; which over the integers gives an inverse without division whenever
;; det(A) = 1: such a matrix is unimodular.

(require 'tel)

(tel-type mat2 (or (mat2 int int int int)))

(defun mat2-mul (m n)
  "Return the product of the 2x2 matrices M and N."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (pcase n
       (`(mat2 ,e ,f ,g ,h)
        (list 'mat2 (+ (* a e) (* b g)) (+ (* a f) (* b h))
              (+ (* c e) (* d g)) (+ (* c f) (* d h))))))))
(tel-declare mat2-mul ((m mat2) (n mat2)) :returns mat2)

(defun mat2-scale (k m)
  "Return the scalar multiple K * M of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (list 'mat2 (* k a) (* k b) (* k c) (* k d)))))
(tel-declare mat2-scale ((k int) (m mat2)) :returns mat2)

(defun mat2-det (m)
  "Return the determinant of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d) (- (* a d) (* b c)))))
(tel-declare mat2-det ((m mat2)) :returns int)

(defun mat2-adjugate (m)
  "Return the adjugate of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (list 'mat2 d (- b) (- c) a))))
(tel-declare mat2-adjugate ((m mat2)) :returns mat2)

(defun mat2-identity ()
  "Return the 2x2 identity matrix."
  (list 'mat2 1 0 0 1))
(tel-declare mat2-identity () :returns mat2)

(tel-theorem mat2-mul-adjugate ((m mat2))
  :prop (equal (mat2-mul m (mat2-adjugate m))
               (mat2-scale (mat2-det m) (mat2-identity)))
  :by ((cases m ((mat2 a b c d)
        (simp mat2-mul mat2-adjugate mat2-scale mat2-det mat2-identity)
        (grind)))))

(tel-theorem mat2-adjugate-mul ((m mat2))
  :prop (equal (mat2-mul (mat2-adjugate m) m)
               (mat2-scale (mat2-det m) (mat2-identity)))
  :by ((cases m ((mat2 a b c d)
        (simp mat2-mul mat2-adjugate mat2-scale mat2-det mat2-identity)
        (grind)))))

(tel-theorem mat2-unimodular-inverse ((m mat2))
  :prop (implies (= (mat2-det m) 1) :then
                (and (equal (mat2-mul m (mat2-adjugate m)) (mat2-identity))
                     (equal (mat2-mul (mat2-adjugate m) m) (mat2-identity))))
  :by ((intro h)
       (have right (equal (mat2-mul m (mat2-adjugate m))
                          (mat2-identity))
             :by (grind mat2-mul-adjugate mat2-scale mat2-identity))
       (have left (equal (mat2-mul (mat2-adjugate m) m)
                         (mat2-identity))
             :by (grind mat2-adjugate-mul mat2-scale mat2-identity))
       (grind)))

(tel-theorem mat2-adjugate-example ()
  :prop (and (equal (mat2-adjugate (list 'mat2 1 2 3 4))
                    (list 'mat2 4 -2 -3 1))
             (equal (mat2-mul (list 'mat2 1 2 3 4)
                              (mat2-adjugate (list 'mat2 1 2 3 4)))
                    (list 'mat2 -2 0 0 -2)))
  :by (decide))

;;; matrix-inverse.el ends here
