;;; matrix-determinant.el --- The determinant of a 2x2 matrix -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; We prove the two central identities of the 2x2 determinant: it is
;; multiplicative, det(AB) = det(A) det(B), and applying a matrix twice
;; multiplies determinants by the square.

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

(defun mat2-det (m)
  "Return the determinant of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d) (- (* a d) (* b c)))))
(tel-declare mat2-det ((m mat2)) :returns int)

(defun mat2-identity ()
  "Return the 2x2 identity matrix."
  (list 'mat2 1 0 0 1))
(tel-declare mat2-identity () :returns mat2)

(tel-theorem mat2-det-mul ((a mat2) (b mat2))
  :prop (= (mat2-det (mat2-mul a b))
           (* (mat2-det a) (mat2-det b)))
  :by ((cases a ((mat2 a1 a2 a3 a4)
        (cases b ((mat2 b1 b2 b3 b4)
                  (simp mat2-det mat2-mul)
                  (grind)))))))

(tel-theorem mat2-det-identity ()
  :prop (= (mat2-det (mat2-identity)) 1)
  :by (decide))

(tel-theorem mat2-det-square ((a mat2) (b mat2))
  :prop (= (mat2-det (mat2-mul a (mat2-mul b (mat2-mul a b))))
           (* (mat2-det a) (mat2-det a)
              (mat2-det b) (mat2-det b)))
  :by ((simp mat2-det-mul)
       (grind)))

(tel-theorem mat2-det-example ()
  :prop (and (= (mat2-det (list 'mat2 1 2 3 4)) -2)
             (= (mat2-det (mat2-mul (list 'mat2 1 2 3 4)
                                    (list 'mat2 5 6 7 8)))
                4)
             (equal (mat2-identity) (list 'mat2 1 0 0 1)))
  :by (decide))

;;; matrix-determinant.el ends here
