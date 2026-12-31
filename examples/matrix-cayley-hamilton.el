;;; matrix-cayley-hamilton.el --- The Cayley-Hamilton theorem for 2x2 matrices -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; For every 2x2 matrix A, Cayley-Hamilton says
;;
;;     A^2 - trace(A) A + det(A) I = 0.
;;
;; We prove exactly that identity here, with matrix addition, scalar
;; multiplication and the zero matrix.  It is the model case of the
;; theorem that every square matrix satisfies its own characteristic
;; polynomial.

(require 'tel)

(tel-type mat2 (or (mat2 int int int int)))

(defun mat2-add (m n)
  "Return the sum of the 2x2 matrices M and N."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (pcase n
       (`(mat2 ,e ,f ,g ,h)
        (list 'mat2 (+ a e) (+ b f) (+ c g) (+ d h)))))))
(tel-declare mat2-add ((m mat2) (n mat2)) :returns mat2)

(defun mat2-scale (k m)
  "Return the scalar multiple K * M of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (list 'mat2 (* k a) (* k b) (* k c) (* k d)))))
(tel-declare mat2-scale ((k int) (m mat2)) :returns mat2)

(defun mat2-mul (m n)
  "Return the product of the 2x2 matrices M and N."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (pcase n
       (`(mat2 ,e ,f ,g ,h)
        (list 'mat2 (+ (* a e) (* b g)) (+ (* a f) (* b h))
              (+ (* c e) (* d g)) (+ (* c f) (* d h))))))))
(tel-declare mat2-mul ((m mat2) (n mat2)) :returns mat2)

(defun mat2-trace (m)
  "Return the trace of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,_ ,_ ,d) (+ a d))))
(tel-declare mat2-trace ((m mat2)) :returns int)

(defun mat2-det (m)
  "Return the determinant of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d) (- (* a d) (* b c)))))
(tel-declare mat2-det ((m mat2)) :returns int)

(defun mat2-identity ()
  "Return the 2x2 identity matrix."
  (list 'mat2 1 0 0 1))
(tel-declare mat2-identity () :returns mat2)

(defun mat2-zero ()
  "Return the 2x2 zero matrix."
  (list 'mat2 0 0 0 0))
(tel-declare mat2-zero () :returns mat2)

(tel-theorem mat2-cayley-hamilton ((m mat2))
  :prop (equal (mat2-add (mat2-mul m m)
                         (mat2-add (mat2-scale (- (mat2-trace m)) m)
                                   (mat2-scale (mat2-det m)
                                               (mat2-identity))))
               (mat2-zero))
  :by ((cases m ((mat2 a b c d)
        (simp mat2-add mat2-scale mat2-mul mat2-trace mat2-det
              mat2-identity mat2-zero)
        (grind)))))

(tel-theorem mat2-cayley-hamilton-example ()
  :prop (and (equal (mat2-add (mat2-mul (list 'mat2 1 2 3 4)
                                        (list 'mat2 1 2 3 4))
                              (mat2-add (mat2-scale (- (mat2-trace (list 'mat2 1 2 3 4)))
                                                    (list 'mat2 1 2 3 4))
                                        (mat2-scale (mat2-det (list 'mat2 1 2 3 4))
                                                    (mat2-identity))))
                    (mat2-zero))
             (equal (mat2-mul (list 'mat2 1 2 3 4)
                              (list 'mat2 5 6 7 8))
                    (list 'mat2 19 22 43 50)))
  :by (decide))

;;; matrix-cayley-hamilton.el ends here
