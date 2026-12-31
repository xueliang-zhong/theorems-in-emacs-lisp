;;; matrix-transpose.el --- The transpose of a 2x2 integer matrix -*- lexical-binding: t; -*-

;; A 2x2 matrix is represented as the variant (mat2 a b c d), meaning
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; The transpose swaps the off-diagonal entries.  We prove that transpose
;; is an involution, that it preserves the trace and determinant, and that
;; it turns a product around: (A B)^T = B^T A^T.

(require 'tel)

(tel-type mat2 (or (mat2 int int int int)))

(defun mat2-transpose (m)
  "Return the transpose of the 2x2 matrix M."
  (pcase m
    (`(mat2 ,a ,b ,c ,d) (list 'mat2 a c b d))))
(tel-declare mat2-transpose ((m mat2)) :returns mat2)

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

(defun mat2-mul (m n)
  "Return the product of the 2x2 matrices M and N."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (pcase n
       (`(mat2 ,e ,f ,g ,h)
        (list 'mat2 (+ (* a e) (* b g)) (+ (* a f) (* b h))
              (+ (* c e) (* d g)) (+ (* c f) (* d h))))))))
(tel-declare mat2-mul ((m mat2) (n mat2)) :returns mat2)

(tel-theorem mat2-transpose-involution ((m mat2))
  :prop (equal (mat2-transpose (mat2-transpose m)) m)
  :by ((cases m ((mat2 a b c d) (simp mat2-transpose)))))

(tel-theorem mat2-trace-transpose ((m mat2))
  :prop (= (mat2-trace (mat2-transpose m)) (mat2-trace m))
  :by ((cases m ((mat2 a b c d) (simp mat2-trace mat2-transpose)))))

(tel-theorem mat2-det-transpose ((m mat2))
  :prop (= (mat2-det (mat2-transpose m)) (mat2-det m))
  :by ((cases m ((mat2 a b c d) (simp mat2-det mat2-transpose) (omega)))))

(tel-theorem mat2-transpose-mul ((m mat2) (n mat2))
  :prop (equal (mat2-transpose (mat2-mul m n))
               (mat2-mul (mat2-transpose n) (mat2-transpose m)))
  :by ((cases m ((mat2 a b c d)
        (cases n ((mat2 e f g h)
                  (simp mat2-transpose mat2-mul)
                  (grind)))))))

(tel-theorem mat2-transpose-examples ()
  :prop (and (= (mat2-trace (list 'mat2 1 2 3 4)) 5)
             (= (mat2-det (list 'mat2 1 2 3 4)) -2)
             (equal (mat2-transpose (list 'mat2 1 2 3 4))
                    (list 'mat2 1 3 2 4))
             (equal (mat2-mul (list 'mat2 1 2 3 4)
                              (list 'mat2 5 6 7 8))
                    (list 'mat2 19 22 43 50)))
  :by (decide))

;;; matrix-transpose.el ends here
