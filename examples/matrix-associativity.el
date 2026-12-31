;;; matrix-associativity.el --- 2x2 matrix multiplication is associative -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; We prove that multiplication is associative, that the identity matrix
;; is a two-sided identity, and that multiplication is not commutative.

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

(defun mat2-identity ()
  "Return the 2x2 identity matrix."
  (list 'mat2 1 0 0 1))
(tel-declare mat2-identity () :returns mat2)

(tel-theorem mat2-mul-associative ((a mat2) (b mat2) (c mat2))
  :prop (equal (mat2-mul (mat2-mul a b) c)
               (mat2-mul a (mat2-mul b c)))
  :by ((cases a ((mat2 a1 a2 a3 a4)
        (cases b ((mat2 b1 b2 b3 b4)
         (cases c ((mat2 c1 c2 c3 c4)
                   (simp mat2-mul)
                   (grind)))))))))

(tel-theorem mat2-mul-left-identity ((m mat2))
  :prop (equal (mat2-mul (mat2-identity) m) m)
  :by ((cases m ((mat2 a b c d)
        (simp mat2-mul mat2-identity)))))

(tel-theorem mat2-mul-right-identity ((m mat2))
  :prop (equal (mat2-mul m (mat2-identity)) m)
  :by ((cases m ((mat2 a b c d)
        (simp mat2-mul mat2-identity)))))

(tel-theorem mat2-mul-not-commutative ()
  :prop (not (equal (mat2-mul (list 'mat2 0 1 1 0)
                              (list 'mat2 1 0 0 0))
                    (mat2-mul (list 'mat2 1 0 0 0)
                              (list 'mat2 0 1 1 0))))
  :by (decide))

(tel-theorem mat2-mul-example ()
  :prop (equal (mat2-mul (list 'mat2 1 2 3 4)
                         (list 'mat2 5 6 7 8))
               (list 'mat2 19 22 43 50))
  :by (decide))

;;; matrix-associativity.el ends here
