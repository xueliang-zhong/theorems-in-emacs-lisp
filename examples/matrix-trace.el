;;; matrix-trace.el --- Properties of the trace of 2x2 matrices -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; The trace is the sum of the diagonal entries.  It is invariant under
;; transposition, and it is cyclic: trace(AB) = trace(BA).  The latter is
;; the 2x2 case of the famous cyclic property of the matrix trace.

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

(defun mat2-mul (m n)
  "Return the product of the 2x2 matrices M and N."
  (pcase m
    (`(mat2 ,a ,b ,c ,d)
     (pcase n
       (`(mat2 ,e ,f ,g ,h)
        (list 'mat2 (+ (* a e) (* b g)) (+ (* a f) (* b h))
              (+ (* c e) (* d g)) (+ (* c f) (* d h))))))))
(tel-declare mat2-mul ((m mat2) (n mat2)) :returns mat2)

(tel-theorem mat2-trace-transpose ((m mat2))
  :prop (= (mat2-trace (mat2-transpose m)) (mat2-trace m))
  :by ((cases m ((mat2 a b c d)
        (simp mat2-trace mat2-transpose)))))

(tel-theorem mat2-trace-cyclic ((a mat2) (b mat2))
  :prop (= (mat2-trace (mat2-mul a b))
           (mat2-trace (mat2-mul b a)))
  :by ((cases a ((mat2 a1 a2 a3 a4)
        (cases b ((mat2 b1 b2 b3 b4)
                  (simp mat2-trace mat2-mul)
                  (grind)))))))

(tel-theorem mat2-trace-identity ()
  :prop (= (mat2-trace (list 'mat2 1 0 0 1)) 2)
  :by (decide))

(tel-theorem mat2-trace-example ()
  :prop (and (= (mat2-trace (mat2-mul (list 'mat2 1 2 3 4)
                                      (list 'mat2 5 6 7 8)))
                69)
             (equal (mat2-mul (list 'mat2 1 2 3 4)
                              (list 'mat2 5 6 7 8))
                    (list 'mat2 19 22 43 50)))
  :by (decide))

;;; matrix-trace.el ends here
