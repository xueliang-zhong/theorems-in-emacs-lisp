;;; matrix-power.el --- Powers of matrices and the Fibonacci Q-matrix -*- lexical-binding: t; -*-

;; A 2x2 integer matrix is written (mat2 a b c d):
;;
;;     [ a  b ]
;;     [ c  d ].
;;
;; We prove that the determinant of the N-th power of a matrix is the
;; N-th power of its determinant.  As the classical application, the
;; Fibonacci Q-matrix
;;
;;     Q = [ 1  1 ]
;;         [ 1  0 ]
;;
;; has det(Q) = -1, so every power Q^N is unimodular: det(Q^N) = (-1)^N,
;; which is always 1 or -1.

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

(defun mat2-power (m n)
  "Return the N-th power of the 2x2 matrix M."
  (if (= n 0)
      (mat2-identity)
    (mat2-mul m (mat2-power m (- n 1)))))
(tel-declare mat2-power ((m mat2) (n nat)) :returns mat2
  :termination-by n)

(tel-theorem mat2-det-mul ((a mat2) (b mat2))
  :prop (= (mat2-det (mat2-mul a b))
           (* (mat2-det a) (mat2-det b)))
  :by ((cases a ((mat2 a1 a2 a3 a4)
        (cases b ((mat2 b1 b2 b3 b4)
                  (simp mat2-det mat2-mul)
                  (grind)))))))

(tel-theorem mat2-det-power ((m mat2) (n nat))
  :prop (= (mat2-det (mat2-power m n))
           (expt (mat2-det m) n))
  :by (induction n
        (zero (simp mat2-power mat2-det mat2-identity))
        ((succ k ih)
         (rw mat2-power)
         (simp)
         (rw mat2-det-mul)
         (rw ih)
         (rw (lean "Int.pow_succ"))
         (grind))))

(tel-theorem mat2-det-power-example ()
  :prop (and (= (mat2-det (mat2-power (list 'mat2 1 2 3 4) 2)) 4)
             (= (mat2-det (mat2-power (list 'mat2 1 2 3 4) 3)) -8)
             (equal (mat2-identity) (list 'mat2 1 0 0 1)))
  :by (decide))

(defun fibonacci-q ()
  "Return the Fibonacci Q-matrix."
  (list 'mat2 1 1 1 0))
(tel-declare fibonacci-q () :returns mat2)

(tel-theorem fibonacci-q-det ()
  :prop (and (= (mat2-det (fibonacci-q)) -1)
             (equal (mat2-mul (fibonacci-q) (fibonacci-q))
                    (list 'mat2 2 1 1 1)))
  :by (decide))

(tel-theorem fibonacci-q-power-det ((n nat))
  :prop (= (mat2-det (mat2-power (fibonacci-q) n))
           (expt -1 n))
  :by ((simp mat2-det-power fibonacci-q-det)))

(tel-theorem expt-neg-one-unimodular ((n nat))
  :prop (or (= (expt -1 n) 1) (= (expt -1 n) -1))
  :by (induction n
        (zero (decide))
        ((succ k ih)
         (rw (lean "Int.pow_succ"))
         (grind))))

(tel-theorem fibonacci-q-power-unimodular ((n nat))
  :prop (or (= (mat2-det (mat2-power (fibonacci-q) n)) 1)
            (= (mat2-det (mat2-power (fibonacci-q) n)) -1))
  :by ((simp mat2-det-power fibonacci-q-det)
       (grind expt-neg-one-unimodular)))

;;; matrix-power.el ends here
