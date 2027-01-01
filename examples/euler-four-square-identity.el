;;; euler-four-square-identity.el --- Euler's four-square identity -*- lexical-binding: t; -*-

;; Euler's four-square identity says that the product of two sums of four
;; squares is again a sum of four squares.  With Hamilton's quaternions
;; q = a + bi + cj + dk and r = e + fi + gj + hk, the product q*r has
;;
;;   real part   ae - bf - cg - dh,
;;   i part      af + be + ch - dg,
;;   j part      ag + ce - bh + df,
;;   k part      ah + de + bg - cf,
;;
;; and the identity is exactly multiplicativity of the squared norm:
;;
;;   (a^2+b^2+c^2+d^2)(e^2+f^2+g^2+h^2) = A^2+B^2+C^2+D^2.
;;
;; `quat-mul' computes the representation of the product from the two
;; representations.  For example (1,1,1,0) has norm 3 and (2,1,0,0) has
;; norm 5, and their product (1,3,2,-1) has norm 15 = 1+9+4+1.

(require 'tel)

(tel-type quat (or (quat int int int int)))

(defun quat-mul (q r)
  "Return the Hamilton product of the quaternions Q and R."
  (pcase q
    (`(quat ,a ,b ,c ,d)
     (pcase r
       (`(quat ,e ,f ,g ,h)
        (list 'quat
              (- (* a e) (* b f) (* c g) (* d h))
              (+ (* a f) (* b e) (* c h) (- (* d g)))
              (+ (* a g) (* c e) (- (* b h)) (* d f))
              (+ (* a h) (* d e) (* b g) (- (* c f)))))))))
(tel-declare quat-mul ((q quat) (r quat)) :returns quat)

(defun quat-norm2 (q)
  "Return the squared norm of the quaternion Q."
  (pcase q
    (`(quat ,a ,b ,c ,d)
     (+ (* a a) (* b b) (* c c) (* d d)))))
(tel-declare quat-norm2 ((q quat)) :returns int)

(tel-theorem euler-four-square-identity ((q quat) (r quat))
  :prop (= (quat-norm2 (quat-mul q r))
           (* (quat-norm2 q) (quat-norm2 r)))
  :by ((cases q ((quat a b c d)
        (cases r ((quat e f g h)
                  (simp quat-norm2 quat-mul)
                  (grind)))))))

(tel-theorem euler-four-square-example ()
  :prop (and (equal (quat-mul (list 'quat 1 1 1 0)
                              (list 'quat 2 1 0 0))
                    (list 'quat 1 3 2 -1))
             (= (quat-norm2 (list 'quat 1 3 2 -1)) 15)
             (= (* (quat-norm2 (list 'quat 1 1 1 0))
                   (quat-norm2 (list 'quat 2 1 0 0)))
                15))
  :by (decide))

;;; euler-four-square-identity.el ends here
