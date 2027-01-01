;;; ramanujan-cubic-identity.el --- Ramanujan's cubic three-cube identity -*- lexical-binding: t; -*-

;; Ramanujan's cubic identity gives a parametric family of solutions of
;; x^3 + y^3 + z^3 = w^3:
;;
;;   x = 3a^2 + 5ab - 5b^2
;;   y = 4a^2 - 4ab + 6b^2
;;   z = 5a^2 - 5ab - 3b^2
;;   w = 6a^2 - 4ab + 4b^2
;;
;; For all integers a and b, x^3 + y^3 + z^3 = w^3.  For a = 1, b = 0
;; it gives 3^3 + 4^3 + 5^3 = 6^3 (27 + 64 + 125 = 216).

(require 'tel)

(tel-type cube-basis (or (cube-basis int int int int)))

(defun ramanujan-cube (x)
  "Return the integer cube of X."
  (* x x x))
(tel-declare ramanujan-cube ((x int)) :returns int)

(defun ramanujan-basis (a b)
  "Return the four integer bases (x y z w) of Ramanujan's cubic identity."
  (list 'cube-basis
        (+ (* 3 a a) (* 5 a b) (- (* 5 b b)))
        (+ (* 4 a a) (- (* 4 a b)) (* 6 b b))
        (+ (* 5 a a) (- (* 5 a b)) (- (* 3 b b)))
        (+ (* 6 a a) (- (* 4 a b)) (* 4 b b))))
(tel-declare ramanujan-basis ((a int) (b int)) :returns cube-basis)

(defun ramanujan-cube-sum (a b)
  "Return x^3 + y^3 + z^3 from Ramanujan's basis for A and B."
  (pcase (ramanujan-basis a b)
    (`(cube-basis ,x ,y ,z ,_)
     (+ (ramanujan-cube x) (ramanujan-cube y) (ramanujan-cube z)))))
(tel-declare ramanujan-cube-sum ((a int) (b int)) :returns int)

(defun ramanujan-cube-fourth (a b)
  "Return w^3 from Ramanujan's basis for A and B."
  (pcase (ramanujan-basis a b)
    (`(cube-basis ,_ ,_ ,_ ,w)
     (ramanujan-cube w))))
(tel-declare ramanujan-cube-fourth ((a int) (b int)) :returns int)

(tel-theorem ramanujan-cubic-identity ((a int) (b int))
  :prop (= (ramanujan-cube-sum a b) (ramanujan-cube-fourth a b))
  :by ((simp ramanujan-cube-sum ramanujan-cube-fourth ramanujan-basis ramanujan-cube)
       (grind)))

(tel-theorem ramanujan-cubic-example ()
  :prop (and (equal (ramanujan-basis 1 0) (list 'cube-basis 3 4 5 6))
             (= (+ (ramanujan-cube 3) (ramanujan-cube 4) (ramanujan-cube 5))
                (ramanujan-cube 6))
             (= (+ (ramanujan-cube 3) (ramanujan-cube 4) (ramanujan-cube 5)) 216))
  :by (decide))

;;; ramanujan-cubic-identity.el ends here
