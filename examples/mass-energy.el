;;; mass-energy.el --- Einstein's E = mc^2 in an integer model -*- lexical-binding: t; -*-

;; Physics is not a branch of arithmetic, so tel cannot prove a law of
;; nature.  This file formalizes the rest-energy formula E = mc^2 for
;; integer mass m and integer light speed c, and proves its algebraic
;; consequences.  With m in kilograms and c in metres per second, the
;; result is in joules.

(require 'tel)

(defun rest-energy (m c)
  "Return the rest energy E = m c^2 of mass M with light speed C."
  (* m (expt c 2)))
(tel-declare rest-energy ((m nat) (c nat)) :returns nat)

(tel-theorem energy-is-mc-squared ((m nat) (c nat))
  :prop (= (rest-energy m c) (* m c c))
  :by ((simp rest-energy) (grind)))

(tel-theorem energy-additive ((m1 nat) (m2 nat) (c nat))
  :prop (= (rest-energy (+ m1 m2) c)
           (+ (rest-energy m1 c) (rest-energy m2 c)))
  :by ((simp rest-energy) (grind)))

(tel-theorem energy-scales-with-c-squared ((m nat) (c nat) (k nat))
  :prop (= (rest-energy m (* k c))
           (* (* k k) (rest-energy m c)))
  :by ((simp rest-energy) (grind)))

;; One kilogram with c = 299792458 m/s has about 8.99e16 joules of rest
;; energy.  This is an exact integer calculation in the model.
(tel-theorem one-kilogram-rest-energy ()
  :prop (= (rest-energy 1 299792458) 89875517873681764)
  :by (decide))

;;; mass-energy.el ends here
