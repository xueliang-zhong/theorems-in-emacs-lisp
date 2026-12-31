;;; josephus.el --- Josephus problem survivor at a power of two -*- lexical-binding: t; -*-

;; Graham, Knuth and Patashnik, Concrete Mathematics, Section 1.3:
;; J(1) = 1, J(2n) = 2J(n) - 1, J(2n + 1) = 2J(n) + 1.
;; Their closed form, for n = 2^m + r with 0 <= r < 2^m, is
;;
;;          J(n) = 2r + 1.
;;
;; In particular J(2^m) = 1 for every m.  This file proves that famous
;; power-of-two case directly from the recurrence defining the survivor.

(require 'tel)

(defun pow2 (m)
  "Return 2^M."
  (if (= m 0)
      1
    (* 2 (pow2 (- m 1)))))
(tel-declare pow2 ((m nat)) :returns nat :termination-by m)

(defun josephus (n)
  "Return the survivor number in the Josephus problem with N people."
  (if (<= n 1)
      1
    (if (= (% n 2) 0)
        (max 0 (- (* 2 (josephus (/ n 2))) 1))
      (+ 1 (* 2 (josephus (/ n 2)))))))
(tel-declare josephus ((n nat)) :returns nat :termination-by n)

(tel-theorem pow2-positive ((m nat))
  :prop (> (pow2 m) 0)
  :by (induction m
        (zero (simp pow2))
        ((succ m ih)
         (rw pow2)
         (grind *))))

(tel-theorem josephus-power-of-two ((m nat))
  :prop (= (josephus (pow2 m)) 1)
  :by (induction m
        (zero (simp pow2 josephus))
        ((succ m ih)
         (rw pow2)
         (simp)
         (have pos :from (pow2-positive m))
         (have ngt (not (<= (* 2 (pow2 m)) 1)) :by (omega))
         (rw (josephus (* 2 (pow2 m))))
         (have neven (= (% (* 2 (pow2 m)) 2) 0) :by (omega))
         (simp neven)
         (intro hgt)
         (rw ih))))

;;; josephus.el ends here
