;;; sum-squares.el --- Sum of the first N squares -*- lexical-binding: t; -*-

;; Graham, Knuth and Patashnik, Concrete Mathematics (sums of squares,
;; and the closed forms of simple recurrences):
;;
;;       1^2 + 2^2 + ... + n^2 = n(n + 1)(2n + 1) / 6.
;;
;; The statement below clears the denominator, by induction on n.

(require 'tel)

(defun sum-squares (n)
  "Return 1^2 + 2^2 + ... + N^2."
  (if (= n 0)
      0
    (+ (* n n) (sum-squares (- n 1)))))
(tel-declare sum-squares ((n nat)) :returns nat :termination-by n)

(tel-theorem sum-squares-formula ((n nat))
  :prop (= (* 6 (sum-squares n)) (* n (+ n 1) (+ (* 2 n) 1)))
  :by (induction n
        (zero (simp sum-squares))
        ((succ n ih)
         (rw sum-squares)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (grind *))))

;;; sum-squares.el ends here
