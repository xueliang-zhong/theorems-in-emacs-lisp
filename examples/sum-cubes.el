;;; sum-cubes.el --- Sum of the first N cubes -*- lexical-binding: t; -*-

;; Graham, Knuth and Patashnik, Concrete Mathematics (power sums):
;;
;;       1^3 + 2^3 + ... + n^3 = (n(n + 1)/2)^2.
;;
;; We state the integer identity without division:
;;       4 * sum_cubes(n) = (n * (n + 1))^2.

(require 'tel)

(defun sum-cubes (n)
  "Return 1^3 + 2^3 + ... + N^3."
  (if (= n 0)
      0
    (+ (* n n n) (sum-cubes (- n 1)))))
(tel-declare sum-cubes ((n nat)) :returns nat :termination-by n)

(tel-theorem sum-cubes-formula ((n nat))
  :prop (= (* 4 (sum-cubes n)) (* (* n (+ n 1)) (* n (+ n 1))))
  :by (induction n
        (zero (simp sum-cubes))
        ((succ n ih)
         (rw sum-cubes)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (grind *))))

;;; sum-cubes.el ends here
