;;; sum-odd-squares.el --- The sum of the first N odd numbers is N^2 -*- lexical-binding: t; -*-

;; A classic induction: adding the next odd number 2n + 1 to n^2 gives
;; (n + 1)^2.  The proof uses only natural-number arithmetic.

(require 'tel)

(defun sum-odd-numbers (n)
  "Return 1 + 3 + ... + (2N - 1)."
  (declare (ftype (function (natnum) natnum)))
  (if (= n 0)
      0
    (+ (+ (* 2 (- n 1)) 1) (sum-odd-numbers (- n 1)))))
(tel-declare sum-odd-numbers ((n nat)) nat :termination-by n)

(tel-theorem sum-of-odd-numbers ((n nat))
  :prop (= (sum-odd-numbers n) (* n n))
  :by (induction n
        (zero (simp sum-odd-numbers))
        ((succ n ih)
         (rw sum-odd-numbers)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (rw ih)
         (grind *))))

;;; sum-odd-squares.el ends here
