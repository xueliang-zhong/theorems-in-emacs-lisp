;;; fibonacci-sum.el --- A Fibonacci summation identity -*- lexical-binding: t; -*-

;; Let F(0) = 0, F(1) = 1, and F(n) = F(n - 1) + F(n - 2).
;; Then F(0) + F(1) + ... + F(n) + 1 = F(n + 2).

(require 'tel)

(defun fibonacci (n)
  "Return the Nth Fibonacci number."
  (declare (ftype (function (natnum) natnum)))
  (cond ((= n 0) 0)
        ((= n 1) 1)
        (t (+ (fibonacci (- n 1)) (fibonacci (- n 2))))))
(tel-declare fibonacci ((n nat)) nat :termination-by n)

(defun fibonacci-sum (n)
  "Return F(0) + F(1) + ... + F(N)."
  (declare (ftype (function (natnum) natnum)))
  (if (= n 0)
      0
    (+ (fibonacci n) (fibonacci-sum (- n 1)))))
(tel-declare fibonacci-sum ((n nat)) nat :termination-by n)

(tel-theorem fibonacci-sum-identity ((n nat))
  :prop (= (+ (fibonacci-sum n) 1) (fibonacci (+ n 2)))
  :by (induction n
        (zero (simp fibonacci-sum fibonacci))
        ((succ n ih)
         (rw fibonacci-sum)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (rw (fibonacci (+ (+ n 1) 2)))
         (have b0 (not (= (+ (+ n 1) 2) 0)) :by (omega))
         (have b1 (not (= (+ (+ n 1) 2) 1)) :by (omega))
         (simp b0 b1)
         (omega))))

;;; fibonacci-sum.el ends here
