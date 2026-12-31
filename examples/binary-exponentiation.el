;;; binary-exponentiation.el --- TAOCP Vol. 2, 4.6.3: evaluation of powers -*- lexical-binding: t; -*-

;; D. E. Knuth, The Art of Computer Programming, Vol. 2, Section 4.6.3
;; (Evaluation of Powers), the binary method for x^n:
;;
;;   x^0 = 1,
;;   x^(2k) = (x^k)^2,
;;   x^(2k+1) = x * x^(2k).
;;
;; `binary-power' uses squaring and division by 2, and `binary-power-correct'
;; proves that it agrees with the straightforward repeated-multiplication
;; `slow-power' for every base and exponent.  The concrete check computes
;; 3^13 = 1594323.

(require 'tel)


(defun slow-power (a n)
  (if (= n 0) 1 (* a (slow-power a (- n 1)))))
(tel-declare slow-power ((a nat) (n nat)) :returns nat :termination-by n)

(defun binary-power (a n)
  (if (= n 0)
      1
    (if (= (% n 2) 0)
        (let ((h (binary-power a (/ n 2))))
          (* h h))
      (* a (binary-power a (- n 1))))))
(tel-declare binary-power ((a nat) (n nat)) :returns nat :termination-by n)

(tel-theorem slow-power-zero ((a nat))
  :prop (= (slow-power a 0) 1)
  :by ((simp slow-power)))

(tel-theorem slow-power-succ ((a nat) (n nat))
  :prop (= (slow-power a (+ n 1)) (* a (slow-power a n)))
  :by ((rw (slow-power a (+ n 1)))
       (have ne (not (= (+ n 1) 0)) :by (omega))
       (simp ne)))

(tel-theorem slow-power-double ((a nat) (k nat))
  :prop (= (slow-power a (* 2 k))
           (* (slow-power a k) (slow-power a k)))
  :by ((induction k
         (zero (simp slow-power-zero))
         ((succ k ih)
          (have h1 (= (* 2 (+ k 1)) (+ (+ (* 2 k) 1) 1)) :by (omega))
          (rw h1)
          (have s1 :from (slow-power-succ a (+ (* 2 k) 1)))
          (rw s1)
          (have s2 :from (slow-power-succ a (* 2 k)))
          (rw s2)
          (have sk :from (slow-power-succ a k))
          (rw sk)
          (rw ih)
          (grind *)))))

(tel-theorem even-decomp ((x nat))
  :prop (implies (= (% x 2) 0) :then (= x (* 2 (/ x 2))))
  :by ((intro h) (omega)))

(tel-theorem odd-decomp ((x nat))
  :prop (implies (not (= (% x 2) 0)) :then (= x (+ (* 2 (/ x 2)) 1)))
  :by ((intro h) (omega)))

(tel-theorem binary-power-correct ((a nat) (n nat))
  :prop (= (binary-power a n) (slow-power a n))
  :by ((fun-induction (binary-power a n))
       (all-goals (grind slow-power-zero slow-power-succ slow-power-double even-decomp odd-decomp))))

(tel-theorem binary-power-example ()
  :prop (= (binary-power 3 13) 1594323)
  :by (decide))

;;; binary-exponentiation.el ends here
