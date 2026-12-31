;;; hanoi.el --- Tower of Hanoi moves -*- lexical-binding: t; -*-

;; With three pegs, moving a tower of N disks takes 1 + 2 * (moves for
;; N - 1) moves.  This is the classic recurrence T(0) = 0 and
;; T(n) = 2 T(n - 1) + 1, whose closed form is 2^n - 1.

(require 'tel)

(defun hanoi-moves (n)
  "Return the minimum number of moves for the Tower of Hanoi with N disks."
  (if (= n 0)
      0
    (+ 1 (* 2 (hanoi-moves (- n 1))))))
(tel-declare hanoi-moves ((n nat)) :returns nat :termination-by n)

(defun power-of-two (n)
  "Return 2^N without using subtraction."
  (if (= n 0)
      1
    (* 2 (power-of-two (- n 1)))))
(tel-declare power-of-two ((n nat)) :returns nat :termination-by n)

(tel-theorem hanoi-moves-formula ((n nat))
  :prop (= (+ (hanoi-moves n) 1) (power-of-two n))
  :by (induction n
        (zero (simp hanoi-moves power-of-two))
        ((succ n ih)
         (rw hanoi-moves)
         (rw power-of-two)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (omega))))

;;; hanoi.el ends here
