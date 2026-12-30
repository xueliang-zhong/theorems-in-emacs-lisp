;;; hanoi.el --- Tower of Hanoi moves -*- lexical-binding: t; -*-

;; With three pegs, moving a tower of N disks takes 1 + 2 * (moves for
;; N - 1) moves.  This is the classic recurrence T(0) = 0 and
;; T(n) = 2 T(n - 1) + 1, whose closed form is 2^n - 1.

(require 'tel)

(defun hanoi-moves (n)
  "Return the minimum number of moves for the Tower of Hanoi with N disks."
  (declare (ftype (function (natnum) natnum)))
  (if (= n 0)
      0
    (+ 1 (* 2 (hanoi-moves (- n 1))))))
(tel-declare hanoi-moves ((n nat)) nat :termination-by n)

(defun power-of-two (n)
  "Return 2^N without using subtraction."
  (declare (ftype (function (natnum) (integer 1 *))))
  (if (= n 0)
      1
    (* 2 (power-of-two (- n 1)))))
(tel-declare power-of-two ((n nat)) nat :termination-by n)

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

;; This backs the stronger return type (integer 1 *) declared on
;; power-of-two in its ftype.
(tel-theorem power-of-two-positive ((n nat))
  :prop (<= 1 (power-of-two n))
  :by (induction n
        (zero (simp power-of-two))
        ((succ n ih)
         (rw power-of-two)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (grind *))))

;;; hanoi.el ends here
