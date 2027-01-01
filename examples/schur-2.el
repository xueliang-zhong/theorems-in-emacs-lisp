;;; schur-2.el --- Schur's theorem for two colours: S(2) = 5 -*- lexical-binding: t; -*-

;; Issai Schur (1916) proved that for every finite colouring of the
;; positive integers there are x, y, z of the same colour with x + y = z.
;;
;; This file proves the finite combinatorial form of the exact two-colour
;; case:
;;
;;     S(2) = 5,
;;
;; that is, every 5-bit colouring of {1, 2, 3, 4, 5} has a monochromatic
;; solution of x + y = z, while the 4-bit colouring 6, namely
;;
;;     1 -> red, 2 -> blue, 3 -> blue, 4 -> red,
;;
;; of {1, 2, 3, 4} has none.  Mathematically, restricting any two-colouring
;; of the positive integers to {1, ..., 5} gives the general theorem; that
;; restriction step is not separately stated as a TEL theorem here.
;;
;; A colouring of {1, ..., n} is encoded as an n-bit integer, bit x-1
;; being the colour of x.  The verification is exhaustive but small:
;; 32 colourings for n = 5.

(require 'tel)

(defun schur-bit (m k)
  "Return bit K of M, where K is zero-based."
  (if (= k 0)
      (% m 2)
    (schur-bit (/ m 2) (- k 1))))
(tel-declare schur-bit ((m nat) (k nat)) :returns nat
  :termination-by k)

(defun schur-color (m x)
  "Return the colour (0 or 1) of X in the bitmask M."
  (if (= x 0)
      0
    (schur-bit m (- x 1))))
(tel-declare schur-color ((m nat) (x nat)) :returns nat)

(defun schur-find-y (m n x y)
  "Look for a monochromatic x' + y' = z with x' = X and Y <= y' <= N."
  (if (> y n)
      nil
    (if (and (<= (+ x y) n)
             (= (schur-color m x) (schur-color m y))
             (= (schur-color m x) (schur-color m (+ x y))))
        t
      (schur-find-y m n x (+ y 1)))))
(tel-declare schur-find-y ((m nat) (n nat) (x nat) (y nat)) :returns bool
  :termination-by (max 0 (- (+ n 1) y)))

(defun schur-find-x (m n x)
  "Look for a monochromatic x + y = z in {1, ..., N}, with x >= X."
  (if (> x n)
      nil
    (if (schur-find-y m n x 1)
        t
      (schur-find-x m n (+ x 1)))))
(tel-declare schur-find-x ((m nat) (n nat) (x nat)) :returns bool
  :termination-by (max 0 (- (+ n 1) x)))

(defun schur-has-solution (m n)
  "Return t when the n-bit colouring M has a monochromatic x + y = z."
  (schur-find-x m n 1))
(tel-declare schur-has-solution ((m nat) (n nat)) :returns bool)

(defun schur-ok (m n)
  "Return t when the n-bit colouring M has no monochromatic x + y = z."
  (if (schur-has-solution m n)
      nil
    t))
(tel-declare schur-ok ((m nat) (n nat)) :returns bool)

(defun schur-check-five-loop (i)
  "Check the 5-bit colourings I, I+1, ..., 31."
  (if (>= i 32)
      t
    (if (schur-has-solution i 5)
        (schur-check-five-loop (+ i 1))
      nil)))
(tel-declare schur-check-five-loop ((i nat)) :returns bool
  :termination-by (max 0 (- 32 i)))

(defun schur-all-ok-five ()
  "Return t when every two-colouring of {1, ..., 5} has x + y = z mono."
  (schur-check-five-loop 0))
(tel-declare schur-all-ok-five () :returns bool)

(tel-theorem schur-upper-bound-five ()
  :prop (schur-all-ok-five)
  :by (decide))

(tel-theorem schur-colouring-of-four ()
  :prop (and (schur-ok 6 4)
             (= (schur-color 6 1) 0)
             (= (schur-color 6 2) 1)
             (= (schur-color 6 3) 1)
             (= (schur-color 6 4) 0))
  :by (decide))

(tel-theorem schur-number-two ()
  :prop (and (schur-all-ok-five) (schur-ok 6 4))
  :by (decide))

;;; schur-2.el ends here
