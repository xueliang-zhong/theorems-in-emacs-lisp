;;; van-der-waerden-2-3.el --- Van der Waerden's theorem for two colours and 3-term progressions -*- lexical-binding: t; -*-

;; B. L. van der Waerden (1927) proved that for all positive integers r
;; and k there is a least W(r, k) such that every r-colouring of
;; {1, ..., W(r, k)} contains a monochromatic arithmetic progression of
;; length k.
;;
;; This file proves the exact two-colour, length-3 case:
;;
;;     W(2, 3) = 9.
;;
;; Every two-colouring of {1, ..., 9} has a monochromatic 3-term
;; arithmetic progression a, a+d, a+2d, while the colouring
;;
;;     red red blue blue red red blue blue
;;
;; of {1, ..., 8} has none.
;;
;; A colouring of {1, ..., n} is an n-bit integer, bit x-1 being the
;; colour of x.  The formal statements below prove the finite bitmask
;; formulation: every 9-bit mask has a monochromatic 3-term AP, and the
;; 8-bit mask 204 does not.  Mathematically, restricting any colouring of
;; the positive integers to {1, ..., 9} then gives the r = 2, k = 3 case
;; of van der Waerden's theorem; that restriction step is not separately
;; stated as a TEL theorem here.  There are 512 colourings of {1, ..., 9}
;; to check.

(require 'tel)

(defun vdw-bit (m k)
  "Return bit K of M, where K is zero-based."
  (if (= k 0)
      (% m 2)
    (vdw-bit (/ m 2) (- k 1))))
(tel-declare vdw-bit ((m nat) (k nat)) :returns nat
  :termination-by k)

(defun vdw-color (m x)
  "Return the colour (0 or 1) of X in the bitmask M."
  (if (= x 0)
      0
    (vdw-bit m (- x 1))))
(tel-declare vdw-color ((m nat) (x nat)) :returns nat)

(defun vdw-find-d (m n a d)
  "Look for a monochromatic a' + d', a'+2d' progression starting at A."
  (if (> d n)
      nil
    (if (and (<= (+ a (* 2 d)) n)
             (= (vdw-color m a) (vdw-color m (+ a d)))
             (= (vdw-color m a) (vdw-color m (+ a (* 2 d)))))
        t
      (vdw-find-d m n a (+ d 1)))))
(tel-declare vdw-find-d ((m nat) (n nat) (a nat) (d nat)) :returns bool
  :termination-by (max 0 (- (+ n 1) d)))

(defun vdw-find-a (m n a)
  "Look for a monochromatic 3-term progression in {1, ..., N}, start >= A."
  (if (> a n)
      nil
    (if (vdw-find-d m n a 1)
        t
      (vdw-find-a m n (+ a 1)))))
(tel-declare vdw-find-a ((m nat) (n nat) (a nat)) :returns bool
  :termination-by (max 0 (- (+ n 1) a)))

(defun vdw-has-ap (m n)
  "Return t when the n-bit colouring M has a monochromatic 3-term AP."
  (vdw-find-a m n 1))
(tel-declare vdw-has-ap ((m nat) (n nat)) :returns bool)

(defun vdw-ok (m n)
  "Return t when the n-bit colouring M has no monochromatic 3-term AP."
  (if (vdw-has-ap m n)
      nil
    t))
(tel-declare vdw-ok ((m nat) (n nat)) :returns bool)

(defun vdw-check-nine-loop (i)
  "Check the 9-bit colourings I, I+1, ..., 511."
  (if (>= i 512)
      t
    (if (vdw-has-ap i 9)
        (vdw-check-nine-loop (+ i 1))
      nil)))
(tel-declare vdw-check-nine-loop ((i nat)) :returns bool
  :termination-by (max 0 (- 512 i)))

(defun vdw-all-ok-nine ()
  "Return t when every two-colouring of {1, ..., 9} has a mono 3-term AP."
  (vdw-check-nine-loop 0))
(tel-declare vdw-all-ok-nine () :returns bool)

(tel-theorem van-der-waerden-2-3-upper ()
  :prop (vdw-all-ok-nine)
  :by (decide))

(tel-theorem van-der-waerden-2-3-colouring-of-eight ()
  :prop (and (vdw-ok 204 8)
             (= (vdw-color 204 1) 0)
             (= (vdw-color 204 2) 0)
             (= (vdw-color 204 3) 1)
             (= (vdw-color 204 4) 1)
             (= (vdw-color 204 5) 0)
             (= (vdw-color 204 6) 0)
             (= (vdw-color 204 7) 1)
             (= (vdw-color 204 8) 1))
  :by (decide))

(tel-theorem van-der-waerden-number-two-three ()
  :prop (and (vdw-all-ok-nine) (vdw-ok 204 8))
  :by (decide))

;;; van-der-waerden-2-3.el ends here
