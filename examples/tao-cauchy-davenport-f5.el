;;; tao-cauchy-davenport-f5.el --- A finite Cauchy-Davenport check for F_5 -*- lexical-binding: t; -*-

;; In "An uncertainty principle for cyclic groups of prime order"
;; (Math. Res. Lett. 12 (2005), 121-127), Terence Tao proves the sharp
;; uncertainty inequality for Z/pZ and deduces the Cauchy-Davenport
;; inequality: for non-empty A, B in Z/pZ,
;;
;;     |A + B| >= min(|A| + |B| - 1, p).
;;
;; This file checks the smallest non-trivial case, p = 5, exhaustively.
;; A subset of Z/5Z is a 5-bit mask: bit i is set when i is in the subset.
;; The theorem `cauchy-davenport-f5` says that for all 32 x 32 pairs of
;; non-empty subsets, the sumset has the required size.  It is a finite
;; toy verification in the spirit of the paper, not its general proof.

(require 'tel)

(defun f5-bit (a)
  "Return the bit 2^A for A in {0,...,4}, and zero otherwise."
  (pcase a
    (0 1)
    (1 2)
    (2 4)
    (3 8)
    (4 16)
    (_ 0)))
(tel-declare f5-bit ((a nat)) :returns nat)

(defun f5-in-p (a mask)
  "Return t when bit A is set in MASK."
  (not (= (logand mask (f5-bit a)) 0)))
(tel-declare f5-in-p ((a nat) (mask nat)) :returns bool)

(defun f5-card (mask)
  "Return the number of set bits in MASK."
  (if (= mask 0)
      0
    (+ (if (= (% mask 2) 1) 1 0)
       (f5-card (/ mask 2)))))
(tel-declare f5-card ((mask nat)) :returns nat
  :termination-by mask)

(defun f5-sumset-loop (a b i acc)
  "Accumulate the sumset of masks A and B over pair indices from I to 24."
  (if (>= i 25)
      acc
    (let* ((x (/ i 5))
           (y (% i 5))
           (next (if (and (f5-in-p x a) (f5-in-p y b))
                     (logior acc (f5-bit (% (+ x y) 5)))
                   acc)))
      (f5-sumset-loop a b (+ i 1) next))))
(tel-declare f5-sumset-loop ((a nat) (b nat) (i nat) (acc nat)) :returns nat
  :termination-by (max 0 (- 25 i)))

(defun f5-sumset (a b)
  "Return the bitmask of the sumset of masks A and B in Z/5Z."
  (f5-sumset-loop a b 0 0))
(tel-declare f5-sumset ((a nat) (b nat)) :returns nat)

(defun f5-pair-ok (a b)
  "Return t when Cauchy-Davenport holds for the pair of subsets A, B."
  (if (or (= a 0) (= b 0))
      t
    (>= (f5-card (f5-sumset a b))
        (min (max 0 (- (+ (f5-card a) (f5-card b)) 1)) 5))))
(tel-declare f5-pair-ok ((a nat) (b nat)) :returns bool)

(defun f5-check-loop (n)
  "Check all pairs (A, B) with index at least N; there are 1024 in all."
  (if (>= n 1024)
      t
    (and (f5-pair-ok (/ n 32) (% n 32))
         (f5-check-loop (+ n 1)))))
(tel-declare f5-check-loop ((n nat)) :returns bool
  :termination-by (max 0 (- 1024 n)))

(defun f5-cauchy-davenport-p ()
  "Return t when Cauchy-Davenport holds for every pair of subsets of F_5."
  (f5-check-loop 0))
(tel-declare f5-cauchy-davenport-p () :returns bool)

(tel-theorem cauchy-davenport-f5 ()
  :prop (f5-cauchy-davenport-p)
  :by (decide))

;; A non-trivial pair for illustration: {0,1} + {0,1} = {0,1,2}.
(tel-theorem cauchy-davenport-f5-example ()
  :prop (and (= (f5-sumset 3 3) 7)
             (= (f5-card 7) 3))
  :by (decide))

;;; tao-cauchy-davenport-f5.el ends here
