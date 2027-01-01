;;; einstein-zebra-puzzle.el --- Einstein's riddle (the zebra puzzle) -*- lexical-binding: t; -*-

;; The zebra puzzle, popularly called Einstein's riddle, is a logic puzzle
;; usually attributed to Albert Einstein (though the earliest known
;; publication is from 1962).  Five houses stand in a row.  Each has one of
;; five colours, one occupant of each nationality, one drink, one brand of
;; cigarettes, and one pet, with every value used exactly once.
;;
;; The clues are:
;;
;;  1. The Englishman lives in the red house.
;;  2. The Spaniard owns the dog.
;;  3. Coffee is drunk in the green house.
;;  4. The Ukrainian drinks tea.
;;  5. The green house is immediately to the right of the ivory house.
;;  6. The Old Gold smoker owns snails.
;;  7. Kools are smoked in the yellow house.
;;  8. Milk is drunk in the middle house.
;;  9. The Norwegian lives in the first house.
;; 10. The Chesterfields smoker lives next to the fox owner.
;; 11. The Kools smoker lives next to the horse owner.
;; 12. The Lucky Strike smoker drinks orange juice.
;; 13. The Japanese smokes Parliaments.
;; 14. The Norwegian lives next to the blue house.
;;
;; The puzzle asks who drinks water and who owns the zebra.  This file
;; encodes each category as a base-5 number whose five digits are the
;; values in houses 1 through 5 (least significant digit first).  A
;; category assignment is valid when its five digits are a permutation of
;; 0..4, represented by the 120 codes enumerated by `zebra-perms-from'.
;;
;; `zebra-solutions' exhaustively searches the 120 codes for each category,
;; pruning after each category.  The theorem `zebra-unique-solution' proves
;; that the complete list of solutions is the singleton containing the
;; configuration below; hence the Norwegian drinks water and the Japanese
;; owns the zebra.

(require 'tel)

;;;; Base-5 permutation codes

(defun zebra-digit (code k)
  "Return the k-th base-5 digit of CODE, zero-based from the low end."
  (if (= k 0)
      (% code 5)
    (zebra-digit (/ code 5) (- k 1))))
(tel-declare zebra-digit ((code nat) (k nat)) :returns nat
  :termination-by k)

(defun zebra-perm-p (code)
  "Return t when the five base-5 digits of CODE are all distinct."
  (let* ((a (zebra-digit code 0))
         (b (zebra-digit code 1))
         (c (zebra-digit code 2))
         (d (zebra-digit code 3))
         (e (zebra-digit code 4)))
    (and (not (= a b)) (not (= a c)) (not (= a d)) (not (= a e))
         (not (= b c)) (not (= b d)) (not (= b e))
         (not (= c d)) (not (= c e))
         (not (= d e)))))
(tel-declare zebra-perm-p ((code nat)) :returns bool)

(defun zebra-perms-from (code)
  "Return all permutation codes from CODE through 3124, in increasing order."
  (if (>= code 3125)
      nil
    (if (zebra-perm-p code)
        (cons code (zebra-perms-from (+ code 1)))
      (zebra-perms-from (+ code 1)))))
(tel-declare zebra-perms-from ((code nat)) :returns (list nat)
  :termination-by (max 0 (- 3125 code)))

(defun zebra-all-perms ()
  "Return the 120 base-5 codes whose five digits are a permutation of 0..4."
  '(194 198 214 222 238 242 294 298 334 346
    358 366 414 422 434 446 482 486 538 542
    558 566 582 586 694 698 714 722 738 742
    894 898 954 970 978 990 1014 1022 1054 1070
    1102 1110 1138 1142 1178 1190 1202 1210 1294 1298
    1334 1346 1358 1366 1394 1398 1454 1470 1478 1490
    1634 1646 1654 1670 1726 1730 1758 1766 1778 1790
    1826 1830 1914 1922 1934 1946 1982 1986 2014 2022
    2054 2070 2102 2110 2134 2146 2154 2170 2226 2230
    2382 2386 2402 2410 2426 2430 2538 2542 2558 2566
    2582 2586 2638 2642 2678 2690 2702 2710 2758 2766
    2778 2790 2826 2830 2882 2886 2902 2910 2926 2930))
(tel-declare zebra-all-perms () :returns (list nat))

(defun zebra-house-of (code value)
  "Return the zero-based house holding VALUE in category CODE, or 5 if absent."
  (if (= (zebra-digit code 0) value) 0
    (if (= (zebra-digit code 1) value) 1
      (if (= (zebra-digit code 2) value) 2
        (if (= (zebra-digit code 3) value) 3
          (if (= (zebra-digit code 4) value) 4
            5))))))
(tel-declare zebra-house-of ((code nat) (value nat)) :returns nat)

(defun zebra-next-p (a b)
  "Return t when houses A and B are adjacent."
  (or (= a (+ b 1)) (= b (+ a 1))))
(tel-declare zebra-next-p ((a nat) (b nat)) :returns bool)

;;;; Value encoding
;;
;;;; Colours:     0 red, 1 yellow, 2 green, 3 ivory, 4 blue
;;;; Nationality: 0 English, 1 Spaniard, 2 Ukrainian, 3 Norwegian, 4 Japanese
;;;; Drinks:      0 coffee, 1 tea, 2 milk, 3 orange juice, 4 water
;;;; Smokes:      0 Old Gold, 1 Kools, 2 Chesterfields, 3 Lucky Strike,
;;;;              4 Parliaments
;;;; Pets:        0 dog, 1 snails, 2 fox, 3 horse, 4 zebra

(defun zebra-colors-ok (c)
  "Return t when colour assignment C satisfies its local colour clues.
Clue 5 puts green immediately right of ivory.  Clues 9 and 14 put the
Norwegian first and blue next to the Norwegian, so blue is second; folding
that consequence into this filter prunes the search without changing which
complete assignments are solutions."
  (and (= (zebra-house-of c 2) (+ (zebra-house-of c 3) 1))
       (= (zebra-house-of c 4) 1)))
(tel-declare zebra-colors-ok ((c nat)) :returns bool)

(defun zebra-nations-ok (c n)
  "Return t when nationality assignment N satisfies clues 1, 9 and 14 for C."
  (and (= (zebra-house-of n 3) 0)                            ; Norwegian first
       (= (zebra-house-of n 0) (zebra-house-of c 0))         ; English red
       (= (zebra-house-of c 4) (+ (zebra-house-of n 3) 1)))) ; blue next
(tel-declare zebra-nations-ok ((c nat) (n nat)) :returns bool)

(defun zebra-drinks-ok (c n d)
  "Return t when drink assignment D satisfies clues 3, 4 and 8 for C and N."
  (and (= (zebra-house-of d 2) 2)                            ; milk middle
       (= (zebra-house-of d 0) (zebra-house-of c 2))         ; coffee green
       (= (zebra-house-of d 1) (zebra-house-of n 2))))       ; tea Ukrainian
(tel-declare zebra-drinks-ok ((c nat) (n nat) (d nat)) :returns bool)

(defun zebra-smokes-ok (c n d s)
  "Return t when smoke assignment S satisfies clues 7, 12 and 13 for C, N, D."
  (and (= (zebra-house-of s 1) (zebra-house-of c 1))         ; Kools yellow
       (= (zebra-house-of s 4) (zebra-house-of n 4))         ; Parliament/Japanese
       (= (zebra-house-of s 3) (zebra-house-of d 3))))       ; Lucky/orange
(tel-declare zebra-smokes-ok ((c nat) (n nat) (d nat) (s nat)) :returns bool)

(defun zebra-pets-ok (c n d s p)
  "Return t when pet assignment P satisfies clues 2, 6, 10 and 11."
  (and (= (zebra-house-of p 0) (zebra-house-of n 1))              ; dog Spaniard
       (= (zebra-house-of p 1) (zebra-house-of s 0))              ; snails Old Gold
       (zebra-next-p (zebra-house-of p 2) (zebra-house-of s 2))   ; fox/Chesterfield
       (zebra-next-p (zebra-house-of p 3) (zebra-house-of s 1)))) ; horse/Kools
(tel-declare zebra-pets-ok
  ((c nat) (n nat) (d nat) (s nat) (p nat)) :returns bool)

(defun zebra-solution-p (c n d s p)
  "Return t when C, N, D, S and P form a complete solution of the puzzle."
  (and (zebra-perm-p c)
       (zebra-perm-p n)
       (zebra-perm-p d)
       (zebra-perm-p s)
       (zebra-perm-p p)
       (zebra-colors-ok c)
       (zebra-nations-ok c n)
       (zebra-drinks-ok c n d)
       (zebra-smokes-ok c n d s)
       (zebra-pets-ok c n d s p)))
(tel-declare zebra-solution-p
  ((c nat) (n nat) (d nat) (s nat) (p nat)) :returns bool)

;;;; Exhaustive search with pruning after each category

(defun zebra-filter-colors (xs)
  "Return the colour codes in XS that satisfy the colour clues."
  (if (null xs)
      nil
    (if (zebra-colors-ok (car xs))
        (cons (car xs) (zebra-filter-colors (cdr xs)))
      (zebra-filter-colors (cdr xs)))))
(tel-declare zebra-filter-colors ((xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun zebra-filter-nations (c xs)
  "Return the nationality codes in XS valid for colour code C."
  (if (null xs)
      nil
    (if (zebra-nations-ok c (car xs))
        (cons (car xs) (zebra-filter-nations c (cdr xs)))
      (zebra-filter-nations c (cdr xs)))))
(tel-declare zebra-filter-nations ((c nat) (xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun zebra-filter-drinks (c n xs)
  "Return the drink codes in XS valid for C and N."
  (if (null xs)
      nil
    (if (zebra-drinks-ok c n (car xs))
        (cons (car xs) (zebra-filter-drinks c n (cdr xs)))
      (zebra-filter-drinks c n (cdr xs)))))
(tel-declare zebra-filter-drinks
  ((c nat) (n nat) (xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun zebra-filter-smokes (c n d xs)
  "Return the smoke codes in XS valid for C, N and D."
  (if (null xs)
      nil
    (if (zebra-smokes-ok c n d (car xs))
        (cons (car xs) (zebra-filter-smokes c n d (cdr xs)))
      (zebra-filter-smokes c n d (cdr xs)))))
(tel-declare zebra-filter-smokes
  ((c nat) (n nat) (d nat) (xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun zebra-filter-pets (c n d s xs)
  "Return the pet codes in XS valid for C, N, D and S."
  (if (null xs)
      nil
    (if (zebra-pets-ok c n d s (car xs))
        (cons (car xs) (zebra-filter-pets c n d s (cdr xs)))
      (zebra-filter-pets c n d s (cdr xs)))))
(tel-declare zebra-filter-pets
  ((c nat) (n nat) (d nat) (s nat) (xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun zebra-pack (c n d s p)
  "Pack one solution into a single natural number in base 3125."
  (+ c (* 3125 (+ n (* 3125 (+ d (* 3125 (+ s (* 3125 p)))))))))
(tel-declare zebra-pack
  ((c nat) (n nat) (d nat) (s nat) (p nat)) :returns nat)

(defun zebra-solve-pets (c n d s pets)
  "Return packed solutions for fixed C, N, D, S and pet candidates PETS."
  (if (null pets)
      nil
    (if (zebra-pets-ok c n d s (car pets))
        (cons (zebra-pack c n d s (car pets))
              (zebra-solve-pets c n d s (cdr pets)))
      (zebra-solve-pets c n d s (cdr pets)))))
(tel-declare zebra-solve-pets
  ((c nat) (n nat) (d nat) (s nat) (pets (list nat)))
  :returns (list nat)
  :termination-by (length pets))

(defun zebra-solve-smokes (c n d smokes all)
  "Return packed solutions for fixed C, N, D, smoke candidates SMOKES."
  (if (null smokes)
      nil
    (append (zebra-solve-pets c n d (car smokes)
                              (zebra-filter-pets c n d (car smokes) all))
            (zebra-solve-smokes c n d (cdr smokes) all))))
(tel-declare zebra-solve-smokes
  ((c nat) (n nat) (d nat) (smokes (list nat)) (all (list nat)))
  :returns (list nat)
  :termination-by (length smokes))

(defun zebra-solve-drinks (c n drinks all)
  "Return packed solutions for fixed C, N and drink candidates DRINKS."
  (if (null drinks)
      nil
    (append (zebra-solve-smokes
             c n (car drinks)
             (zebra-filter-smokes c n (car drinks) all)
             all)
            (zebra-solve-drinks c n (cdr drinks) all))))
(tel-declare zebra-solve-drinks
  ((c nat) (n nat) (drinks (list nat)) (all (list nat)))
  :returns (list nat)
  :termination-by (length drinks))

(defun zebra-solve-nations (c nations all)
  "Return packed solutions for fixed C and nationality candidates NATIONS."
  (if (null nations)
      nil
    (append (zebra-solve-drinks
             c (car nations)
             (zebra-filter-drinks c (car nations) all)
             all)
            (zebra-solve-nations c (cdr nations) all))))
(tel-declare zebra-solve-nations
  ((c nat) (nations (list nat)) (all (list nat)))
  :returns (list nat)
  :termination-by (length nations))

(defun zebra-solve-colors (colors all)
  "Return packed solutions for colour candidates COLORS."
  (if (null colors)
      nil
    (append (zebra-solve-nations
             (car colors)
             (zebra-filter-nations (car colors) all)
             all)
            (zebra-solve-colors (cdr colors) all))))
(tel-declare zebra-solve-colors
  ((colors (list nat)) (all (list nat)))
  :returns (list nat)
  :termination-by (length colors))

(defun zebra-solutions ()
  "Return all solutions of the puzzle, packed as natural numbers."
  (zebra-solve-colors (zebra-filter-colors (zebra-all-perms))
                      (zebra-all-perms)))
(tel-declare zebra-solutions () :returns (list nat))

;;;; The answer

;; By house, first to fifth:
;;   yellow, blue, red, ivory, green
;;   Norwegian, Ukrainian, Englishman, Spaniard, Japanese
;;   water, tea, milk, orange juice, coffee
;;   Kools, Chesterfields, Old Gold, Lucky Strike, Parliaments
;;   fox, horse, snails, dog, zebra
;;
;; Their base-5 codes are colour 1646, nationality 2638, drink 434,
;; smoke 2886 and pet 2542; `zebra-pack' gives 242512089207464146.

(tel-theorem zebra-all-perms-complete ()
  :prop (equal (zebra-perms-from 0) (zebra-all-perms))
  :by (decide))

(tel-theorem zebra-unique-solution ()
  :prop (equal (zebra-solutions) '(242512089207464146))
  :by (decide))

(tel-theorem zebra-norwegian-drinks-water ()
  :prop (= (zebra-house-of 434 4) (zebra-house-of 2638 3))
  :by (decide))

(tel-theorem zebra-japanese-owns-zebra ()
  :prop (= (zebra-house-of 2542 4) (zebra-house-of 2638 4))
  :by (decide))

(tel-theorem zebra-solution-checks-puzzle ()
  :prop (zebra-solution-p 1646 2638 434 2886 2542)
  :by (decide))

;;; einstein-zebra-puzzle.el ends here
