;;; n-queens.el --- Solutions of the N queens problem -*- lexical-binding: t; -*-

;; A placement is a list of columns, one queen in each row.  It is a
;; solution when it has N columns, every column is below N, and no two
;; queens share a column or a diagonal.
;;
;; The checker is proved sound for every placement and every N, not just
;; tested on examples:
;;
;; - queens-fits-nth: a queen that fits sees no later queen on its column
;;   or either diagonal, at the right distance for each row;
;; - queens-safe-nth: no two distinct rows in a safe placement attack each
;;   other, written with nth rather than the recursion of queens-fits;
;; - queens-solution-nth: every row of a solution is in [0, N) and every
;;   pair of rows is free of attacks;
;; - no-two-queens and no-three-queens: N = 2 and N = 3 have no solution
;;   at all, not merely that one candidate fails;
;; - queens-below-monotone: enlarging the board preserves the column bound.
;;
;; The 4-queens and 8-queens placements at the end are witnesses that
;; those sizes do have solutions; they are corollaries of the checker, not
;; the whole proof about it.

(require 'tel)

(defun queens-fits (col dist rest)
  "Check that COL at distance DIST from the rows of REST has no conflict."
  (declare (ftype (function (natnum natnum list) boolean)))
  (if (null rest)
      t
    (and (not (= col (car rest)))
         (not (= (+ col dist) (car rest)))
         (not (= col (+ (car rest) dist)))
         (queens-fits col (+ dist 1) (cdr rest)))))
(tel-declare queens-fits ((col nat) (dist nat) (rest (list nat))) bool
  :termination-by (length rest))

(defun queens-safe (qs)
  "Check that no two queens in QS attack each other."
  (declare (ftype (function (list) boolean)))
  (if (null qs)
      t
    (and (queens-fits (car qs) 1 (cdr qs))
         (queens-safe (cdr qs)))))
(tel-declare queens-safe ((qs (list nat))) bool
  :termination-by (length qs))

(defun queens-below (n qs)
  "Check that every column in QS is in [0, N)."
  (declare (ftype (function (natnum list) boolean)))
  (if (null qs)
      t
    (and (< (car qs) n)
         (queens-below n (cdr qs)))))
(tel-declare queens-below ((n nat) (qs (list nat))) bool
  :termination-by (length qs))

(defun queens-solution-p (n qs)
  "Check that QS gives one queen per row on an N-by-N board, with no attacks."
  (declare (ftype (function (natnum list) boolean)))
  (and (= (length qs) n)
       (queens-below n qs)
       (queens-safe qs)))
(tel-declare queens-solution-p ((n nat) (qs (list nat))) bool)

;;;; What the checkers mean

(tel-theorem queens-fits-not-member ((col nat) (dist nat) (rest (list nat)))
  :prop (implies (queens-fits col dist rest)
                 :then (not (member col rest)))
  :by ((intro h)
       (induction rest :generalizing (dist)
         (nil (grind))
         ((cons x xs ih)
          (simp (queens-fits col dist (cons x xs)) :at h)
          (grind)))))

(tel-theorem queens-safe-distinct ((qs (list nat)))
  :prop (implies (queens-safe qs) :then (distinct-p qs))
  :by ((intro h)
       (induction qs
         (nil (grind))
         ((cons x xs ih)
          (simp (queens-safe (cons x xs)) :at h)
          (have nf (not (member x xs)) :by (grind queens-fits-not-member))
          (grind distinct-p)))))

(tel-theorem queens-below-member ((n nat) (qs (list nat)) (x nat))
  :prop (implies (queens-below n qs) (member x qs) :then (< x n))
  :by ((intro h m)
       (induction qs
         (nil (grind))
         ((cons y ys ih)
          (simp (queens-below n (cons y ys)) :at h)
          (grind)))))

(tel-theorem queens-below-monotone ((n nat) (m nat) (qs (list nat)))
  :prop (implies (queens-below n qs) (<= n m) :then (queens-below m qs))
  :by ((intro h le)
       (induction qs
         (nil (simp queens-below))
         ((cons x xs ih)
          (simp (queens-below n (cons x xs)) :at h)
          (simp (queens-below m (cons x xs)))
          (grind)))))

;; The recursive checker, read row by row.  Row i of REST is distance
;; DIST + i from COL, and must differ from COL and from both diagonals.
(tel-theorem queens-fits-nth ((col nat) (dist nat) (rest (list nat)) (i nat))
  :prop (implies (queens-fits col dist rest) (< i (length rest))
                 :then (and (not (= (nth i rest) col))
                            (not (= (nth i rest) (+ col (+ dist i))))
                            (not (= (+ (nth i rest) (+ dist i)) col))))
  :by ((intro h lt)
       (induction rest :generalizing (dist i)
         (nil (grind))
         ((cons x xs ih)
          (simp (queens-fits col dist (cons x xs)) :at h)
          (cases i
            (zero (grind))
            ((succ k)
             (obtain (h1 h2 h3 hrec) h)
             (simp :at lt)
             (have small (< k (length xs)) :by (omega))
             (have ihrec :from (ih (+ dist 1) k hrec small))
             (grind)))))))

;; A declarative specification of queens-safe: for any rows i < j, their
;; columns are different, and neither lies on the other's diagonal.  The
;; diagonal condition is written as an equation after clearing j - i.
(tel-theorem queens-safe-nth ((qs (list nat)) (i nat) (j nat))
  :prop (implies (queens-safe qs)
                 (< i (length qs)) (< j (length qs)) (< i j)
                 :then (and (not (= (nth i qs) (nth j qs)))
                            (not (= (+ (nth i qs) j) (+ (nth j qs) i)))
                            (not (= (+ (nth j qs) j) (+ (nth i qs) i)))))
  :by ((intro h hi hj hij)
       (induction qs :generalizing (i j)
         (nil (grind))
         ((cons x xs ih)
          (simp (queens-safe (cons x xs)) :at h)
          (obtain (hfits hsafe) h)
          (cases i
            (zero
             (cases j
               (zero (omega))
               ((succ l)
                (simp :at hj)
                (have small (< l (length xs)) :by (omega))
                (have fn :from (queens-fits-nth x 1 xs l hfits small))
                (grind))))
            ((succ k)
             (cases j
               (zero (omega))
               ((succ l)
                (simp :at hi)
                (simp :at hj)
                (have ksee (< k (length xs)) :by (omega))
                (have lsee (< l (length xs)) :by (omega))
                (have smaller (< k l) :by (omega))
                (have answer :from (ih k l hsafe ksee lsee smaller))
                (grind)))))))))

;;;; Impossibility for small boards

;; These quantify over every list QS, so they are theorems rather than
;; computations on one candidate.  The length fixes the shape of QS; the
;; bounds and the attack conditions are then contradictory arithmetic.
(tel-theorem no-two-queens ((qs (list nat)))
  :prop (not (queens-solution-p 2 qs))
  :by ((intro h)
       (simp queens-solution-p :at h)
       (obtain (len below safe) h)
       (cases qs
         (nil (grind))
         ((cons a qsa)
          (cases qsa
            (nil (grind))
            ((cons b qsb)
             (cases qsb
               (nil
                (simp queens-below :at below)
                (simp queens-safe :at safe)
                (simp (queens-fits a 1 (list b)) :at safe)
                (grind))
               ((cons c qsc) (grind)))))))))

(tel-theorem no-three-queens ((qs (list nat)))
  :prop (not (queens-solution-p 3 qs))
  :by ((intro h)
       (simp queens-solution-p :at h)
       (obtain (len below safe) h)
       (cases qs
         (nil (grind))
         ((cons a qsa)
          (cases qsa
            (nil (grind))
            ((cons b qsb)
             (cases qsb
               (nil (grind))
               ((cons c qsc)
                (cases qsc
                  (nil
                   (simp queens-below :at below)
                   (simp queens-safe :at safe)
                   (simp (queens-fits a 1 (list b c)) :at safe)
                   (simp (queens-fits a 2 (list c)) :at safe)
                   (simp (queens-fits b 1 (list c)) :at safe)
                   (omega))
                  ((cons d qsd) (grind)))))))))))

;;;; Direct consequences for a solution

(tel-theorem queens-solution-nth ((n nat) (qs (list nat)) (i nat) (j nat))
  :prop (implies (queens-solution-p n qs)
                 (< i (length qs)) (< j (length qs)) (< i j)
                 :then (and (< (nth i qs) n)
                            (not (= (nth i qs) (nth j qs)))
                            (not (= (+ (nth i qs) j) (+ (nth j qs) i)))
                            (not (= (+ (nth j qs) j) (+ (nth i qs) i)))))
  :by ((intro h hi hj hij)
       (simp queens-solution-p :at h)
       (obtain (len below safe) h)
       (have mem (member (nth i qs) qs) :by (grind nth))
       (have bound (< (nth i qs) n)
             :by (exact (queens-below-member n qs (nth i qs) below mem)))
       (have safeij :from (queens-safe-nth qs i j safe hi hj hij))
       (grind)))

(tel-theorem queens-solution-distinct ((n nat) (qs (list nat)))
  :prop (implies (queens-solution-p n qs) :then (distinct-p qs))
  :by ((intro h)
       (simp queens-solution-p :at h)
       (grind queens-safe-distinct)))

;;;; Witnesses for N = 4 and N = 8

(tel-theorem four-queens ()
  :prop (queens-solution-p 4 '(1 3 0 2))
  :by (decide))

(tel-theorem eight-queens ()
  :prop (queens-solution-p 8 '(0 4 7 5 2 6 1 3))
  :by (decide))

;;; n-queens.el ends here
