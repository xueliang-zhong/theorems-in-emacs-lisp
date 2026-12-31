;;; pareto-frontier.el --- Computing the Pareto frontier of 2D points -*- lexical-binding: t; -*-

;; In multi-objective optimization, a feasible point is on the Pareto
;; frontier when no other feasible point is at least as good in every
;; objective and strictly better in one.  For two objectives, each point
;; is a pair (x, y) of natural numbers and we minimize both coordinates.
;;
;; This file formalizes the direct Pareto-frontier algorithm: keep a
;; candidate exactly when no point in the full candidate list dominates
;; it.  The main theorem is a complete membership characterization:
;;
;;     p is in (pareto-frontier points)
;;       iff p is in points and no point in points dominates p.
;;
;; Thus the output contains every Pareto-optimal point and no dominated
;; one.  In particular, no two distinct points of the output dominate
;; each other.  The same filter is the basic step of skyline queries,
;; multi-objective optimization and Pareto-front generation.

(require 'tel)

(tel-type point (or (point nat nat)))

(defun point-x (p)
  "Return the first coordinate of P."
  (pcase p
    (`(point ,x ,_) x)))
(tel-declare point-x ((p point)) :returns nat)

(defun point-y (p)
  "Return the second coordinate of P."
  (pcase p
    (`(point ,_ ,y) y)))
(tel-declare point-y ((p point)) :returns nat)

(defun pareto-dominates (p q)
  "Return whether P strictly dominates Q when both coordinates are minimized.
P dominates Q when P is no worse in either coordinate and strictly
better in at least one."
  (pcase p
    (`(point ,px ,py)
     (pcase q
       (`(point ,qx ,qy)
        (and (<= px qx)
             (<= py qy)
             (or (< px qx) (< py qy))))))))
(tel-declare pareto-dominates ((p point) (q point)) :returns bool)

(defun pareto-dominated-by-any (p points)
  "Return whether some point in POINTS strictly dominates P."
  (if (null points)
      nil
    (or (pareto-dominates (car points) p)
        (pareto-dominated-by-any p (cdr points)))))
(tel-declare pareto-dominated-by-any
  ((p point) (points (list point)))
  :returns bool
  :termination-by (length points))

(defun pareto-filter (points all)
  "Keep the points of POINTS that are not dominated by any point in ALL."
  (if (null points)
      nil
    (if (pareto-dominated-by-any (car points) all)
        (pareto-filter (cdr points) all)
      (cons (car points) (pareto-filter (cdr points) all)))))
(tel-declare pareto-filter
  ((points (list point)) (all (list point)))
  :returns (list point)
  :termination-by (length points))

(defun pareto-frontier (points)
  "Return the Pareto-optimal points of POINTS."
  (pareto-filter points points))
(tel-declare pareto-frontier
  ((points (list point)))
  :returns (list point))

;;;; Basic properties of dominance

(tel-theorem point-extensional ((p point) (q point))
  :prop (implies (= (point-x p) (point-x q))
                 (= (point-y p) (point-y q))
                 :then (equal p q))
  :by ((intro hx hy)
       (cases p ((point px py)
        (cases q ((point qx qy)
                  (simp point-x point-y :at hx)
                  (simp point-x point-y :at hy)
                  (grind)))))))

(tel-theorem pareto-dominates-irreflexive ((p point))
  :prop (not (pareto-dominates p p))
  :by ((cases p ((point x y)
       (simp pareto-dominates)))))

(tel-theorem pareto-dominates-transitive ((p point) (q point) (r point))
  :prop (implies (pareto-dominates p q)
                 (pareto-dominates q r)
                 :then (pareto-dominates p r))
  :by ((intro hpq hqr)
       (cases p ((point px py)
        (cases q ((point qx qy)
         (cases r ((point rx ry)
                   (simp pareto-dominates :at hpq)
                   (simp pareto-dominates :at hqr)
                   (simp pareto-dominates)
                   (omega)))))))))

;;;; Membership in the filter

(tel-theorem dominated-by-any-of-member
    ((p point) (q point) (points (list point)))
  :prop (implies (member q points)
                 (pareto-dominates q p)
                 :then (pareto-dominated-by-any p points))
  :by ((intro hm hd)
       (induction points
         (nil (grind))
         ((cons x xs ih)
          (simp (pareto-dominated-by-any p (cons x xs)))
          (cases hm
            (head
             (left)
             (exact hd))
            ((tail b rest)
             (right)
             (exact (ih rest))))))))

(tel-theorem pareto-filter-membership
    ((p point) (points (list point)) (all (list point)))
  :prop (iff (member p (pareto-filter points all))
             (and (member p points)
                  (equal (pareto-dominated-by-any p all) nil)))
  :by ((induction points
         (nil
          (simp pareto-filter))
         ((cons x xs ih)
          (rw pareto-filter)
          (by-cases bad (pareto-dominated-by-any x all)
            (t
             (simp bad)
             (rw ih)
             (constructor)
             (goal
              (intro h)
              (obtain (hm hn) :from h)
              (constructor)
              (grind)
              (exact hn))
             (goal
              (intro h)
              (obtain (hm hn) :from h)
              (cases hm
                ((inl same)
                 (rw same :at hn)
                 (rw bad :at hn)
                 (contradiction))
                ((inr rest)
                 (constructor)
                 (exact rest)
                 (exact hn)))))
            (nil
             (simp bad)
             (constructor)
             (goal
              (intro hm)
              (cases hm
                ((inl same)
                 (rw same)
                 (constructor)
                 (simp)
                 (simpa :using bad))
                ((inr rest)
                 (have piece :from (ih))
                 (rw piece :at rest)
                 (obtain (hm hn) :from rest)
                 (constructor)
                 (grind)
                 (exact hn))))
             (goal
              (intro h)
              (obtain (hm hnd) :from h)
              (cases hm
                ((inl same)
                 (rw same)
                 (grind))
                ((inr rest)
                 (have keep (member p (pareto-filter xs all))
                       :by ((rw ih)
                            (constructor)
                            (exact rest)
                            (exact hnd)))
                 (grind))))))))))

;;;; The Pareto frontier

(tel-theorem pareto-frontier-membership
    ((p point) (points (list point)))
  :prop (iff (member p (pareto-frontier points))
             (and (member p points)
                  (equal (pareto-dominated-by-any p points) nil)))
  :by ((simp pareto-frontier)
       (exact (pareto-filter-membership p points points))))

(tel-theorem pareto-frontier-sound
    ((p point) (points (list point)))
  :prop (implies (member p (pareto-frontier points))
                 :then (and (member p points)
                            (equal (pareto-dominated-by-any p points) nil)))
  :by ((intro h)
       (have m :from (pareto-frontier-membership p points))
       (rw m :at h)
       (exact h)))

(tel-theorem pareto-frontier-complete
    ((p point) (points (list point)))
  :prop (implies (member p points)
                 (equal (pareto-dominated-by-any p points) nil)
                 :then (member p (pareto-frontier points)))
  :by ((intro hm hn)
       (have m :from (pareto-frontier-membership p points))
       (rw m)
       (constructor)
       (exact hm)
       (exact hn)))

(tel-theorem pareto-frontier-antichain
    ((p point) (q point) (points (list point)))
  :prop (implies (member p (pareto-frontier points))
                 (member q (pareto-frontier points))
                 :then (not (pareto-dominates q p)))
  :by ((intro hp hq)
       (have sp :from (pareto-frontier-sound p points hp))
       (have sq :from (pareto-frontier-sound q points hq))
       (obtain (pin pnd) :from sp)
       (obtain (qin qnd) :from sq)
       (intro hdom)
       (have bad :from (dominated-by-any-of-member p q points qin hdom))
       (rw bad :at pnd)
       (contradiction)))

;;;; A concrete frontier

(tel-theorem pareto-frontier-example ()
  :prop (equal (pareto-frontier
                (list (list 'point 2 5)
                      (list 'point 1 4)
                      (list 'point 3 3)
                      (list 'point 2 4)
                      (list 'point 4 2)
                      (list 'point 5 2)
                      (list 'point 3 4)))
               (list (list 'point 1 4)
                     (list 'point 3 3)
                     (list 'point 4 2)))
  :by (decide))

(tel-theorem pareto-frontier-equal-coordinate-dominance ()
  :prop (and (pareto-dominates (list 'point 0 1) (list 'point 0 2))
             (pareto-dominates (list 'point 1 0) (list 'point 2 0))
             (equal (pareto-frontier (list (list 'point 0 2)
                                           (list 'point 0 1)))
                    (list (list 'point 0 1)))
             (equal (pareto-frontier (list (list 'point 1 0)
                                           (list 'point 2 0)))
                    (list (list 'point 1 0))))
  :by (decide))

;;; pareto-frontier.el ends here
