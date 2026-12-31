;;; insertion-sort.el --- TAOCP Vol. 3, 5.2.1: straight insertion sort -*- lexical-binding: t; -*-

;; D. E. Knuth, The Art of Computer Programming, Vol. 3, Section 5.2.1
;; (Sorting by Insertion), straight insertion sort.
;;
;; `insert-ordered' inserts one key into a sorted list; `insertion-sort'
;; sorts a list by recursively sorting its tail and inserting the head.
;; The theorems prove the two correctness properties:
;;
;;   insert-sorted / insertion-sort-sorted:
;;       the output is sorted by <=;
;;   insertion-sort-perm:
;;       the output is a permutation of the input.
;;
;; The concrete check sorts (3 1 2 5 0) to (0 1 2 3 5).

(require 'tel)


(defun insert-ordered (x xs)
  (if (null xs)
      (list x)
    (if (<= x (car xs))
        (cons x xs)
      (cons (car xs) (insert-ordered x (cdr xs))))))
(tel-declare insert-ordered ((x nat) (xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(defun insertion-sort (xs)
  (if (null xs)
      nil
    (insert-ordered (car xs) (insertion-sort (cdr xs)))))
(tel-declare insertion-sort ((xs (list nat))) :returns (list nat)
  :termination-by (length xs))

(tel-theorem insert-perm ((x nat) (xs (list nat)))
  :prop (tel-permutation-p (insert-ordered x xs) (cons x xs))
  :by ((induction xs
         (nil (rw (insert-ordered x nil)) (grind tel-permutation-p))
         ((cons y ys ih)
          (rw (insert-ordered x (cons y ys)))
          (simp)
          (by-cases le (<= x y)
            (t (simp le))
            (nil (simp le) (grind tel-permutation-p)))))))

(tel-theorem insert-sorted ((x nat) (xs (list nat)))
  :prop (implies (tel-sorted-p #'<= xs)
                 :then (tel-sorted-p #'<= (insert-ordered x xs)))
  :by ((intro h)
       (induction xs
         (nil (rw (insert-ordered x nil)) (simp tel-sorted-p))
         ((cons y ys ih)
          (rw (insert-ordered x (cons y ys)))
          (simp)
          (by-cases le (<= x y)
            (t (simp le) (grind tel-sorted-p))
            (nil (simp le)
                 (have hys (tel-sorted-p #'<= ys) :by (grind tel-sorted-p))
                 (have hsrt :from (ih hys))
                 (have p :from (insert-perm x ys))
                 (have yx (<= y x) :by (omega))
                 (grind tel-sorted-p tel-permutation-p)))))))

(tel-theorem insertion-sort-sorted ((xs (list nat)))
  :prop (tel-sorted-p #'<= (insertion-sort xs))
  :by ((induction xs
         (nil (rw insertion-sort) (simp tel-sorted-p))
         ((cons x xs ih)
          (rw insertion-sort)
          (simp)
          (exact (insert-sorted x (insertion-sort xs) ih))))))

(tel-theorem insertion-sort-perm ((xs (list nat)))
  :prop (tel-permutation-p (insertion-sort xs) xs)
  :by ((induction xs
         (nil (rw insertion-sort) (grind tel-permutation-p))
         ((cons x xs ih)
          (rw insertion-sort)
          (simp)
          (have p :from (insert-perm x (insertion-sort xs)))
          (grind tel-permutation-p)))))

(tel-theorem insertion-example ()
  :prop (equal (insertion-sort (list 3 1 2 5 0)) (list 0 1 2 3 5))
  :by (decide))

;;; insertion-sort.el ends here
