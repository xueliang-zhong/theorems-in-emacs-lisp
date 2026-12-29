;;; map-length.el --- map preserves length -*- lexical-binding: t; -*-

;; Applying a function to every element of a finite list does not change
;; its length.  This is another basic structural induction on lists.

(require 'tel)

(tel-theorem map-length ((f (function (nat) nat)) (xs (list nat)))
  :prop (= (length (mapcar f xs)) (length xs))
  :by (induction xs
        (nil (simp))
        ((cons x xs ih)
         (have m (equal (mapcar f (cons x xs))
                        (cons (funcall f x) (mapcar f xs)))
               :by (grind))
         (rw m)
         (simp))))

;;; map-length.el ends here
