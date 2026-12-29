;;; reverse-twice.el --- List reversal is an involution -*- lexical-binding: t; -*-

;; Reversing a finite list twice gives back the original list.  This is
;; a basic structural induction property of lists.

(require 'tel)

(tel-theorem reverse-twice ((xs (list nat)))
  :prop (equal (reverse (reverse xs)) xs)
  :by (induction xs
        (nil (simp))
        ((cons x xs ih)
         (grind))))

;;; reverse-twice.el ends here
