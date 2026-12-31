;;; compiler-tail-recursion.el --- Accumulator introduction for tail calls -*- lexical-binding: t; -*-

;; A classic compiler transformation turns a non-tail-recursive list
;; reversal into a tail-recursive one by adding an accumulator.  Here
;; rev-acc uses a named-let loop, and rev-acc-correct proves that the
;; accumulator version returns exactly the same list as rev.

(require 'tel)

(defun rev (xs)
  "Return the reverse of the list XS."
  (if (null xs)
      nil
    (append (rev (cdr xs)) (list (car xs)))))
(tel-declare rev ((xs (list int))) :returns (list int)
  :termination-by (length xs))

(defun rev-acc (xs)
  "Return the reverse of XS with a tail-recursive accumulator loop."
  (named-let loop ((rest xs) (acc nil))
    (if (null rest)
        acc
      (loop (cdr rest) (cons (car rest) acc)))))
(tel-declare rev-acc ((xs (list int))) :returns (list int)
  :loops ((loop ((rest (list int)) (acc (list int))) (list int)
           :termination-by (length rest))))

(tel-theorem append-associative
    ((xs (list int)) (ys (list int)) (zs (list int)))
  :prop (equal (append (append xs ys) zs)
               (append xs (append ys zs)))
  :by (induction xs
        (nil (simp))
        ((cons x xs ih)
         (simp))))

(tel-theorem append-nil ((xs (list int)))
  :prop (equal (append xs nil) xs)
  :by (induction xs
        (nil (simp))
        ((cons x xs ih)
         (simp))))

(tel-theorem rev-acc-loop-correct
    ((xs (list int)) (rest (list int)) (acc (list int)))
  :prop (equal (rev-acc/loop xs rest acc)
               (append (rev rest) acc))
  :by ((fun-induction (rev-acc/loop xs rest acc))
       (all-goals (grind rev append-associative))))

(tel-theorem rev-acc-correct ((xs (list int)))
  :prop (equal (rev-acc xs) (rev xs))
  :by ((have step :from (rev-acc-loop-correct xs xs nil))
       (unfold rev-acc)
       (rw step)
       (rw append-nil)))

(tel-theorem rev-acc-example ()
  :prop (equal (rev-acc '(1 2 3 4)) '(4 3 2 1))
  :by (decide))

;;; compiler-tail-recursion.el ends here
