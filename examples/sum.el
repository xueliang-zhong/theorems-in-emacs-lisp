;;; sum.el --- Functions with theorems beside them -*- lexical-binding: t; -*-

(require 'tel)

;;;; Recursion on a number

(defun my-sum-to (n)
  "Return the sum of the numbers from 0 to N."
  (declare (ftype (function (natnum) natnum)))
  (if (= n 0) 0 (+ n (my-sum-to (- n 1)))))

(tel-declare my-sum-to ((n nat)) nat
  :termination-by n)

(tel-theorem my-sum-to-closed ((n nat))
  :prop (= (* 2 (my-sum-to n)) (* n (+ n 1)))
  :by (induction n
        (zero (simp my-sum-to))
        ((succ n ih)
         (rw my-sum-to)
         (grind))))

;;;; Recursion on a list

(defun my-total (xs)
  "Return the sum of the list XS."
  (declare (ftype (function (list) integer)))
  (if (null xs) 0 (+ (car xs) (my-total (cdr xs)))))

(tel-declare my-total ((xs (list int))) int
  :termination-by (length xs))

(tel-theorem my-total-append ((xs (list int)) (ys (list int)))
  :prop (= (my-total (append xs ys)) (+ (my-total xs) (my-total ys)))
  :by (induction xs
        ;; The call to unfold: my-total alone would unfold (my-total ys) too.
        (nil (simp (my-total nil)))
        ((cons x xs ih) (grind my-total))))

;;;; Division and preconditions

(defun my-half (a)
  "Return A divided by 2, rounded towards zero."
  (declare (ftype (function (integer) integer)))
  (/ a 2))

(tel-declare my-half ((a int)) int)

(defun my-ratio (a b)
  "Return A divided by B, which must not be zero."
  (declare (ftype (function (integer (and integer (not (member 0)))) integer)))
  (let ((q (/ a b)))
    (cond ((< q 0) (- q))
          (t q))))

(tel-declare my-ratio ((a int) (b int)) int
  :requires (/= b 0))

(tel-theorem my-ratio-half ((a int))
  :prop (implies (>= a 0) :then (= (my-ratio a 2) (my-half a)))
  :by ((intro h)
       (have q-positive (>= (/ a 2) 0) :by (omega))
       (unfold my-ratio my-half)
       (split)
       (all-goals (omega))))

;; The theorem above is only about a >= 0; this one covers every input.
;; tel mutate found that the branch for a negative quotient had none.
(tel-theorem my-ratio-is-abs ((a int) (b int))
  :prop (implies (/= b 0) :then (= (my-ratio a b) (abs (/ a b))))
  :by ((intro h) (unfold my-ratio) (split (n (omega)) (p (omega)))))

;;; sum.el ends here
