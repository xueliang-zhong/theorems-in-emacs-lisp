;;; binomial-row-sum.el --- The sum of a row of Pascal's triangle is 2^n -*- lexical-binding: t; -*-

;; Graham, Knuth and Patashnik, Concrete Mathematics (binomial coefficients
;; and the binomial theorem), and D. E. Knuth, The Art of Computer
;; Programming, Vol. 1 (binomial coefficients):
;;
;;     C(n,0) + C(n,1) + ... + C(n,n) = 2^n.
;;
;; We build the rows of Pascal's triangle by Pascal's recurrence and prove
;; that each new row doubles the sum of the previous row.  The extra
;; `pascal-row-example' computes row 5 as (1 5 10 10 5 1).

(require 'tel)


(defun pow2 (m)
  (if (= m 0) 1 (* 2 (pow2 (- m 1)))))
(tel-declare pow2 ((m nat)) :returns nat :termination-by m)

(defun list-sum (xs)
  (if (null xs) 0 (+ (car xs) (list-sum (cdr xs)))))
(tel-declare list-sum ((xs (list nat))) :returns nat :termination-by (length xs))

(defun adjacent-sums (row)
  (if (null row)
      nil
    (if (null (cdr row))
        nil
      (cons (+ (car row) (car (cdr row)))
            (adjacent-sums (cdr row))))))
(tel-declare adjacent-sums ((row (list nat))) :returns (list nat) :termination-by (length row))

(tel-theorem adjacent-sums-two ((x nat) (y nat) (ys (list nat)))
  :prop (equal (adjacent-sums (cons x (cons y ys)))
               (cons (+ x y) (adjacent-sums (cons y ys))))
  :by ((rw (adjacent-sums (cons x (cons y ys))))
       (simp)))

(tel-theorem list-sum-cons ((x nat) (xs (list nat)))
  :prop (= (list-sum (cons x xs)) (+ x (list-sum xs)))
  :by ((rw (list-sum (cons x xs)))
       (simp)))

(tel-theorem adjacent-sums-sum ((row (list nat)))
  :prop (implies (consp row)
                 :then (= (+ (list-sum (adjacent-sums row))
                             (car row)
                             (car (last row)))
                          (* 2 (list-sum row))))
  :by ((intro h)
       (induction row
         (nil (grind))
         ((cons x rest ih)
          (cases rest
            (nil (simp adjacent-sums list-sum) (omega))
            ((cons y ys)
             (rw adjacent-sums-two)
             (rw list-sum-cons)
             (rw (list-sum (cons x (cons y ys))))
             (simp)
             (have ne (not (equal (cons y ys) nil)) :by (grind))
             (have ih2 :from (ih ne))
             (grind)))))))

(tel-theorem list-sum-append ((xs (list nat)) (ys (list nat)))
  :prop (= (list-sum (append xs ys)) (+ (list-sum xs) (list-sum ys)))
  :by ((induction xs
         (nil (simp (list-sum nil)))
         ((cons x xs ih)
          (simp)
          (rw (list-sum (cons x (append xs ys))))
          (rw (list-sum (cons x xs)))
          (simp)
          (rw ih)
          (omega)))))

(tel-theorem list-sum-single ((c nat))
  :prop (= (list-sum (list c)) c)
  :by ((simp list-sum)))

(defun last-elem (xs)
  (if (null xs)
      0
    (if (null (cdr xs))
        (car xs)
      (last-elem (cdr xs)))))
(tel-declare last-elem ((xs (list nat))) :returns nat
  :termination-by (length xs))

(tel-theorem last-elem-append-single ((xs (list nat)) (c nat))
  :prop (= (last-elem (append xs (list c))) c)
  :by ((induction xs
         (nil (simp last-elem))
         ((cons x xs ih)
          (simp)
          (rw (last-elem (cons x (append xs (list c)))))
          (simp)
          (exact ih)))))

(tel-theorem last-elem-last ((row (list nat)))
  :prop (implies (consp row)
                 :then (= (last-elem row) (car (last row))))
  :by ((intro h)
       (induction row
         (nil (grind))
         ((cons x rest ih)
          (cases rest
            (nil (simp last-elem))
            ((cons y ys)
             (rw (last-elem (cons x (cons y ys))))
             (simp)
             (have ne (not (equal (cons y ys) nil)) :by (grind))
             (have ih2 :from (ih ne))
             (rw ih2)
             (simp)))))))

(defun pascal-next (row)
  (cons 1 (append (adjacent-sums row) (list 1))))
(tel-declare pascal-next ((row (list nat))) :returns (list nat))

(defun pascal-row (n)
  (if (= n 0)
      (list 1)
    (pascal-next (pascal-row (- n 1)))))
(tel-declare pascal-row ((n nat)) :returns (list nat) :termination-by n)

(tel-theorem last-elem-pascal-next ((row (list nat)))
  :prop (= (last-elem (pascal-next row)) 1)
  :by ((rw (pascal-next row))
       (rw (last-elem (cons 1 (append (adjacent-sums row) (list 1)))))
       (simp)
       (exact (last-elem-append-single (adjacent-sums row) 1))))

(tel-theorem pascal-next-good ((row (list nat)))
  :prop (and (consp (pascal-next row))
             (= (car (pascal-next row)) 1)
             (= (last-elem (pascal-next row)) 1))
  :by ((rw (pascal-next row))
       (rw (last-elem (cons 1 (append (adjacent-sums row) (list 1)))))
       (simp)
       (exact (last-elem-append-single (adjacent-sums row) 1))))

(tel-theorem pascal-row-good ((n nat))
  :prop (and (consp (pascal-row n))
             (= (car (pascal-row n)) 1)
             (= (last-elem (pascal-row n)) 1))
  :by (induction n
        (zero (rw pascal-row) (simp last-elem))
        ((succ n ih)
         (rw pascal-row)
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne)
         (exact (pascal-next-good (pascal-row n))))))

(tel-theorem pascal-next-sum ((row (list nat)))
  :prop (implies (consp row)
                 (= (car row) 1)
                 (= (last-elem row) 1)
                 :then (= (list-sum (pascal-next row)) (* 2 (list-sum row))))
  :by ((intro hc hf hl)
       (rw (pascal-next row))
       (have h1 (= (list-sum (cons 1 (append (adjacent-sums row) (list 1))))
                   (+ 1 (list-sum (append (adjacent-sums row) (list 1)))))
             :by (exact (list-sum-cons 1 (append (adjacent-sums row) (list 1)))))
       (rw h1)
       (have h2 (= (list-sum (append (adjacent-sums row) (list 1)))
                   (+ (list-sum (adjacent-sums row)) (list-sum (list 1))))
             :by (exact (list-sum-append (adjacent-sums row) (list 1))))
       (rw h2)
       (rw list-sum-single)
       (have adj :from (adjacent-sums-sum row hc))
       (have hlast :from (last-elem-last row hc))
       (omega)))

(tel-theorem pascal-row-sum-double ((n nat))
  :prop (= (list-sum (pascal-row (+ n 1))) (* 2 (list-sum (pascal-row n))))
  :by ((rw pascal-row)
       (have ne (not (= (+ n 1) 0)) :by (omega))
       (simp ne)
       (obtain (hc hf hl) :from (pascal-row-good n))
       (exact (pascal-next-sum (pascal-row n) hc hf hl))))

(tel-theorem pascal-row-sum ((n nat))
  :prop (= (list-sum (pascal-row n)) (pow2 n))
  :by (induction n
        (zero (rw pascal-row) (simp last-elem) (rw list-sum-single) (simp pow2))
        ((succ n ih)
         (have dbl :from (pascal-row-sum-double n))
         (rw dbl)
         (rw ih)
         (rw (pow2 (+ n 1)))
         (have ne (not (= (+ n 1) 0)) :by (omega))
         (simp ne))))

(tel-theorem pascal-row-example ()
  :prop (equal (pascal-row 5) (list 1 5 10 10 5 1))
  :by (decide))

;;; binomial-row-sum.el ends here
