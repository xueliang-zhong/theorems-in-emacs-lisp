;;; cauchy-schwarz.el --- Cauchy-Schwarz inequality for finite integer vectors -*- lexical-binding: t; -*-

;; The Cauchy-Schwarz inequality in any finite dimension says
;;
;;     (sum_i x_i y_i)^2 <= (sum_i x_i^2) (sum_i y_i^2).
;;
;; A vector is represented by a list of coordinate pairs (x . y), so the
;; two sides always refer to the same indices.  We prove the inequality
;; from Lagrange's identity:
;;
;;     (sum_i x_i^2)(sum_i y_i^2) - (sum_i x_i y_i)^2
;;       = sum_{i<j} (x_i y_j - x_j y_i)^2,
;;
;; whose right-hand side is a sum of squares and hence nonnegative.
;; Everything is exact integer arithmetic, and no real numbers or
;; square roots are needed.

(require 'tel)

;;;; Sums over coordinate pairs

(defun cs-norm-left (pairs)
  "Return the sum of the squares of the left coordinates of PAIRS."
  (if (null pairs)
      0
    (+ (* (car (car pairs)) (car (car pairs)))
       (cs-norm-left (cdr pairs)))))
(tel-declare cs-norm-left ((pairs (list (cons int int)))) :returns int
  :termination-by (length pairs))

(defun cs-norm-right (pairs)
  "Return the sum of the squares of the right coordinates of PAIRS."
  (if (null pairs)
      0
    (+ (* (cdr (car pairs)) (cdr (car pairs)))
       (cs-norm-right (cdr pairs)))))
(tel-declare cs-norm-right ((pairs (list (cons int int)))) :returns int
  :termination-by (length pairs))

(defun cs-dot (pairs)
  "Return the dot product of the coordinate pairs in PAIRS."
  (if (null pairs)
      0
    (+ (* (car (car pairs)) (cdr (car pairs)))
       (cs-dot (cdr pairs)))))
(tel-declare cs-dot ((pairs (list (cons int int)))) :returns int
  :termination-by (length pairs))

;; The squares of the 2x2 minors with the first pair fixed.
(defun cs-cross-row (p rest)
  "Return the sum over Q in REST of (p.x * q.y - q.x * p.y)^2."
  (if (null rest)
      0
    (let ((d (- (* (car p) (cdr (car rest)))
                (* (car (car rest)) (cdr p)))))
      (+ (* d d) (cs-cross-row p (cdr rest))))))
(tel-declare cs-cross-row ((p (cons int int)) (rest (list (cons int int))))
  :returns int
  :termination-by (length rest))

(defun cs-lagrange (pairs)
  "Return the sum of squared 2x2 minors over all pairs of PAIRS."
  (if (null pairs)
      0
    (+ (cs-cross-row (car pairs) (cdr pairs))
       (cs-lagrange (cdr pairs)))))
(tel-declare cs-lagrange ((pairs (list (cons int int)))) :returns int
  :termination-by (length pairs))

;;;; Squares are nonnegative

(tel-theorem cs-int-square-nonnegative ((x int))
  :prop (<= 0 (* x x))
  :by (grind *))

;;;; Expanding one row of minors

(tel-theorem cs-cross-row-expansion
    ((p (cons int int)) (rest (list (cons int int))))
  :prop (= (cs-cross-row p rest)
           (- (+ (* (cs-norm-right rest) (* (car p) (car p)))
                 (* (cs-norm-left rest) (* (cdr p) (cdr p))))
              (* (* 2 (car p) (cdr p)) (cs-dot rest))))
  :by (induction rest
        (nil (simp (cs-cross-row p nil) (cs-norm-right nil)
                   (cs-norm-left nil) (cs-dot nil)))
        ((cons q qs ih)
         (simp (cs-cross-row p (cons q qs)))
         (simp (cs-norm-right (cons q qs)))
         (simp (cs-norm-left (cons q qs)))
         (simp (cs-dot (cons q qs)))
         (rw ih)
         (grind))))

(tel-theorem cs-cross-row-nonnegative
    ((p (cons int int)) (rest (list (cons int int))))
  :prop (<= 0 (cs-cross-row p rest))
  :by (induction rest
        (nil (simp (cs-cross-row p nil)))
        ((cons q qs ih)
         (simp (cs-cross-row p (cons q qs)))
         (have sq (<= 0 (* (- (* (car p) (cdr q))
                               (* (car q) (cdr p)))
                            (- (* (car p) (cdr q))
                               (* (car q) (cdr p)))))
               :by (exact (cs-int-square-nonnegative
                           (- (* (car p) (cdr q))
                              (* (car q) (cdr p))))))
         (omega))))

(tel-theorem cs-lagrange-nonnegative
    ((pairs (list (cons int int))))
  :prop (<= 0 (cs-lagrange pairs))
  :by (induction pairs
        (nil (simp (cs-lagrange nil)))
        ((cons p rest ih)
         (simp (cs-lagrange (cons p rest)))
         (have row :from (cs-cross-row-nonnegative p rest))
         (omega))))

;;;; Lagrange's identity and Cauchy-Schwarz

(tel-theorem cs-lagrange-identity
    ((pairs (list (cons int int))))
  :prop (= (* (cs-norm-left pairs) (cs-norm-right pairs))
           (+ (* (cs-dot pairs) (cs-dot pairs))
              (cs-lagrange pairs)))
  :by (induction pairs
        (nil (simp (cs-norm-left nil) (cs-norm-right nil)
                   (cs-dot nil) (cs-lagrange nil)))
        ((cons p rest ih)
         (have row :from (cs-cross-row-expansion p rest))
         (simp (cs-lagrange (cons p rest)))
         (simp (cs-norm-left (cons p rest)))
         (simp (cs-norm-right (cons p rest)))
         (simp (cs-dot (cons p rest)))
         (grind))))

(tel-theorem cauchy-schwarz
    ((pairs (list (cons int int))))
  :prop (<= (* (cs-dot pairs) (cs-dot pairs))
            (* (cs-norm-left pairs) (cs-norm-right pairs)))
  :by ((have lagrange :from (cs-lagrange-identity pairs))
       (have nonnegative :from (cs-lagrange-nonnegative pairs))
       (grind)))

;;;; Concrete checks

(tel-theorem cs-examples ()
  :prop (and (= (cs-dot '((1 . 2) (3 . 4))) 14)
             (= (cs-norm-left '((1 . 2) (3 . 4))) 10)
             (= (cs-norm-right '((1 . 2) (3 . 4))) 20)
             (= (cs-lagrange '((1 . 2) (3 . 4))) 4)
             (= (cs-dot '((1 . 0) (0 . 1))) 0)
             (= (cs-dot '((2 . 3) (4 . 6))) 30)
             (= (cs-norm-left '((2 . 3) (4 . 6))) 20)
             (= (cs-norm-right '((2 . 3) (4 . 6))) 45))
  :by (simp cs-dot cs-norm-left cs-norm-right cs-lagrange cs-cross-row))

;;; cauchy-schwarz.el ends here
