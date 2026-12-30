;;; handshaking.el --- Handshaking lemma parity -*- lexical-binding: t; -*-

;; In any finite graph the sum of the degrees is twice the number of
;; edges, hence even.  Modulo 2, the degree sum equals the number of
;; odd-degree vertices.  Therefore every finite graph has an even
;; number of odd-degree vertices.

(require 'tel)

(defun degree-sum (xs)
  "Return the sum of the degrees in XS."
  (declare (ftype (function (list) natnum)))
  (if (null xs)
      0
    (+ (car xs) (degree-sum (cdr xs)))))
(tel-declare degree-sum ((xs (list nat))) nat :termination-by (length xs))

(defun odd-degree-count (xs)
  "Return how many entries of XS are odd."
  (declare (ftype (function (list) natnum)))
  (if (null xs)
      0
    (if (= (% (car xs) 2) 1)
        (+ 1 (odd-degree-count (cdr xs)))
      (odd-degree-count (cdr xs)))))
(tel-declare odd-degree-count ((xs (list nat))) nat :termination-by (length xs))

(tel-theorem handshaking-parity ((xs (list nat)))
  :prop (= (% (degree-sum xs) 2) (% (odd-degree-count xs) 2))
  :by (induction xs
        (nil (simp degree-sum odd-degree-count))
        ((cons x xs ih)
         (rw (degree-sum (cons x xs)))
         (rw (odd-degree-count (cons x xs)))
         (simp)
         (by-cases ev (= (% x 2) 0)
           (t (have mod (= (% x 2) 0) :by (omega))
              (simp mod) (omega))
           (nil (have mod (= (% x 2) 1) :by (omega))
                (simp mod) (omega))))))

(tel-theorem handshaking-even-odd ((xs (list nat)))
  :prop (implies (= (% (degree-sum xs) 2) 0)
                 :then (= (% (odd-degree-count xs) 2) 0))
  :by ((intro h)
       (have p :from (handshaking-parity xs))
       (omega)))

;;; handshaking.el ends here
