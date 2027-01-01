;;; ramanujan-taxicab.el --- Ramanujan's taxicab number 1729 -*- lexical-binding: t; -*-

;; Ramanujan's taxi-cab number 1729 is the famous number that is a sum
;; of two positive cubes in two different ways:
;;
;;     1729 = 1^3 + 12^3 = 9^3 + 10^3.
;;
;; (Hardy recalled telling Ramanujan that 1729 seemed a dull number;
;; Ramanujan immediately gave this pair of decompositions.)
;;
;; `ramanujan-count-a' and `ramanujan-count-b' count representations
;; n = a^3 + b^3 with 1 <= a <= b <= limit.  The theorem checks the two
;; representations of 1729, checks the count 2 with limit 12, and also
;; checks 4104 = 2^3 + 16^3 = 9^3 + 15^3.

(require 'tel)

(defun ramanujan-cube (x)
  "Return X^3."
  (* x x x))
(tel-declare ramanujan-cube ((x nat)) :returns nat)

(defun ramanujan-pair-p (n a b)
  "Return t if 1 <= A <= B and A^3 + B^3 = N."
  (and (<= 1 a) (<= a b) (= (+ (ramanujan-cube a) (ramanujan-cube b)) n)))
(tel-declare ramanujan-pair-p ((n nat) (a nat) (b nat)) :returns bool)

(defun ramanujan-count-b (n a b steps)
  "Count b' = B, B+1, ... for STEPS values with ramanujan-pair-p N A b'."
  (if (= steps 0)
      0
    (if (ramanujan-pair-p n a b)
        (+ 1 (ramanujan-count-b n a (+ b 1) (- steps 1)))
      (ramanujan-count-b n a (+ b 1) (- steps 1)))))
(tel-declare ramanujan-count-b ((n nat) (a nat) (b nat) (steps nat)) :returns nat
  :termination-by steps)

(defun ramanujan-count-a (n limit a steps)
  "Count valid pairs for a' = A, A+1, ... over STEPS values."
  (cond ((= steps 0) 0)
        ((> a limit) 0)
        (t (+ (ramanujan-count-b n a a (+ 1 (- limit a)))
              (ramanujan-count-a n limit (+ a 1) (- steps 1))))))
(tel-declare ramanujan-count-a ((n nat) (limit nat) (a nat) (steps nat)) :returns nat
  :termination-by steps)

(defun ramanujan-cube-count (n limit)
  "Count representations n = a^3 + b^3 with 1 <= a <= b <= LIMIT."
  (ramanujan-count-a n limit 1 limit))
(tel-declare ramanujan-cube-count ((n nat) (limit nat)) :returns nat)

(tel-theorem ramanujan-taxicab-1729 ()
  :prop (and (= (+ (ramanujan-cube 1) (ramanujan-cube 12)) 1729)
             (= (+ (ramanujan-cube 9) (ramanujan-cube 10)) 1729)
             (ramanujan-pair-p 1729 1 12)
             (ramanujan-pair-p 1729 9 10)
             (= (ramanujan-cube-count 1729 12) 2)
             (= (ramanujan-cube-count 1729 11) 1)
             (= (ramanujan-cube-count 1729 9) 0)
             (= (+ (ramanujan-cube 2) (ramanujan-cube 16)) 4104)
             (= (+ (ramanujan-cube 9) (ramanujan-cube 15)) 4104)
             (= (ramanujan-cube-count 4104 16) 2))
  :by (decide))

;;; ramanujan-taxicab.el ends here
