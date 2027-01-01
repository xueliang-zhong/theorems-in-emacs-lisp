;;; erdos-szekeres-5.el --- The Erdos-Szekeres theorem for five distinct numbers -*- lexical-binding: t; -*-

;; Paul Erdos and George Szekeres (1935) proved that every sequence of
;; (r - 1)(s - 1) + 1 distinct real numbers contains an increasing
;; subsequence of length r or a decreasing subsequence of length s.
;;
;; The first nontrivial case is r = s = 3: every sequence of 5 distinct
;; numbers contains an increasing or decreasing subsequence of length 3.
;; This file proves the finite order-type statement for all 5! = 120
;; permutations of {0, 1, 2, 3, 4}.  A sequence of five distinct numbers
;; has the same increasing/decreasing subsequences as its rank
;; permutation, so this is the finite combinatorial content of the
;; r = s = 3 case.
;;
;; A permutation is encoded in base 5 as a 5-digit integer code, least
;; significant digit first, below 5^5 = 3125.  Codes that are not
;; permutations are ignored; the remaining 120 codes are checked.

(require 'tel)

(defun es5-digit (code k)
  "Return the k-th base-5 digit of CODE, zero-based from the low end."
  (if (= k 0)
      (% code 5)
    (es5-digit (/ code 5) (- k 1))))
(tel-declare es5-digit ((code nat) (k nat)) :returns nat
  :termination-by k)

(defun es5-perm-p (code)
  "Return t when the five base-5 digits of CODE are all distinct."
  (let* ((a (es5-digit code 0))
         (b (es5-digit code 1))
         (c (es5-digit code 2))
         (d (es5-digit code 3))
         (e (es5-digit code 4)))
    (and (not (= a b)) (not (= a c)) (not (= a d)) (not (= a e))
         (not (= b c)) (not (= b d)) (not (= b e))
         (not (= c d)) (not (= c e))
         (not (= d e)))))
(tel-declare es5-perm-p ((code nat)) :returns bool)

(defun es5-triple-monotone (a b c)
  "Return t when A, B, C are strictly increasing or strictly decreasing."
  (or (and (< a b) (< b c))
      (and (> a b) (> b c))))
(tel-declare es5-triple-monotone ((a nat) (b nat) (c nat)) :returns bool)

(defun es5-has-monotone-triple (code)
  "Return t when the permutation CODE has a monotone subsequence of length 3."
  (let* ((a (es5-digit code 0))
         (b (es5-digit code 1))
         (c (es5-digit code 2))
         (d (es5-digit code 3))
         (e (es5-digit code 4)))
    (or (es5-triple-monotone a b c)
        (es5-triple-monotone a b d)
        (es5-triple-monotone a b e)
        (es5-triple-monotone a c d)
        (es5-triple-monotone a c e)
        (es5-triple-monotone a d e)
        (es5-triple-monotone b c d)
        (es5-triple-monotone b c e)
        (es5-triple-monotone b d e)
        (es5-triple-monotone c d e))))
(tel-declare es5-has-monotone-triple ((code nat)) :returns bool)

(defun es5-code-ok (code)
  "Return t when CODE is not a permutation, or has a monotone length-3 subsequence."
  (if (es5-perm-p code)
      (es5-has-monotone-triple code)
    t))
(tel-declare es5-code-ok ((code nat)) :returns bool)

(defun es5-check-loop (code)
  "Check base-5 codes CODE, CODE+1, ..., 3124."
  (if (>= code 3125)
      t
    (if (es5-code-ok code)
        (es5-check-loop (+ code 1))
      nil)))
(tel-declare es5-check-loop ((code nat)) :returns bool
  :termination-by (max 0 (- 3125 code)))

(defun es5-check-all ()
  "Return t when every permutation of {0,1,2,3,4} has a monotone triple."
  (es5-check-loop 0))
(tel-declare es5-check-all () :returns bool)

(tel-theorem erdos-szekeres-five ()
  :prop (es5-check-all)
  :by (decide))

;; The bound 5 is sharp: the permutation 2, 1, 4, 3 of length 4 has no
;; monotone subsequence of length 3.
(tel-theorem erdos-szekeres-four-sharp ()
  :prop (and (= (es5-digit 482 0) 2)
             (= (es5-digit 482 1) 1)
             (= (es5-digit 482 2) 4)
             (= (es5-digit 482 3) 3)
             (not (es5-triple-monotone 2 1 4))
             (not (es5-triple-monotone 2 1 3))
             (not (es5-triple-monotone 2 4 3))
             (not (es5-triple-monotone 1 4 3)))
  :by (decide))

;;; erdos-szekeres-5.el ends here
