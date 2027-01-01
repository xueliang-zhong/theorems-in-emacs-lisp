;;; ramsey-3-3.el --- Ramsey's theorem for triangles: R(3, 3) = 6 -*- lexical-binding: t; -*-

;; Frank P. Ramsey (1930) proved that every infinite set of vertices with
;; its pairs coloured in finitely many colours contains an infinite
;; monochromatic complete subgraph.  The finite version asks for the least
;; R(r, s) such that every red/blue colouring of the edges of K_{R(r,s)}
;; has a red K_r or a blue K_s.
;;
;; This file proves the classic first value:
;;
;;     R(3, 3) = 6.
;;
;; Upper bound: `ramsey-3-3-upper' is stated for an arbitrary colouring
;; function c of the edges of K_6 whose values are 0 or 1.  At vertex 0 the
;; five incident colours are 0 or 1, so some three neighbours p < q < r
;; have the same colour as 0.  If one of the three edges among p, q, r has
;; that colour, it forms a triangle with 0; otherwise all three edges
;; among p, q, r have the other colour and form a monochromatic triangle.
;; `ramsey-extend' proves this last step, and `five-three' supplies the
;; pigeonhole triple.
;;
;; Lower bound: `ramsey-3-3-colouring-of-five' exhibits a red/blue
;; colouring of the edges of K_5 with no monochromatic triangle: colour a
;; 5-cycle red and its five diagonals blue.  The edges of K_5 are encoded
;; by the first ten positions of the same 15-bit edge mask used for K_6;
;; the witness mask is 1222.
;;
;; All statements and proofs are in TEL, with no raw Lean escapes.

(require 'tel)

(tel-theorem five-three ((a nat) (b nat) (c nat) (d nat) (e nat))
  :prop (implies (or (= a 0) (= a 1))
                 (or (= b 0) (= b 1))
                 (or (= c 0) (= c 1))
                 (or (= d 0) (= d 1))
                 (or (= e 0) (= e 1))
                 :then (or (and (= a b) (= a c))
                           (and (= a b) (= a d))
                           (and (= a b) (= a e))
                           (and (= a c) (= a d))
                           (and (= a c) (= a e))
                           (and (= a d) (= a e))
                           (and (= b c) (= b d))
                           (and (= b c) (= b e))
                           (and (= b d) (= b e))
                           (and (= c d) (= c e))))
  :by (grind))

(tel-theorem ramsey-extend ((c (function (nat nat) nat)) (p nat) (q nat) (r nat))
  :prop (implies (< 0 p) (< p q) (< q r) (< r 6)
                 (or (= (funcall c 0 p) 0) (= (funcall c 0 p) 1))
                 (= (funcall c 0 p) (funcall c 0 q))
                 (= (funcall c 0 p) (funcall c 0 r))
                 (or (= (funcall c p q) 0) (= (funcall c p q) 1))
                 (or (= (funcall c p r) 0) (= (funcall c p r) 1))
                 (or (= (funcall c q r) 0) (= (funcall c q r) 1))
           :then (∃ ((i nat) (j nat) (k nat))
                    (and (< i j) (< j k) (< k 6)
                         (= (funcall c i j) (funcall c i k))
                         (= (funcall c i j) (funcall c j k)))))
  :by ((intro h00 h01 h02 h03 hc0 hc1 hc2 hcpq hcpr hcqr)
       (by-cases hpq (= (funcall c p q) (funcall c 0 p))
         (t (exists 0) (exists p) (exists q)
            (grind))
         (nil
          (by-cases hpr (= (funcall c p r) (funcall c 0 p))
            (t (exists 0) (exists p) (exists r)
               (grind))
            (nil
             (by-cases hqr (= (funcall c q r) (funcall c 0 p))
               (t (exists 0) (exists q) (exists r)
                  (grind))
               (nil
                (exists p) (exists q) (exists r)
                (grind)))))))))

(tel-theorem ramsey-3-3-upper ((c (function (nat nat) nat)))
  :prop (implies (∀ ((i nat) (j nat))
                    (implies (< i 6) (< j 6) (< i j)
                             :then (or (= (funcall c i j) 0)
                                       (= (funcall c i j) 1))))
                :then (∃ ((i nat) (j nat) (k nat))
                         (and (< i j) (< j k) (< k 6)
                              (= (funcall c i j) (funcall c i k))
                              (= (funcall c i j) (funcall c j k)))))
  :by ((intro h)
       (have c01 (or (= (funcall c 0 1) 0) (= (funcall c 0 1) 1)) :by (grind))
       (have c02 (or (= (funcall c 0 2) 0) (= (funcall c 0 2) 1)) :by (grind))
       (have c03 (or (= (funcall c 0 3) 0) (= (funcall c 0 3) 1)) :by (grind))
       (have c04 (or (= (funcall c 0 4) 0) (= (funcall c 0 4) 1)) :by (grind))
       (have c05 (or (= (funcall c 0 5) 0) (= (funcall c 0 5) 1)) :by (grind))
       (have h5 :from (five-three (funcall c 0 1) (funcall c 0 2)
                                  (funcall c 0 3) (funcall c 0 4)
                                  (funcall c 0 5) c01 c02 c03 c04 c05))
       (cases h5
          ((inl h0)
            (obtain (hab hac) :from h0)
            (apply (ramsey-extend c 1 2 3))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h1)
            (obtain (hab hac) :from h1)
            (apply (ramsey-extend c 1 2 4))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h2)
            (obtain (hab hac) :from h2)
            (apply (ramsey-extend c 1 2 5))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h3)
            (obtain (hab hac) :from h3)
            (apply (ramsey-extend c 1 3 4))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h4)
            (obtain (hab hac) :from h4)
            (apply (ramsey-extend c 1 3 5))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h5)
            (obtain (hab hac) :from h5)
            (apply (ramsey-extend c 1 4 5))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h6)
            (obtain (hab hac) :from h6)
            (apply (ramsey-extend c 2 3 4))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h7)
            (obtain (hab hac) :from h7)
            (apply (ramsey-extend c 2 3 5))
            (all-goals (grind)))
          ((inr hrest)
           (cases hrest
          ((inl h8)
            (obtain (hab hac) :from h8)
            (apply (ramsey-extend c 2 4 5))
            (all-goals (grind)))
          ((inr hrest)
           (obtain (hab hac) :from hrest)
            (apply (ramsey-extend c 3 4 5))
            (all-goals (grind))))))))))))))))))))))

;;;; The lower-bound colouring of K_5

(defun ramsey-edge-index (i j)
  "Return the bit position of edge (I, J) in K_6, for 0 <= I < J <= 5."
  (cond
   ((= i 0) (cond ((= j 1) 0)
                  ((= j 2) 1)
                  ((= j 3) 2)
                  ((= j 4) 3)
                  (t 4)))
   ((= i 1) (cond ((= j 2) 5)
                  ((= j 3) 6)
                  ((= j 4) 7)
                  (t 8)))
   ((= i 2) (cond ((= j 3) 9)
                  ((= j 4) 10)
                  (t 11)))
   ((= i 3) (cond ((= j 4) 12)
                  (t 13)))
   (t 14)))
(tel-declare ramsey-edge-index ((i nat) (j nat)) :returns nat)

(defun ramsey-bit (m k)
  "Return bit K of M, where K is zero-based."
  (if (= k 0)
      (% m 2)
    (ramsey-bit (/ m 2) (- k 1))))
(tel-declare ramsey-bit ((m nat) (k nat)) :returns nat
  :termination-by k)

(defun ramsey-edge-color (m i j)
  "Return the colour (0 red or 1 blue) of edge (I, J) in the mask M."
  (ramsey-bit m (ramsey-edge-index i j)))
(tel-declare ramsey-edge-color ((m nat) (i nat) (j nat)) :returns nat)

;; Bit positions set in 1222 are 1, 2, 6, 7, 10: the five diagonals
;; (0,2), (0,3), (1,3), (1,4), (2,4) are blue; the 5-cycle is red.
(tel-theorem ramsey-3-3-colouring-of-five ()
  :prop (and
         (= (ramsey-edge-color 1222 0 1) 0)
         (= (ramsey-edge-color 1222 0 2) 1)
         (= (ramsey-edge-color 1222 0 3) 1)
         (= (ramsey-edge-color 1222 0 4) 0)
         (= (ramsey-edge-color 1222 1 2) 0)
         (= (ramsey-edge-color 1222 1 3) 1)
         (= (ramsey-edge-color 1222 1 4) 1)
         (= (ramsey-edge-color 1222 2 3) 0)
         (= (ramsey-edge-color 1222 2 4) 1)
         (= (ramsey-edge-color 1222 3 4) 0)
         ;; No triangle is monochromatic.
         (not (and (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 0 2))
                   (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 1 2))))
         (not (and (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 0 3))
                   (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 1 3))))
         (not (and (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 0 4))
                   (= (ramsey-edge-color 1222 0 1)
                      (ramsey-edge-color 1222 1 4))))
         (not (and (= (ramsey-edge-color 1222 0 2)
                      (ramsey-edge-color 1222 0 3))
                   (= (ramsey-edge-color 1222 0 2)
                      (ramsey-edge-color 1222 2 3))))
         (not (and (= (ramsey-edge-color 1222 0 2)
                      (ramsey-edge-color 1222 0 4))
                   (= (ramsey-edge-color 1222 0 2)
                      (ramsey-edge-color 1222 2 4))))
         (not (and (= (ramsey-edge-color 1222 0 3)
                      (ramsey-edge-color 1222 0 4))
                   (= (ramsey-edge-color 1222 0 3)
                      (ramsey-edge-color 1222 3 4))))
         (not (and (= (ramsey-edge-color 1222 1 2)
                      (ramsey-edge-color 1222 1 3))
                   (= (ramsey-edge-color 1222 1 2)
                      (ramsey-edge-color 1222 2 3))))
         (not (and (= (ramsey-edge-color 1222 1 2)
                      (ramsey-edge-color 1222 1 4))
                   (= (ramsey-edge-color 1222 1 2)
                      (ramsey-edge-color 1222 2 4))))
         (not (and (= (ramsey-edge-color 1222 1 3)
                      (ramsey-edge-color 1222 1 4))
                   (= (ramsey-edge-color 1222 1 3)
                      (ramsey-edge-color 1222 3 4))))
         (not (and (= (ramsey-edge-color 1222 2 3)
                      (ramsey-edge-color 1222 2 4))
                   (= (ramsey-edge-color 1222 2 3)
                      (ramsey-edge-color 1222 3 4)))))
  :by (decide))

;;; ramsey-3-3.el ends here
