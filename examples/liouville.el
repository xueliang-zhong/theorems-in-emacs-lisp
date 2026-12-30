;;; liouville.el --- A Goldbach problem for the Liouville function -*- lexical-binding: t; -*-

;; lambda(n) is (-1)^Omega(n), where Omega(n) counts the prime factors of
;; n with multiplicity.  Every prime has lambda = -1, so Goldbach's
;; conjecture implies that every even N >= 4 is a + b with
;; lambda(a) = lambda(b) = -1.  That weaker statement is open too:
;; Mangerel proved it for large even N, assuming the generalised Riemann
;; hypothesis (arXiv:2412.17199).
;;
;; This file proves, with no assumption:
;;
;; - lambda(x k) = lambda(x) lambda(k), from a definition of Omega by
;;   trial division;
;; - every multiple of 5, 7, 8, 11, 13 and 17 has such a split, and so
;;   has 2k whenever lambda(k) = -1.  That is 80% of the even numbers up
;;   to 20,000, though no share is proved here;
;; - every even N from 4 to 200 has one, by computation.
;;
;; The functions run in Emacs too, where recursion is limited by
;; `max-lisp-eval-depth'.  Their loops are written with named-let, which
;; Emacs runs without going deeper, so only Omega itself recurses, as
;; deep as n has prime factors.
;;
;; The last theorem is the open problem itself, without a proof, so
;; `tel check' reports it as incomplete and exits with 1.  There is no Lean
;; in the proofs: (grind divides cl-gcd) and the like bring what is known
;; of divisibility, gcd, products and quotients.

(require 'tel)

;;;; The least factor of a number

(defun liouville-least-factor (n)
  "Return the least divisor of N from 2 on, or N if there is none.
Trial division stops at the square root."
  (declare (ftype (function (natnum) natnum)))
  (named-let next ((d 2))
    (cond ((>= d n) n)
          ((> (* d d) n) n)
          ((= (% n d) 0) d)
          (t (next (+ d 1))))))

(tel-declare liouville-least-factor ((n nat)) nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))

;; Why the square root is enough: a factor e at least d has a partner n/e
;; below d.
(tel-theorem no-factor-past-the-root ((d nat) (n nat) (e nat))
  :prop (implies (∀ ((x nat)) (implies (<= 2 x) (< x d) :then (not (divides x n))))
                 (< n (* d d)) (<= 2 e) (< e n)
                 :then (not (divides e n)))
  :by ((intro small root two below de)
       (have keep :from de)
       (obtain ((c nat) nc) de)
       (have c2 (<= 2 c) :by (by-cases low (<= c 1)
                               (t (have z (or (= c 0) (= c 1)) :by (omega))
                                  (cases z ((inl c0) (subst c0) (grind)) ((inr c1) (subst c1) (grind))))
                               (nil (omega))))
       (by-cases ed (< e d)
         (t (exact (small e two ed keep)))
         (nil (have cd (< c d) :by (grind *))
              (have cn (divides c n) :by (grind divides))
              (exact (small c c2 cd cn))))))

(tel-theorem least-factor-next-spec ((d nat) (n nat))
  :prop (implies (<= 2 d) (<= d n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e d) :then (not (divides e n))))
                 :then (and (<= 2 (liouville-least-factor/next n d)) (divides (liouville-least-factor/next n d) n)
                            (∀ ((e nat)) (implies (<= 2 e) (< e (liouville-least-factor/next n d))
                                                       :then (not (divides e n))))))
  :by (fun-induction (liouville-least-factor/next n d)
        ((d at-end) (grind divides %))
        ((d before root)
         (intro two dn small)
         (have past :from (no-factor-past-the-root d n))
         (grind divides))
        ((d before below divisor) (grind %))
        ((d before below other ih) (grind %))))

(tel-theorem least-factor-spec ((n nat))
  :prop (implies (<= 2 n)
                 :then (and (<= 2 (liouville-least-factor n)) (divides (liouville-least-factor n) n)
                      (∀ ((e nat)) (implies (<= 2 e) (< e (liouville-least-factor n)) :then (not (divides e n))))))
  :by ((intro h) (unfold liouville-least-factor) (apply (least-factor-next-spec 2 n)) (all-goals (omega))))

(tel-theorem least-factor-at-least-two ((n nat))
  :prop (implies (<= 2 n) :then (<= 2 (liouville-least-factor n)))
  :by ((intro h) (obtain (two rest) (least-factor-spec n h)) (exact two)))

(tel-theorem least-factor-unique ((n nat) (q nat))
  :prop (implies (<= 2 n) (<= 2 q) (divides q n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e q) :then (not (divides e n))))
                 :then (= (liouville-least-factor n) q))
  :by ((intro h a b c) (have s :from (least-factor-spec n h)) (grind)))

(defun liouville-prime-p (p)
  (declare (ftype (function (natnum) boolean)))
  (and (<= 2 p) (= (liouville-least-factor p) p)))
(tel-declare liouville-prime-p ((p nat)) bool)

;;;; Omega and lambda

(defun liouville-omega-count (n)
  (declare (ftype (function (natnum) natnum)))
  (if (<= n 1) 0 (+ 1 (liouville-omega-count (/ n (liouville-least-factor n))))))
(tel-declare liouville-omega-count ((n nat)) nat :termination-by n :using ((least-factor-at-least-two n)))

(defun liouville (n)
  (declare (ftype (function (natnum) (member -1 1))))
  (if (= (% (liouville-omega-count n) 2) 0) 1 -1))
(tel-declare liouville ((n nat)) int)

(tel-theorem omega-prime-times ((m nat))
  :prop (∀ ((p nat) (k nat))
          (implies (liouville-prime-p p) (<= 1 k) (<= k m) :then (= (liouville-omega-count (* p k)) (+ 1 (liouville-omega-count k)))))
  :by (induction m
        (zero (intro p k hp hk hm) (omega))
        ((succ m ih)
         (intro p k hp hk hm)
         (have prime :from hp)
         (simp liouville-prime-p :at hp)
         (obtain (p2 pp) hp)
         (have pk (<= 2 (* p k)) :by (grind *))
         (obtain (q2 (qd least)) (least-factor-spec (* p k) pk))
         (have qp (<= (liouville-least-factor (* p k)) p) :by (grind divides))
         (rw (liouville-omega-count (* p k)))
         (have big (not (<= (* p k) 1)) :by (omega))
         (simp big)
         (generalize (liouville-least-factor (* p k)) q :as hq)
         (by-cases same (= q p)
           ;; The least factor is p itself.
           (t (subst same) (grind /))
           ;; A smaller least factor shares nothing with p, so it divides k.
           (nil
            (have smaller (< q p) :by (omega))
            (obtain (two-p (p-self p-least)) (least-factor-spec p p2))
            (rw pp :at p-least)
            (have coprime (= (cl-gcd q p) 1)
                  :by (by-cases one (= (cl-gcd q p) 1)
                        (t (exact one))
                        (nil (exfalso)
                             (have below (<= (cl-gcd q p) q) :by (grind cl-gcd))
                             (by-cases less (< (cl-gcd q p) q)
                               (t (grind cl-gcd divides))
                               (nil (have eq (= (cl-gcd q p) q) :by (omega))
                                    (grind cl-gcd))))))
            (have qk (divides q k) :by (grind divides cl-gcd))
            (obtain ((j nat) e) qk)
            (subst e)
            (have j1 (<= 1 j) :by (grind *))
            (have lk (= (liouville-least-factor (* q j)) q)
                  :by ((apply (least-factor-unique (* q j) q))
                       (all-goals (grind * divides))))
            (have swap (= (* p (* q j)) (* q (* p j))) :by (grind))
            (have e1 (= (/ (* p (* q j)) q) (* p j)) :by ((rw swap) (grind /)))
            (have e2 (= (liouville-omega-count (* q j)) (+ 1 (liouville-omega-count j)))
                  :by ((rw (liouville-omega-count (* q j)))
                       (have nb (not (<= (* q j) 1)) :by (grind *))
                       (simp nb lk) (grind /)))
            (have jm (<= j m) :by (grind *))
            (have i :from (ih p j prime j1 jm))
            (rw e1) (omega))))))

;;;; Lambda is completely multiplicative

(tel-theorem least-factor-prime ((n nat))
  :prop (implies (<= 2 n) :then (liouville-prime-p (liouville-least-factor n)))
  :by ((intro h)
       (obtain (two (d least)) (least-factor-spec n h))
       (have u (= (liouville-least-factor (liouville-least-factor n)) (liouville-least-factor n))
             :by ((apply (least-factor-unique (liouville-least-factor n) (liouville-least-factor n)))
                  (all-goals (grind divides))))
       (simp liouville-prime-p u two)))

(tel-theorem omega-mul ((m nat))
  :prop (∀ ((x nat) (k nat))
          (implies (<= 1 x) (<= x m) (<= 1 k)
                   :then (= (liouville-omega-count (* x k)) (+ (liouville-omega-count x) (liouville-omega-count k)))))
  :by (induction m
        (zero (intro x k a b c) (omega))
        ((succ m ih)
         (intro x k a b c)
         (by-cases one (= x 1)
           (t (subst one) (have z (= (liouville-omega-count 1) 0) :by (decide)) (simp z))
           (nil
            (have two (<= 2 x) :by (omega))
            (have prime :from (least-factor-prime x two))
            (obtain (p2 (d least)) (least-factor-spec x two))
            (generalize (liouville-least-factor x) p :as hp)
            (obtain ((j nat) e) d)
            (subst e)
            (have j1 (<= 1 j) :by (grind *))
            (have jm (<= j m) :by (grind *))
            (have ox (= (liouville-omega-count (* p j)) (+ 1 (liouville-omega-count j)))
                  :by ((rw (liouville-omega-count (* p j)))
                       (have nb (not (<= (* p j) 1)) :by (grind *))
                       (simp nb hp) (grind /)))
            (have swap (= (* (* p j) k) (* p (* j k))) :by (grind))
            (have jk1 (<= 1 (* j k)) :by (grind *))
            (have jk (<= (* j k) (* j k)) :by (omega))
            (have t1 :from (omega-prime-times (* j k) p (* j k) prime jk1 jk))
            (have t2 :from (ih j k j1 jm c))
            (rw swap) (omega))))))

(tel-theorem liouville-mul ((x nat) (k nat))
  :prop (implies (<= 1 x) (<= 1 k) :then (= (liouville (* x k)) (* (liouville x) (liouville k))))
  :by ((intro a b) (have le (<= x x) :by (omega))
       (have o :from (omega-mul x x k a le b))
       (unfold liouville) (grind)))

(tel-theorem liouville-sign ((n nat)) :prop (or (= (liouville n) 1) (= (liouville n) -1))
  :by ((unfold liouville) (grind)))

;;;; Infinitely many N at once

(defun liouville-both-odd (a b)
  (declare (ftype (function (natnum natnum) boolean)))
  (and (= (liouville a) -1) (= (liouville b) -1)))
(tel-declare liouville-both-odd ((a nat) (b nat)) bool)
(defun liouville-both-even (a b)
  (declare (ftype (function (natnum natnum) boolean)))
  (and (= (liouville a) 1) (= (liouville b) 1)))
(tel-declare liouville-both-even ((a nat) (b nat)) bool)

(defun liouville-split-p (n a b)
  (declare (ftype (function (natnum natnum natnum) boolean)))
  (and (= (+ a b) n) (<= 1 a) (<= 1 b) (liouville-both-odd a b)))
(tel-declare liouville-split-p ((n nat) (a nat) (b nat)) bool)

;; A number c with a split of each sign gives a split of every c k.
(tel-theorem multiples ((c nat) (k nat) (x nat) (y nat) (u nat) (v nat))
  :prop (implies (<= 1 k) (<= 1 x) (<= 1 y) (<= 1 u) (<= 1 v) (= (+ x y) c) (= (+ u v) c)
                 (liouville-both-even x y) (liouville-both-odd u v)
                 :then (∃ ((a nat) (b nat)) (liouville-split-p (* c k) a b)))
  :by ((intro hk hx hy hu hv sxy suv ev od)
       (have mx :from (liouville-mul x k hx hk)) (have my :from (liouville-mul y k hy hk))
       (have mu :from (liouville-mul u k hu hk)) (have mv :from (liouville-mul v k hv hk))
       (have s :from (liouville-sign k))
       (have px (< 0 (* x k)) :by (grind *))
       (have py (< 0 (* y k)) :by (grind *))
       (have pu (< 0 (* u k)) :by (grind *))
       (have pv (< 0 (* v k)) :by (grind *))
       (have sum1 (= (+ (* x k) (* y k)) (* c k)) :by ((rw (<- sxy)) (grind)))
       (have sum2 (= (+ (* u k) (* v k)) (* c k)) :by ((rw (<- suv)) (grind)))
       (simp liouville-both-even liouville-both-odd :at (ev od))
       (cases s
         ((inl one) (exists (* u k)) (exists (* v k)) (simp liouville-split-p liouville-both-odd) (grind))
         ((inr minus) (exists (* x k)) (exists (* y k)) (simp liouville-split-p liouville-both-odd) (grind)))))

(tel-theorem twice ((k nat))
  :prop (implies (<= 1 k) (= (liouville k) -1) :then (liouville-split-p (* 2 k) k k))
  :by ((intro h e) (simp liouville-split-p liouville-both-odd e) (omega)))

(tel-theorem fives ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 5 k) a b)))
  :by ((intro h) (apply (multiples 5 k 1 4 2 3 h)) (all-goals (decide))))
(tel-theorem sevens ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 7 k) a b)))
  :by ((intro h) (apply (multiples 7 k 1 6 2 5 h)) (all-goals (decide))))
(tel-theorem eights ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 8 k) a b)))
  :by ((intro h) (apply (multiples 8 k 4 4 3 5 h)) (all-goals (decide))))
(tel-theorem elevens ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 11 k) a b)))
  :by ((intro h) (apply (multiples 11 k 1 10 3 8 h)) (all-goals (decide))))
(tel-theorem thirteens ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 13 k) a b)))
  :by ((intro h) (apply (multiples 13 k 4 9 2 11 h)) (all-goals (decide))))
(tel-theorem seventeens ((k nat)) :prop (implies (<= 1 k) :then (∃ ((a nat) (b nat)) (liouville-split-p (* 17 k) a b)))
  :by ((intro h) (apply (multiples 17 k 1 16 5 12 h)) (all-goals (decide))))

;;;; Every even N up to a bound, by computation

(defun liouville-has-split (n)
  "Return t if N is a + b with a, b > 0 and both of odd Omega."
  (declare (ftype (function (natnum) boolean)))
  (named-let next ((a 1))
    (cond ((>= a n) nil)
          ((liouville-both-odd a (- n a)) t)
          (t (next (+ a 1))))))
(tel-declare liouville-has-split ((n nat)) bool
  :loops ((next ((a nat)) bool :termination-by (max 0 (- n a)))))

(defun liouville-all-split (n)
  "Return t if every even number from 4 to N has such a split."
  (declare (ftype (function (natnum) boolean)))
  (named-let next ((m 4))
    (cond ((> m n) t)
          ((and (= (% m 2) 0) (not (liouville-has-split m))) nil)
          (t (next (+ m 1))))))
(tel-declare liouville-all-split ((n nat)) bool
  :loops ((next ((m nat)) bool :termination-by (max 0 (- (+ n 1) m)))))

(tel-theorem has-split-sound ((n nat) (a nat))
  :prop (implies (liouville-has-split/next n a)
                 :then (∃ ((b nat)) (and (<= a b) (< b n) (liouville-both-odd b (- n b)))))
  :by ((fun-induction (liouville-has-split/next n a)) (all-goals (grind))))

(tel-theorem all-split-sound ((n nat) (start nat) (m nat))
  :prop (implies (liouville-all-split/next n start) (<= start m) (<= m n) (= (% m 2) 0)
                 :then (liouville-has-split m))
  :by ((fun-induction (liouville-all-split/next n start)) (all-goals (grind))))

(tel-theorem up-to-two-hundred () :prop (liouville-all-split 200) :by (decide))

(tel-theorem small ((n nat))
  :prop (implies (<= 4 n) (<= n 200) (= (% n 2) 0)
                 :then (∃ ((a nat) (b nat)) (liouville-split-p n a b)))
  :by ((intro a b c)
       (have all :from up-to-two-hundred) (unfold liouville-all-split :at all)
       (have h :from (all-split-sound 200 4 n all a b c)) (unfold liouville-has-split :at h)
       (obtain ((m nat) (one (below odd))) (has-split-sound n 1 h))
       (exists m) (exists (- n m)) (simp liouville-split-p odd) (omega)))

;; The open problem itself, stated and not proved.
(tel-theorem liouville-goldbach ()
  :prop (∀ ((n nat))
          (implies (= (% n 2) 0) (<= 4 n)
                   :then (∃ ((a nat) (b nat)) (liouville-split-p n a b)))))

;;; liouville.el ends here
