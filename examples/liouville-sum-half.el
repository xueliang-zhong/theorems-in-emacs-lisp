;;; liouville-sum-half.el --- A sharper weak Riemann hypothesis -*- lexical-binding: t; -*-

;; Let lambda(n) = (-1)^Omega(n) be Liouville's function.  The Riemann
;; hypothesis is equivalent to the bound
;;
;;   sum_{k <= n} lambda(k) = O(n^(1/2 + epsilon))   for every epsilon > 0.
;;
;; examples/liouville-sum.el proves the exponent-1 endpoint
;;
;;   |sum_{k <= n} lambda(k)| <= n.
;;
;; This file improves the constant using the cancellation lambda(2k) =
;; -lambda(k).  It proves, for every n,
;;
;;   |sum_{k <= n} lambda(k)| <= (n + 1) / 2.
;;
;; The proof pairs the even terms with the terms they cancel: the
;; Liouville sum is the sum of the odd terms in the top half, which is
;; bounded by their count; grouping four steps at a time gives the
;; factor 1/2.  The exponent is still 1, so this remains far weaker than
;; the Riemann hypothesis, but it uses genuine cancellation rather than
;; only the sign of lambda.
;;
;; There is no Lean text in the statements or the proofs.

(require 'tel)

;;;; The least factor of a number

(defun riemann-least-factor (n)
  "Return the least divisor of N from 2 on, or N if there is none.
Trial division stops at the square root."
  (declare (ftype (function (natnum) natnum)))
  (named-let next ((d 2))
    (cond ((>= d n) n)
          ((> (* d d) n) n)
          ((= (% n d) 0) d)
          (t (next (+ d 1))))))

(tel-declare riemann-least-factor ((n nat)) nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))

(tel-theorem riemann-no-factor-past-the-root ((d nat) (n nat) (e nat))
  :prop (implies (∀ ((x nat)) (implies (<= 2 x) (< x d) :then (not (divides x n))))
                 (< n (* d d)) (<= 2 e) (< e n)
                 :then (not (divides e n)))
  :by ((intro small root two below de)
       (have keep :from de)
       (obtain ((c nat) nc) de)
       (have c2 (<= 2 c) :by (by-cases low (<= c 1)
                               (t (have z (or (= c 0) (= c 1)) :by (omega))
                                  (cases z ((inl c0) (subst c0) (grind))
                                         ((inr c1) (subst c1) (grind))))
                               (nil (omega))))
       (by-cases ed (< e d)
         (t (exact (small e two ed keep)))
         (nil (have cd (< c d) :by (grind *))
              (have cn (divides c n) :by (grind divides))
              (exact (small c c2 cd cn))))))

(tel-theorem riemann-least-factor-next-spec ((d nat) (n nat))
  :prop (implies (<= 2 d) (<= d n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e d) :then (not (divides e n))))
                 :then (and (<= 2 (riemann-least-factor/next n d))
                            (divides (riemann-least-factor/next n d) n)
                            (∀ ((e nat))
                              (implies (<= 2 e) (< e (riemann-least-factor/next n d))
                                       :then (not (divides e n))))))
  :by (fun-induction (riemann-least-factor/next n d)
        ((d at-end) (grind divides %))
        ((d before root)
         (intro two dn small)
         (have past :from (riemann-no-factor-past-the-root d n))
         (grind divides))
        ((d before below divisor) (grind %))
        ((d before below other ih) (grind %))))

(tel-theorem riemann-least-factor-spec ((n nat))
  :prop (implies (<= 2 n)
                 :then (and (<= 2 (riemann-least-factor n))
                      (divides (riemann-least-factor n) n)
                      (∀ ((e nat))
                        (implies (<= 2 e) (< e (riemann-least-factor n))
                                 :then (not (divides e n))))))
  :by ((intro h)
       (unfold riemann-least-factor)
       (apply (riemann-least-factor-next-spec 2 n))
       (all-goals (omega))))

(tel-theorem riemann-least-factor-at-least-two ((n nat))
  :prop (implies (<= 2 n) :then (<= 2 (riemann-least-factor n)))
  :by ((intro h) (obtain (two rest) (riemann-least-factor-spec n h)) (exact two)))

(tel-theorem riemann-least-factor-unique ((n nat) (q nat))
  :prop (implies (<= 2 n) (<= 2 q) (divides q n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e q) :then (not (divides e n))))
                 :then (= (riemann-least-factor n) q))
  :by ((intro h a b c) (have s :from (riemann-least-factor-spec n h)) (grind)))

(defun riemann-prime-p (p)
  (declare (ftype (function (natnum) boolean)))
  (and (<= 2 p) (= (riemann-least-factor p) p)))
(tel-declare riemann-prime-p ((p nat)) bool)

;;;; Omega and lambda

(defun riemann-omega-count (n)
  "Return the number of prime factors of N, counted with multiplicity."
  (declare (ftype (function (natnum) natnum)))
  (if (<= n 1)
      0
    (+ 1 (riemann-omega-count (/ n (riemann-least-factor n))))))

(tel-declare riemann-omega-count ((n nat)) nat
  :termination-by n
  :using ((riemann-least-factor-at-least-two n)))

(tel-theorem riemann-least-factor-prime ((n nat))
  :prop (implies (<= 2 n) :then (riemann-prime-p (riemann-least-factor n)))
  :by ((intro h)
       (obtain (two (d least)) (riemann-least-factor-spec n h))
       (have u (= (riemann-least-factor (riemann-least-factor n)) (riemann-least-factor n))
             :by ((apply (riemann-least-factor-unique (riemann-least-factor n)
                                                      (riemann-least-factor n)))
                  (all-goals (grind divides))))
       (simp riemann-prime-p u two)))

(tel-theorem riemann-omega-prime-times ((m nat))
  :prop (∀ ((p nat) (k nat))
          (implies (riemann-prime-p p) (<= 1 k) (<= k m)
                   :then (= (riemann-omega-count (* p k)) (+ 1 (riemann-omega-count k)))))
  :by (induction m
        (zero (intro p k hp hk hm) (omega))
        ((succ m ih)
         (intro p k hp hk hm)
         (have prime :from hp)
         (simp riemann-prime-p :at hp)
         (obtain (p2 pp) hp)
         (have pk (<= 2 (* p k)) :by (grind *))
         (obtain (q2 (qd least)) (riemann-least-factor-spec (* p k) pk))
         (have qp (<= (riemann-least-factor (* p k)) p) :by (grind divides))
         (rw (riemann-omega-count (* p k)))
         (have big (not (<= (* p k) 1)) :by (omega))
         (simp big)
         (generalize (riemann-least-factor (* p k)) q :as hq)
         (by-cases same (= q p)
           (t (subst same) (grind /))
           (nil
            (have smaller (< q p) :by (omega))
            (obtain (two-p (p-self p-least)) (riemann-least-factor-spec p p2))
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
            (have lk (= (riemann-least-factor (* q j)) q)
                  :by ((apply (riemann-least-factor-unique (* q j) q))
                       (all-goals (grind * divides))))
            (have swap (= (* p (* q j)) (* q (* p j))) :by (grind))
            (have e1 (= (/ (* p (* q j)) q) (* p j)) :by ((rw swap) (grind /)))
            (have e2 (= (riemann-omega-count (* q j)) (+ 1 (riemann-omega-count j)))
                  :by ((rw (riemann-omega-count (* q j)))
                       (have nb (not (<= (* q j) 1)) :by (grind *))
                       (simp nb lk) (grind /)))
            (have jm (<= j m) :by (grind *))
            (have i :from (ih p j prime j1 jm))
            (rw e1) (omega))))))

(defun riemann-liouville (n)
  "Return Liouville's function lambda(n) = (-1)^Omega(n)."
  (declare (ftype (function (natnum) (member -1 1))))
  (if (= (% (riemann-omega-count n) 2) 0) 1 -1))

(tel-declare riemann-liouville ((n nat)) int)

(tel-theorem riemann-liouville-sign ((n nat))
  :prop (or (= (riemann-liouville n) 1) (= (riemann-liouville n) -1))
  :by ((unfold riemann-liouville) (grind)))

(tel-theorem riemann-two-prime ()
  :prop (riemann-prime-p 2)
  :by (decide))

(tel-theorem riemann-liouville-twice ((n nat))
  :prop (implies (<= 1 n) :then (= (riemann-liouville (* 2 n)) (- (riemann-liouville n))))
  :by ((intro h)
       (have p :from riemann-two-prime)
       (have le (<= n n) :by (omega))
       (have o :from (riemann-omega-prime-times n 2 n p h le))
       (unfold riemann-liouville)
       (rw o)
       (omega)))

;;;; The summatory Liouville function

(defun riemann-liouville-sum (n)
  "Return the sum of lambda(k) for 1 <= k <= N."
  (declare (ftype (function (natnum) integer)))
  (if (= n 0)
      0
    (+ (riemann-liouville n) (riemann-liouville-sum (- n 1)))))

(tel-declare riemann-liouville-sum ((n nat)) int
  :termination-by n)

(defun riemann-odd-sum (n)
  "Return the sum of lambda(k) over odd k with 1 <= k <= N."
  (declare (ftype (function (natnum) integer)))
  (if (= n 0)
      0
    (if (= (% n 2) 1)
        (+ (riemann-liouville n) (riemann-odd-sum (- n 1)))
      (riemann-odd-sum (- n 1)))))

(tel-declare riemann-odd-sum ((n nat)) int
  :termination-by n)

(tel-theorem riemann-sum-odd-pair ((m nat))
  :prop (and (= (riemann-liouville-sum (* 2 m))
                (- (riemann-odd-sum (* 2 m)) (riemann-liouville-sum m)))
             (= (riemann-liouville-sum (+ (* 2 m) 1))
                (- (riemann-odd-sum (+ (* 2 m) 1)) (riemann-liouville-sum m))))
  :by (induction m
        (zero
         (simp riemann-liouville-sum riemann-odd-sum riemann-liouville))
        ((succ m ih)
         (obtain (even-eq odd-eq) ih)
         (have lt (= (riemann-liouville (* 2 (+ m 1))) (- (riemann-liouville (+ m 1))))
               :by ((apply (riemann-liouville-twice (+ m 1))) (all-goals (omega))))
         (have lo (= (riemann-liouville-sum (* 2 (+ m 1)))
                     (+ (riemann-liouville (* 2 (+ m 1)))
                        (riemann-liouville-sum (+ (* 2 m) 1))))
               :by ((rw (riemann-liouville-sum (* 2 (+ m 1))))
                    (have pos (not (= (* 2 (+ m 1)) 0)) :by (omega))
                    (simp pos)
                    (have sub (= (- (* 2 (+ m 1)) 1) (+ (* 2 m) 1)) :by (omega))
                    (rw sub)))
         (have oo (= (riemann-odd-sum (* 2 (+ m 1)))
                     (riemann-odd-sum (+ (* 2 m) 1)))
               :by ((rw (riemann-odd-sum (* 2 (+ m 1))))
                    (have pos (not (= (* 2 (+ m 1)) 0)) :by (omega))
                    (have mod (= (% (* 2 (+ m 1)) 2) 0) :by (omega))
                    (simp pos mod)
                    (have sub (= (- (* 2 (+ m 1)) 1) (+ (* 2 m) 1)) :by (omega))
                    (rw sub)))
         (have lo2 (= (riemann-liouville-sum (+ (* 2 m) 1))
                      (+ (riemann-liouville (+ (* 2 m) 1))
                         (riemann-liouville-sum (* 2 m))))
               :by ((rw (riemann-liouville-sum (+ (* 2 m) 1)))
                    (have pos (not (= (+ (* 2 m) 1) 0)) :by (omega))
                    (simp pos)))
         (have oo2 (= (riemann-odd-sum (+ (* 2 m) 1))
                      (+ (riemann-liouville (+ (* 2 m) 1))
                         (riemann-odd-sum (* 2 m))))
               :by ((rw (riemann-odd-sum (+ (* 2 m) 1)))
                    (have pos (not (= (+ (* 2 m) 1) 0)) :by (omega))
                    (have mod (= (% (+ (* 2 m) 1) 2) 1) :by (omega))
                    (simp pos mod)))
         (have lo3 (= (riemann-liouville-sum (+ (* 2 (+ m 1)) 1))
                      (+ (riemann-liouville (+ (* 2 (+ m 1)) 1))
                         (riemann-liouville-sum (* 2 (+ m 1)))))
               :by ((rw (riemann-liouville-sum (+ (* 2 (+ m 1)) 1)))
                    (have pos (not (= (+ (* 2 (+ m 1)) 1) 0)) :by (omega))
                    (simp pos)))
         (have oo3 (= (riemann-odd-sum (+ (* 2 (+ m 1)) 1))
                      (+ (riemann-liouville (+ (* 2 (+ m 1)) 1))
                         (riemann-odd-sum (* 2 (+ m 1)))))
               :by ((rw (riemann-odd-sum (+ (* 2 (+ m 1)) 1)))
                    (have pos (not (= (+ (* 2 (+ m 1)) 1) 0)) :by (omega))
                    (have mod (= (% (+ (* 2 (+ m 1)) 1) 2) 1) :by (omega))
                    (simp pos mod)))
         (have lm (= (riemann-liouville-sum (+ m 1))
                     (+ (riemann-liouville (+ m 1)) (riemann-liouville-sum m)))
               :by ((rw (riemann-liouville-sum (+ m 1)))
                    (have pos (not (= (+ m 1) 0)) :by (omega))
                    (simp pos)))
         (constructor)
         (all-goals (simp-all lo lo2 oo oo2 lo3 oo3 lt lm even-eq odd-eq))
         (all-goals (omega)))))

(tel-theorem riemann-sum-odd ((n nat))
  :prop (= (riemann-liouville-sum n)
           (- (riemann-odd-sum n) (riemann-liouville-sum (/ n 2))))
  :by ((by-cases ev (= (% n 2) 0)
         (t
          (have eq (= n (* 2 (/ n 2))) :by (omega))
          (obtain (p q) (riemann-sum-odd-pair (/ n 2)))
          (rw eq)
          (have half (= (/ (* 2 (/ n 2)) 2) (/ n 2)) :by (grind /))
          (rw half)
          (exact p))
         (nil
          (have eq (= n (+ (* 2 (/ n 2)) 1)) :by (omega))
          (obtain (p q) (riemann-sum-odd-pair (/ n 2)))
          (rw eq)
          (have half (= (/ (+ (* 2 (/ n 2)) 1) 2) (/ n 2)) :by (grind /))
          (rw half)
          (exact q)))))

(defun riemann-odd-count (n)
  "Return the number of odd positive integers at most N."
  (declare (ftype (function (natnum) natnum)))
  (/ (+ n 1) 2))

(tel-declare riemann-odd-count ((n nat)) nat)

(tel-theorem riemann-odd-interval-bound ((m nat) (n nat))
  :prop (implies (<= m n)
                 :then (and (<= (- (- (riemann-odd-count n) (riemann-odd-count m)))
                          (- (riemann-odd-sum n) (riemann-odd-sum m)))
                      (<= (- (riemann-odd-sum n) (riemann-odd-sum m))
                          (- (riemann-odd-count n) (riemann-odd-count m)))))
  :by (induction n
        (zero
         (intro h)
         (have m0 (= m 0) :by (omega))
         (subst m0)
         (simp riemann-odd-sum riemann-odd-count))
        ((succ n ih)
         (intro h)
         (by-cases top (= m (+ n 1))
           (t
            (subst top)
            (simp riemann-odd-count))
           (nil
            (have mn (<= m n) :by (omega))
            (have i :from (ih mn))
            (obtain (lo hi) i)
            (have s :from (riemann-liouville-sign (+ n 1)))
            (by-cases ev (= (% (+ n 1) 2) 0)
              (t
               (have oeq (= (riemann-odd-sum (+ n 1)) (riemann-odd-sum n))
                     :by ((rw (riemann-odd-sum (+ n 1)))
                          (have pos (not (= (+ n 1) 0)) :by (omega))
                          (have mod (= (% (+ n 1) 2) 0) :by (omega))
                          (simp pos mod)))
               (have ceq (= (riemann-odd-count (+ n 1)) (riemann-odd-count n))
                     :by ((unfold riemann-odd-count) (grind /)))
               (rw oeq ceq)
               (constructor)
               (exact lo)
               (exact hi))
              (nil
               (have oeq (= (riemann-odd-sum (+ n 1))
                            (+ (riemann-liouville (+ n 1)) (riemann-odd-sum n)))
                     :by ((rw (riemann-odd-sum (+ n 1)))
                          (have pos (not (= (+ n 1) 0)) :by (omega))
                          (have mod (= (% (+ n 1) 2) 1) :by (omega))
                          (simp pos mod)))
               (have ceq (= (riemann-odd-count (+ n 1))
                            (+ 1 (riemann-odd-count n)))
                     :by ((unfold riemann-odd-count) (grind /)))
               (rw oeq ceq)
               (cases s
                 ((inl pos)
                  (rw pos)
                  (constructor)
                  (all-goals (omega)))
                 ((inr neg)
                  (rw neg)
                  (constructor)
                  (all-goals (omega)))))))))))

(defun riemann-odd-top-sum (n)
  "Return the sum of lambda(k) over odd k with floor(n/2) < k <= n."
  (declare (ftype (function (natnum) integer)))
  (- (riemann-odd-sum n) (riemann-odd-sum (/ n 2))))

(tel-declare riemann-odd-top-sum ((n nat)) int)

(tel-theorem riemann-odd-top-bound ((n nat))
  :prop (and (<= (- (- (riemann-odd-count n) (riemann-odd-count (/ n 2))))
                 (riemann-odd-top-sum n))
             (<= (riemann-odd-top-sum n)
                 (- (riemann-odd-count n) (riemann-odd-count (/ n 2)))))
  :by ((unfold riemann-odd-top-sum)
       (have half (<= (/ n 2) n) :by (grind /))
       (have h :from (riemann-odd-interval-bound (/ n 2) n half))
       (exact h)))

(tel-theorem riemann-top-count-bound ((n nat))
  :prop (<= (- (riemann-odd-count n) (riemann-odd-count (/ n 2)))
            (the int (/ (+ n 3) 4)))
  :by ((unfold riemann-odd-count) (omega)))

(tel-theorem riemann-top-split-bound ((n nat))
  :prop (<= (+ (/ (+ n 3) 4) (/ (+ (/ n 4) 1) 2))
            (/ (+ n 1) 2))
  :by (omega))

(tel-theorem riemann-sum-four-step ((n nat))
  :prop (= (riemann-liouville-sum n)
           (+ (riemann-odd-top-sum n) (riemann-liouville-sum (/ n 4))))
  :by ((unfold riemann-odd-top-sum)
       (have h1 :from (riemann-sum-odd n))
       (have h2 :from (riemann-sum-odd (/ n 2)))
       (have q (= (/ (/ n 2) 2) (/ n 4)) :by (grind /))
       (rw q :at h2)
       (omega)))

(defun riemann-four-step-sum (n)
  "Return the four-step recurrence version of the Liouville sum."
  (declare (ftype (function (natnum) integer)))
  (if (= n 0)
      0
    (+ (riemann-odd-top-sum n) (riemann-four-step-sum (/ n 4)))))

(tel-declare riemann-four-step-sum ((n nat)) int
  :termination-by n)

(tel-theorem riemann-four-step-eq ((n nat))
  :prop (= (riemann-four-step-sum n) (riemann-liouville-sum n))
  :by (fun-induction (riemann-four-step-sum n)
        (() (simp riemann-liouville-sum))
        (((x nat) h ih)
         (rw ih)
         (have s :from (riemann-sum-four-step x))
         (rw (<- s)))))

(tel-theorem riemann-four-step-bound ((n nat))
  :prop (and (<= (- (riemann-four-step-sum n)) (/ (+ n 1) 2))
             (<= (riemann-four-step-sum n) (/ (+ n 1) 2)))
  :by (fun-induction (riemann-four-step-sum n)
        (() (simp riemann-four-step-sum))
        (((x nat) h ih)
         (obtain (ihlo ihhi) ih)
         (have tb :from (riemann-odd-top-bound x))
         (obtain (tlo thi) tb)
         (have cb :from (riemann-top-count-bound x))
         (have sb :from (riemann-top-split-bound x))
         (constructor)
         (all-goals (omega)))))

(tel-theorem riemann-sum-half-bound ((n nat))
  :prop (and (<= (- (riemann-liouville-sum n)) (/ (+ n 1) 2))
             (<= (riemann-liouville-sum n) (/ (+ n 1) 2)))
  :by ((have e :from (riemann-four-step-eq n))
       (have b :from (riemann-four-step-bound n))
       (rw (<- e))
       (exact b)))

(tel-theorem riemann-sum-bound ((n nat))
  :prop (and (<= (- (riemann-liouville-sum n)) n)
             (<= (riemann-liouville-sum n) n))
  :by (induction n
        (zero (simp riemann-liouville-sum))
        ((succ n ih)
         (rw riemann-liouville-sum)
         (have s :from (riemann-liouville-sign (+ n 1)))
         (cases s
           ((inl one)
            (rw one)
            (grind))
           ((inr minus)
            (rw minus)
            (grind))))))

;;; liouville-sum-half.el ends here
