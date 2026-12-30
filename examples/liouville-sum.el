;;; riemann.el --- An extremely weak Riemann hypothesis -*- lexical-binding: t; -*-

;; Let lambda(n) = (-1)^Omega(n) be Liouville's function.  The Riemann
;; hypothesis is equivalent to the bound
;;
;;   sum_{k <= n} lambda(k) = O(n^(1/2 + epsilon))   for every epsilon > 0.
;;
;; The following is the same statement with all cancellation dropped:
;;
;;   |sum_{k <= n} lambda(k)| <= n.
;;
;; It has exponent 1 instead of 1/2 + epsilon, and it is far too weak to
;; say anything about the zeros of the zeta function.  Even so it is the
;; endpoint of the Liouville-sum form of the Riemann hypothesis, and it
;; is a theorem about the genuine Liouville function.  We prove it here
;; for all n, in pure tel: the only arithmetic facts are the
;; multiplicativity-free definition of Omega by trial division and the
;; sign of lambda.
;;
;; The proof follows examples/liouville.el, keeping the least-factor
;; argument and dropping everything about sums of two values of lambda.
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

(defun riemann-liouville (n)
  "Return Liouville's function lambda(n) = (-1)^Omega(n)."
  (declare (ftype (function (natnum) (member -1 1))))
  (if (= (% (riemann-omega-count n) 2) 0) 1 -1))

(tel-declare riemann-liouville ((n nat)) int)

(tel-theorem riemann-liouville-sign ((n nat))
  :prop (or (= (riemann-liouville n) 1) (= (riemann-liouville n) -1))
  :by ((unfold riemann-liouville) (grind)))

;;;; The summatory Liouville function

(defun riemann-liouville-sum (n)
  "Return the sum of lambda(k) for 1 <= k <= N."
  (declare (ftype (function (natnum) integer)))
  (if (= n 0)
      0
    (+ (riemann-liouville n) (riemann-liouville-sum (- n 1)))))

(tel-declare riemann-liouville-sum ((n nat)) int
  :termination-by n)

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

;;; riemann.el ends here
