;;; chen-jingrun-1-2.el --- Chen's 1+2 Goldbach problem -*- lexical-binding: t; -*-

;; Chen Jingrun (1966) proved the 1+2 theorem: every sufficiently large
;; even integer is the sum of a prime and a product of at most two primes.
;; That is a deep theorem of analytic number theory, far beyond what this
;; example proves.
;;
;; This file does three things in pure tel:
;;
;; - defines primes and numbers with at most two prime factors by trial
;;   division, and proves that every Goldbach split (prime + prime) is a
;;   1+2 split;
;; - checks by computation that every even N from 4 to 200 has a 1+2
;;   split, with a soundness proof for the searching loops;
;; - states Chen's 1+2 theorem itself without a proof, so `tel check'
;;   reports that last theorem as incomplete and exits with 1.
;;
;; There is no Lean text in the statements or the proofs.

(require 'tel)

;;;; The least factor of a number

(defun chen-least-factor (n)
  "Return the least divisor of N from 2 on, or N if there is none.
Trial division stops at the square root."
  (declare (ftype (function (natnum) natnum)))
  (named-let next ((d 2))
    (cond ((>= d n) n)
          ((> (* d d) n) n)
          ((= (% n d) 0) d)
          (t (next (+ d 1))))))

(tel-declare chen-least-factor ((n nat)) nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))

(tel-theorem chen-no-factor-past-the-root ((d nat) (n nat) (e nat))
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

(tel-theorem chen-least-factor-next-spec ((d nat) (n nat))
  :prop (implies (<= 2 d) (<= d n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e d) :then (not (divides e n))))
                 :then (and (<= 2 (chen-least-factor/next n d))
                            (divides (chen-least-factor/next n d) n)
                            (∀ ((e nat))
                              (implies (<= 2 e) (< e (chen-least-factor/next n d))
                                       :then (not (divides e n))))))
  :by (fun-induction (chen-least-factor/next n d)
        ((d at-end) (grind divides %))
        ((d before root)
         (intro two dn small)
         (have past :from (chen-no-factor-past-the-root d n))
         (grind divides))
        ((d before below divisor) (grind %))
        ((d before below other ih) (grind %))))

(tel-theorem chen-least-factor-spec ((n nat))
  :prop (implies (<= 2 n)
                 :then (and (<= 2 (chen-least-factor n))
                      (divides (chen-least-factor n) n)
                      (∀ ((e nat))
                        (implies (<= 2 e) (< e (chen-least-factor n))
                                 :then (not (divides e n))))))
  :by ((intro h)
       (unfold chen-least-factor)
       (apply (chen-least-factor-next-spec 2 n))
       (all-goals (omega))))

(tel-theorem chen-least-factor-at-least-two ((n nat))
  :prop (implies (<= 2 n) :then (<= 2 (chen-least-factor n)))
  :by ((intro h) (obtain (two rest) (chen-least-factor-spec n h)) (exact two)))

(tel-theorem chen-least-factor-unique ((n nat) (q nat))
  :prop (implies (<= 2 n) (<= 2 q) (divides q n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e q) :then (not (divides e n))))
                 :then (= (chen-least-factor n) q))
  :by ((intro h a b c) (have s :from (chen-least-factor-spec n h)) (grind)))

(defun chen-prime-p (p)
  (declare (ftype (function (natnum) boolean)))
  (and (<= 2 p) (= (chen-least-factor p) p)))
(tel-declare chen-prime-p ((p nat)) bool)

;;;; Omega and lambda

(defun chen-omega-count (n)
  "Return the number of prime factors of N, counted with multiplicity."
  (declare (ftype (function (natnum) natnum)))
  (if (<= n 1)
      0
    (+ 1 (chen-omega-count (/ n (chen-least-factor n))))))

(tel-declare chen-omega-count ((n nat)) nat
  :termination-by n
  :using ((chen-least-factor-at-least-two n)))

(tel-theorem chen-prime-omega-one ((p nat))
  :prop (implies (chen-prime-p p) :then (= (chen-omega-count p) 1))
  :by ((intro h)
       (have hp :from h)
       (simp chen-prime-p :at hp)
       (obtain (two eq) hp)
       (rw (chen-omega-count p))
       (have big (not (<= p 1)) :by (omega))
       (simp big eq)
       (have div (= (/ p p) 1) :by (grind /))
       (rw div)
       (simp chen-omega-count)))

;;;; Chen splits: a prime plus a product of at most two primes

(defun chen-almost-prime-p (m)
  "Return t if M is a product of one or two primes."
  (declare (ftype (function (natnum) boolean)))
  (and (<= 2 m) (<= (chen-omega-count m) 2)))
(tel-declare chen-almost-prime-p ((m nat)) bool)

(defun chen-split-p (n p m)
  "Return t if N = P + M, P is prime and M has at most two prime factors."
  (declare (ftype (function (natnum natnum natnum) boolean)))
  (and (= (+ p m) n) (chen-prime-p p) (chen-almost-prime-p m)))
(tel-declare chen-split-p ((n nat) (p nat) (m nat)) bool)

(defun chen-goldbach-p (n p q)
  "Return t if N = P + Q with P and Q both prime."
  (declare (ftype (function (natnum natnum natnum) boolean)))
  (and (= (+ p q) n) (chen-prime-p p) (chen-prime-p q)))
(tel-declare chen-goldbach-p ((n nat) (p nat) (q nat)) bool)

(tel-theorem chen-from-goldbach ((n nat) (p nat) (q nat))
  :prop (implies (chen-goldbach-p n p q)
                 :then (∃ ((a nat) (b nat)) (chen-split-p n a b)))
  :by ((intro h)
       (simp chen-goldbach-p :at h)
       (obtain (sum pp qq) h)
       (have qo :from (chen-prime-omega-one q qq))
       (simp chen-prime-p :at (pp qq))
       (exists p) (exists q)
       (simp chen-split-p chen-almost-prime-p chen-prime-p)
       (grind)))

;;;; Every even N up to a bound, by computation

(defun chen-has-split (n)
  "Return t if N is a 1+2 split."
  (declare (ftype (function (natnum) boolean)))
  (named-let next ((p 2))
    (cond ((>= p n) nil)
          ((and (chen-prime-p p) (chen-almost-prime-p (- n p))) t)
          (t (next (+ p 1))))))
(tel-declare chen-has-split ((n nat)) bool
  :loops ((next ((p nat)) bool :termination-by (max 0 (- n p)))))

(defun chen-all-split (n)
  "Return t if every even number from 4 to N has a 1+2 split."
  (declare (ftype (function (natnum) boolean)))
  (named-let next ((m 4))
    (cond ((> m n) t)
          ((and (= (% m 2) 0) (not (chen-has-split m))) nil)
          (t (next (+ m 1))))))
(tel-declare chen-all-split ((n nat)) bool
  :loops ((next ((m nat)) bool :termination-by (max 0 (- (+ n 1) m)))))

(tel-theorem chen-has-split-sound ((n nat) (p nat))
  :prop (implies (chen-has-split/next n p)
                 :then (∃ ((a nat) (b nat)) (chen-split-p n a b)))
  :by (fun-induction (chen-has-split/next n p)
        (((x nat) at-end) (intro h) (grind))
        (((x nat) not-end hit)
         (intro h)
         (simp chen-prime-p chen-almost-prime-p :at hit)
         (exists x) (exists (- n x))
         (simp chen-split-p chen-prime-p chen-almost-prime-p)
         (grind))
        (((x nat) not-end miss ih)
         (intro h)
         (exact (ih h)))))

(tel-theorem chen-all-split-sound ((n nat) (start nat) (m nat))
  :prop (implies (chen-all-split/next n start) (<= start m) (<= m n) (= (% m 2) 0)
                 :then (chen-has-split m))
  :by ((fun-induction (chen-all-split/next n start))
       (all-goals (grind))))

(tel-theorem chen-up-to-two-hundred ()
  :prop (chen-all-split 200)
  :by (decide))

(tel-theorem chen-small ((n nat))
  :prop (implies (<= 4 n) (<= n 200) (= (% n 2) 0)
                 :then (∃ ((p nat) (m nat)) (chen-split-p n p m)))
  :by ((intro a b c)
       (have all :from chen-up-to-two-hundred)
       (unfold chen-all-split :at all)
       (have h :from (chen-all-split-sound 200 4 n all a b c))
       (unfold chen-has-split :at h)
       (have e :from (chen-has-split-sound n 2 h))
       (exact e)))

;;;; Chen's 1+2 theorem

;; Chen proved this for all sufficiently large even N.  The finite range
;; above is only 4..200; the full theorem is left as a statement here.
(tel-theorem chen-one-plus-two ()
  :prop (∀ ((n nat))
          (implies (= (% n 2) 0) (<= 4 n)
                   :then (∃ ((p nat) (m nat)) (chen-split-p n p m)))))

;;; chen-jingrun-1-2.el ends here
