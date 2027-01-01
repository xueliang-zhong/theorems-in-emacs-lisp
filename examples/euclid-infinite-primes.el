;;; euclid-infinite-primes.el --- Euclid's proof of infinitely many primes -*- lexical-binding: t; -*-

;; Euclid's proof (Elements, Book IX, Proposition 20): for every bound n,
;; the number n! + 1 has a prime factor p, and p > n.  Indeed, if p <= n
;; then p divides n!, so p would divide both n! and n! + 1, and hence 1.
;;
;; `euclid-prime' is an algorithm for such a prime: it returns the least
;; divisor of n! + 1 from 2 on.  The theorems below prove that it divides
;; n! + 1, that it is prime, and that it is greater than n, so no finite
;; list of primes exhausts the primes.  The concrete check computes
;; 4! + 1 = 25 and its least prime factor 5 > 4.

(require 'tel)

;;;; Factorial

(defun euclid-factorial (n)
  "Return N! for the natural number N."
  (if (= n 0)
      1
    (* n (euclid-factorial (- n 1)))))
(tel-declare euclid-factorial ((n nat)) :returns nat :termination-by n)

(tel-theorem euclid-factorial-positive ((n nat))
  :prop (> (euclid-factorial n) 0)
  :by (induction n
        (zero (simp euclid-factorial))
        ((succ n ih)
         (rw euclid-factorial)
         (grind *))))

(tel-theorem euclid-factorial-divisible ((p nat) (n nat))
  :prop (implies (<= 1 p) (<= p n) :then (divides p (euclid-factorial n)))
  :by (induction n
        (zero (intro hp hn) (omega))
        ((succ n ih)
         (intro hp hle)
         (rw euclid-factorial)
         (by-cases same (= p (+ n 1))
           (t (rw same)
              (exact (lean "Nat.dvd_mul_right (n + 1) (euclid_factorial n)")))
           (nil (have hlt (<= p n) :by (omega))
                (have hd :from (ih hp hlt))
                (grind divides *))))))

;;;; Least factor by trial division

(defun euclid-least-factor (n)
  "Return the least divisor of N from 2 on, or N if there is none."
  (named-let next ((d 2))
    (cond ((>= d n) n)
          ((> (* d d) n) n)
          ((= (% n d) 0) d)
          (t (next (+ d 1))))))
(tel-declare euclid-least-factor ((n nat)) :returns nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))

(tel-theorem euclid-no-factor-past-root ((d nat) (n nat) (e nat))
  :prop (implies (∀ ((x nat)) (implies (<= 2 x) (< x d) :then (not (divides x n))))
                 (< n (* d d)) (<= 2 e) (< e n)
                 :then (not (divides e n)))
  :by ((intro small root two below de)
       (have keep :from de)
       (obtain ((c nat) nc) :from de)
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

(tel-theorem euclid-least-factor-next-spec ((d nat) (n nat))
  :prop (implies (<= 2 d) (<= d n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e d) :then (not (divides e n))))
                 :then (and (<= 2 (euclid-least-factor/next n d))
                            (divides (euclid-least-factor/next n d) n)
                            (∀ ((e nat)) (implies (<= 2 e) (< e (euclid-least-factor/next n d))
                                                  :then (not (divides e n))))))
  :by (fun-induction (euclid-least-factor/next n d)
        ((d at-end) (grind divides %))
        ((d before root)
         (intro two dn small)
         (have past :from (euclid-no-factor-past-root d n))
         (grind divides))
        ((d before below divisor) (grind %))
        ((d before below other ih) (grind %))))

(tel-theorem euclid-least-factor-spec ((n nat))
  :prop (implies (<= 2 n)
                 :then (and (<= 2 (euclid-least-factor n))
                            (divides (euclid-least-factor n) n)
                            (∀ ((e nat)) (implies (<= 2 e) (< e (euclid-least-factor n))
                                                  :then (not (divides e n))))))
  :by ((intro h) (unfold euclid-least-factor)
       (apply (euclid-least-factor-next-spec 2 n)) (all-goals (omega))))

(tel-theorem euclid-least-factor-at-least-two ((n nat))
  :prop (implies (<= 2 n) :then (<= 2 (euclid-least-factor n)))
  :by ((intro h) (obtain (two rest) :from (euclid-least-factor-spec n h)) (exact two)))

(tel-theorem euclid-least-factor-divides ((n nat))
  :prop (implies (<= 2 n) :then (divides (euclid-least-factor n) n))
  :by ((intro h) (obtain (two (div rest)) :from (euclid-least-factor-spec n h))
       (exact div)))

(tel-theorem euclid-least-factor-unique ((n nat) (q nat))
  :prop (implies (<= 2 n) (<= 2 q) (divides q n)
                 (∀ ((e nat)) (implies (<= 2 e) (< e q) :then (not (divides e n))))
                 :then (= (euclid-least-factor n) q))
  :by ((intro h a b c) (have s :from (euclid-least-factor-spec n h)) (grind)))

(defun euclid-prime-p (p)
  "Return t if P is a natural prime: at least 2 with no smaller factor."
  (and (<= 2 p) (= (euclid-least-factor p) p)))
(tel-declare euclid-prime-p ((p nat)) :returns bool)

(tel-theorem euclid-dvd-succ-cancel ((p nat) (a nat))
  :prop (implies (divides p (+ a 1)) (divides p a) :then (divides p 1))
  :by ((intro h1 ha)
       (lean "exact (by have h := Nat.dvd_sub h1 ha; simpa using h)")))

(tel-theorem euclid-least-factor-is-prime ((n nat))
  :prop (implies (<= 2 n) :then (euclid-prime-p (euclid-least-factor n)))
  :by ((intro h)
       (have s :from (euclid-least-factor-spec n h))
       (simp euclid-prime-p)
       (have two :from (euclid-least-factor-at-least-two n h))
       (constructor)
       (exact two)
       (apply (euclid-least-factor-unique (euclid-least-factor n)
                                          (euclid-least-factor n)))
       (all-goals (grind divides))))

;;;; Euclid's number and its prime factor

(defun euclid-number (n)
  "Return N! + 1."
  (+ (euclid-factorial n) 1))
(tel-declare euclid-number ((n nat)) :returns nat)

(defun euclid-prime (n)
  "Return the least prime factor of N! + 1."
  (euclid-least-factor (euclid-number n)))
(tel-declare euclid-prime ((n nat)) :returns nat)

(tel-theorem euclid-number-at-least-two ((n nat))
  :prop (<= 2 (euclid-number n))
  :by ((unfold euclid-number)
       (have pos :from (euclid-factorial-positive n))
       (omega)))

(tel-theorem euclid-prime-divides ((n nat))
  :prop (divides (euclid-prime n) (euclid-number n))
  :by ((unfold euclid-prime)
       (apply (euclid-least-factor-divides (euclid-number n)))
       (have h :from (euclid-number-at-least-two n))
       (exact h)))

(tel-theorem euclid-prime-is-prime ((n nat))
  :prop (euclid-prime-p (euclid-prime n))
  :by ((unfold euclid-prime)
       (apply (euclid-least-factor-is-prime (euclid-number n)))
       (exact (euclid-number-at-least-two n))))

(tel-theorem euclid-prime-greater ((n nat))
  :prop (> (euclid-prime n) n)
  :by ((unfold euclid-prime)
       (have m2 :from (euclid-number-at-least-two n))
       (have spec :from (euclid-least-factor-spec (euclid-number n) m2))
       (obtain (p2 (pd least)) :from spec)
       (have two (<= 2 (euclid-least-factor (euclid-number n))) :by (exact p2))
       (by-cases le (<= (euclid-least-factor (euclid-number n)) n)
         (t (exfalso)
            (have divm :from pd)
            (unfold euclid-number :at divm)
            (have p1 (<= 1 (euclid-least-factor (euclid-number n))) :by (omega))
            (have divfac :from (euclid-factorial-divisible
                                (euclid-least-factor (euclid-number n)) n p1 le))
            (have one :from (euclid-dvd-succ-cancel
                             (euclid-least-factor (euclid-number n))
                             (euclid-factorial n) divm divfac))
            (have ple (<= (euclid-least-factor (euclid-number n)) 1)
                  :by (grind divides))
            (omega))
         (nil (omega)))))

(tel-theorem euclid-infinitely-many-primes ((bound nat))
  :prop (∃ ((p nat)) (and (> p bound) (euclid-prime-p p) (divides p (euclid-number bound))))
  :by ((exists (euclid-prime bound))
       (have gt :from (euclid-prime-greater bound))
       (have pr :from (euclid-prime-is-prime bound))
       (have dv :from (euclid-prime-divides bound))
       (grind)))

(tel-theorem euclid-example ()
  :prop (and (= (euclid-number 4) 25)
             (= (euclid-prime 4) 5)
             (> (euclid-prime 4) 4)
             (euclid-prime-p 5)
             (not (euclid-prime-p 6)))
  :by (decide))

;;; euclid-infinite-primes.el ends here
