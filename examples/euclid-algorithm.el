;;; euclid-algorithm.el --- TAOCP Algorithm 1.1E: Euclid's algorithm -*- lexical-binding: t; -*-

;; D. E. Knuth, The Art of Computer Programming, Vol. 1, Section 1.1,
;; Algorithm E (Euclid's algorithm):
;;
;;   E1. r <- m mod n
;;   E2. if r = 0, terminate with answer n
;;   E3. m <- n, n <- r, go to E1
;;
;; `euclid' is that algorithm, and `euclid-gcd' proves it computes
;; Lean's `Nat.gcd` (TEL's `cl-gcd') for all natural numbers.  The short
;; step lemma uses Lean core's `Nat.gcd_comm` and `Nat.gcd_rec`.

(require 'tel)


(defun euclid (a b)
  (if (= b 0) a (euclid b (% a b))))
(tel-declare euclid ((a nat) (b nat)) :returns nat :termination-by b)

(tel-theorem gcd-step ((a nat) (b nat))
  :prop (implies (not (= b 0)) :then (= (cl-gcd a b) (cl-gcd b (% a b))))
  :by ((intro h)
       (have h1 (= (cl-gcd a b) (cl-gcd b a)) :by (rw (lean "Nat.gcd_comm")))
       (rw h1)
       (have h2 (= (cl-gcd b a) (cl-gcd (% a b) b)) :by (rw (lean "Nat.gcd_rec")))
       (rw h2)
       (have h3 (= (cl-gcd (% a b) b) (cl-gcd b (% a b))) :by (rw (lean "Nat.gcd_comm")))
       (rw h3)))

(tel-theorem euclid-gcd ((a nat) (b nat))
  :prop (= (euclid a b) (cl-gcd a b))
  :by ((fun-induction (euclid a b))
       (all-goals (grind gcd-step cl-gcd))))

;;; euclid-algorithm.el ends here
