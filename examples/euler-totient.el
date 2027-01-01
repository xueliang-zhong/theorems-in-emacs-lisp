;;; euler-totient.el --- Euler's totient function and phi(p) = p - 1 -*- lexical-binding: t; -*-

;; Euler's totient phi(n) counts the integers k from 1 to n with
;; gcd(k, n) = 1.  `euler-totient' computes it by a loop, while
;; `euler-coprime-count' is the recursive specification of the same
;; count used in the proof.
;;
;; The theorems prove the loop computes the count, and that for a prime
;; p (at least 2 and with no divisor from 2 to p - 1),
;;
;;     phi(p) = p - 1.
;;
;; The proof uses Euclid's lemma through the gcd facts: if 1 <= k < p
;; then gcd(k, p) divides p and is at most k < p, so it cannot be a
;; proper divisor and must be 1.  The concrete checks include
;; phi(10) = 4 and phi(12) = 4.

(require 'tel)

(defun euler-coprime-count (n k)
  "Count the integers j from K to N with gcd(j, N) = 1."
  (if (> k n)
      0
    (if (= (cl-gcd k n) 1)
        (+ 1 (euler-coprime-count n (+ k 1)))
      (euler-coprime-count n (+ k 1)))))
(tel-declare euler-coprime-count ((n nat) (k nat)) :returns nat
  :termination-by (max 0 (- (+ n 1) k)))

(defun euler-totient (n)
  "Return Euler's totient phi(N): count k from 1 to N coprime to N."
  (named-let next ((k 1) (count 0))
    (cond ((> k n) count)
          ((= (cl-gcd k n) 1) (next (+ k 1) (+ count 1)))
          (t (next (+ k 1) count)))))
(tel-declare euler-totient ((n nat)) :returns nat
  :loops ((next ((k nat) (count nat)) nat
            :termination-by (max 0 (- (+ n 1) k)))))

(tel-theorem coprime-count-beyond ((n nat) (k nat))
  :prop (implies (> k n) :then (= (euler-coprime-count n k) 0))
  :by ((intro h)
       (rw (euler-coprime-count n k))
       (simp h)))

(tel-theorem totient-loop-correct ((n nat) (k nat) (acc nat))
  :prop (implies (<= 1 k)
                 :then (= (euler-totient/next n k acc)
                          (+ acc (euler-coprime-count n k))))
  :by (fun-induction (euler-totient/next n k acc)
        (((kk nat) (aa nat) h)
         (intro hk)
         (have z :from (coprime-count-beyond n kk h))
         (rw z)
         (grind))
        (((kk nat) (aa nat) hnot hgcd ih)
         (intro hk)
         (have eqc (= (euler-coprime-count n kk)
                      (+ 1 (euler-coprime-count n (+ kk 1))))
               :by ((rw (euler-coprime-count n kk)) (simp hnot hgcd)))
         (have hk1 (<= 1 (+ kk 1)) :by (omega))
         (have i :from (ih hk1))
         (rw eqc)
         (rw i)
         (grind))
        (((kk nat) (aa nat) hnot hngcd ih)
         (intro hk)
         (have eqc (= (euler-coprime-count n kk)
                      (euler-coprime-count n (+ kk 1)))
               :by ((rw (euler-coprime-count n kk)) (simp hnot hngcd)))
         (have hk1 (<= 1 (+ kk 1)) :by (omega))
         (have i :from (ih hk1))
         (rw eqc)
         (rw i))))

(tel-theorem prime-gcd-below ((p nat) (k nat))
  :prop (implies (<= 2 p)
                 (forall ((d nat)) (implies (<= 2 d) (< d p) :then (not (divides d p))))
                 (<= 1 k) (< k p)
                 :then (= (cl-gcd k p) 1))
  :by ((intro hp2 hprime hk hlt)
       (by-cases one (= (cl-gcd k p) 1)
         (t (exact one))
         (nil (exfalso)
              (have d2 (<= 2 (cl-gcd k p)) :by (grind cl-gcd))
              (have dlt (< (cl-gcd k p) p) :by (grind cl-gcd))
              (have dd (divides (cl-gcd k p) p) :by (grind cl-gcd))
              (exact (hprime (cl-gcd k p) d2 dlt dd))))))

(tel-theorem coprime-count-prime ((p nat) (k nat))
  :prop (implies (<= 2 p)
                 (forall ((d nat)) (implies (<= 2 d) (< d p) :then (not (divides d p))))
                 (<= 1 k) (<= k p)
                 :then (= (euler-coprime-count p k) (- p k)))
  :by (fun-induction (euler-coprime-count p k)
        (((x nat) h)
         (intro hp2 hprime hk hle)
         (omega))
        (((x nat) hnot hgcd ih)
         (intro hp2 hprime hk hle)
         (have eqc (= (euler-coprime-count p x)
                      (+ 1 (euler-coprime-count p (+ x 1))))
               :by ((rw (euler-coprime-count p x)) (simp hnot hgcd)))
         (have xp (not (= x p))
               :by ((intro same)
                    (subst same)
                    (have pp (= (cl-gcd x x) x) :by (grind cl-gcd))
                    (grind)))
         (have xlt (< x p) :by (omega))
         (have hle1 (<= (+ x 1) p) :by (omega))
         (have hk1 (<= 1 (+ x 1)) :by (omega))
         (have i :from (ih hp2 hprime hk1 hle1))
         (rw i)
         (omega))
        (((x nat) hnot hngcd ih)
         (intro hp2 hprime hk hle)
         (have xeq (= x p)
               :by ((by-cases lt (< x p)
                      (t (have g1 :from (prime-gcd-below p x hp2 hprime hk lt))
                         (grind))
                      (nil (omega)))))
         (have gt (> (+ x 1) p) :by (omega))
         (have z :from (coprime-count-beyond p (+ x 1) gt))
         (rw z)
         (omega))))

(tel-theorem euler-totient-prime ((p nat))
  :prop (implies (<= 2 p)
                 (forall ((d nat)) (implies (<= 2 d) (< d p) :then (not (divides d p))))
                 :then (= (euler-totient p) (- p 1)))
  :by ((intro hp2 hprime)
       (unfold euler-totient)
       (have one (<= 1 1) :by (omega))
       (have zp (<= 1 p) :by (omega))
       (have lc :from (totient-loop-correct p 1 0 one))
       (have cc :from (coprime-count-prime p 1 hp2 hprime one zp))
       (rw lc)
       (grind)))

(tel-theorem euler-totient-examples ()
  :prop (and (= (euler-totient 1) 1)
             (= (euler-totient 2) 1)
             (= (euler-totient 7) 6)
             (= (euler-totient 10) 4)
             (= (euler-totient 12) 4))
  :by (decide))

;;; euler-totient.el ends here
