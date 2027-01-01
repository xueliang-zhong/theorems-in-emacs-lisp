;;; fermat-infinite-descent-sqrt2.el --- Fermat's infinite descent for sqrt 2 -*- lexical-binding: t; -*-

;; Fermat's method of infinite descent proves that sqrt(2) is
;; irrational.  Suppose p and q are positive integers with
;;
;;     p^2 = 2 q^2.
;;
;; Then p is even: if p were odd, p^2 would be odd.  Write p = 2r.
;; Dividing the equation by 2 gives
;;
;;     q^2 = 2 r^2,
;;
;; a new positive solution (q, r) with q < p.  Repeating this descent
;; would produce an infinite strictly decreasing sequence of positive
;; integers, which is impossible.
;;
;; `fermat-descent' is the descent step, made total by stopping when
;; the equation fails.  `fermat-descent-terminal' proves that it stops
;; only at a pair that is not a positive solution, and
;; `fermat-descent-invariant' proves that it preserves positive
;; solutions.  Together they show that no positive solution exists.

(require 'tel)

(tel-theorem odd-square-mod2 ((p nat))
  :prop (implies (= (% p 2) 1) :then (= (% (* p p) 2) 1))
  :by ((intro h) (lean "rw [Nat.mul_mod, h]")))

(tel-theorem two-dvd-square ((p nat))
  :prop (implies (divides 2 (* p p)) :then (divides 2 p))
  :by ((intro h)
       (by-cases ev (= (% p 2) 0)
         (t (grind divides %))
         (nil (have od (= (% p 2) 1) :by (omega))
              (have odd :from (odd-square-mod2 p od))
              (have hz (= (% (* p p) 2) 0) :by (grind divides %))
              (omega)))))

(tel-theorem even-div ((p nat))
  :prop (implies (= (% p 2) 0) :then (= p (* 2 (/ p 2))))
  :by ((intro h) (lean "have hdm := Nat.div_add_mod p 2\nomega")))

(tel-theorem cancel-two ((r nat) (q nat))
  :prop (implies (= (* (* 2 r) (* 2 r)) (* 2 (* q q)))
                 :then (= (* q q) (* 2 (* r r))))
  :by ((intro h) (grind *)))

(tel-theorem lt-of-square-lt ((a nat) (b nat))
  :prop (implies (< (* a a) (* b b)) :then (< a b))
  :by ((intro h) (grind *)))

(tel-theorem sqrt2-step-smaller ((p nat) (q nat))
  :prop (implies (> p 0) (= (* p p) (* 2 (* q q))) :then (< q p))
  :by ((intro hp heq)
       (have hd (divides 2 (* p p)) :by (grind divides *))
       (have dp :from (two-dvd-square p hd))
       (have pe (= (% p 2) 0) :by (grind divides %))
       (have p2 :from (even-div p pe))
       (have ltsq (< (* q q) (* p p)) :by (grind *))
       (exact (lt-of-square-lt q p ltsq))))

(tel-theorem sqrt2-step-preserves ((p nat) (q nat))
  :prop (implies (> p 0) (= (* p p) (* 2 (* q q)))
                 :then (and (> q 0) (> (/ p 2) 0)
                            (= (* q q) (* 2 (* (/ p 2) (/ p 2))))))
  :by ((intro hp heq)
       (have hd (divides 2 (* p p)) :by (grind divides *))
       (have dp :from (two-dvd-square p hd))
       (have pe (= (% p 2) 0) :by (grind divides %))
       (have p2 :from (even-div p pe))
       (have qpos (> q 0) :by (grind *))
       (have rpos (> (/ p 2) 0) :by (omega))
       (have qeq (= (* q q) (* 2 (* (/ p 2) (/ p 2)))) :by (grind *))
       (constructor)
       (exact qpos)
       (constructor)
       (exact rpos)
       (exact qeq)))

(defun fermat-descent (p q)
  "Perform one step of Fermat's infinite descent for p^2 = 2 q^2."
  (if (and (> p 0) (= (* p p) (* 2 (* q q))))
      (fermat-descent q (/ p 2))
    (cons p q)))
(tel-declare fermat-descent ((p nat) (q nat)) :returns (cons nat nat)
  :termination-by p :using ((sqrt2-step-smaller p q)))

(tel-theorem fermat-descent-terminal ((p nat) (q nat))
  :prop (not (and (> (car (fermat-descent p q)) 0)
                  (= (* (car (fermat-descent p q)) (car (fermat-descent p q)))
                     (* 2 (* (cdr (fermat-descent p q)) (cdr (fermat-descent p q)))))))
  :by (fun-induction (fermat-descent p q)
        (((pp nat) (qq nat) h ih) (exact ih))
        (((pp nat) (qq nat) h)
         (simp)
         (grind))))

(tel-theorem fermat-descent-invariant ((p nat) (q nat))
  :prop (implies (> p 0) (> q 0) (= (* p p) (* 2 (* q q)))
                 :then (and (> (car (fermat-descent p q)) 0)
                            (> (cdr (fermat-descent p q)) 0)
                            (= (* (car (fermat-descent p q)) (car (fermat-descent p q)))
                               (* 2 (* (cdr (fermat-descent p q)) (cdr (fermat-descent p q)))))))
  :by (fun-induction (fermat-descent p q)
        (((pp nat) (qq nat) h ih)
         (intro hp hq heq)
         (have next :from (sqrt2-step-preserves pp qq hp heq))
         (have nq (> qq 0) :by (grind))
         (have nr (> (/ pp 2) 0) :by (grind))
         (have neq (= (* qq qq) (* 2 (* (/ pp 2) (/ pp 2)))) :by (grind))
         (exact (ih nq nr neq)))
        (((pp nat) (qq nat) h)
         (intro hp hq heq)
         (exfalso)
         (have truecond (and (> pp 0) (= (* pp pp) (* 2 (* qq qq)))) :by (grind))
         (exact (h truecond)))))

(tel-theorem fermat-no-sqrt2 ((p nat) (q nat))
  :prop (implies (> p 0) (> q 0) (= (* p p) (* 2 (* q q))) :then (= 0 1))
  :by ((intro hp hq heq)
       (have inv :from (fermat-descent-invariant p q hp hq heq))
       (have term :from (fermat-descent-terminal p q))
       (grind)))

;;; fermat-infinite-descent-sqrt2.el ends here
