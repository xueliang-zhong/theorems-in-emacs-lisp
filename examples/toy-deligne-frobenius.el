;;; toy-deligne-frobenius.el --- Toy integer models of isolated steps in Deligne's bound -*- lexical-binding: t; -*-

;; TOY MODELS, NOT A FORMALIZATION OF THE PAPER.
;;
;; The paper is "A short proof of Deligne's bound for Frobenius
;; eigenvalues, after Alpöge", hexagon:2611.00789v1 (2026).  Its Theorem 1
;; is a statement about constructible Q_l-sheaves on separated schemes of
;; finite type over finite fields, proved using the formalism of étale
;; cohomology (trace formula, Künneth, Poincaré duality, Artin vanishing,
;; weak Lefschetz for generic hyperplane sections, and Lemma 8).
;;
;; None of that geometry is formalized here, and this file does not prove
;; Theorem 1 or any of the paper's main results.
;;
;; Instead, the file collects three small, checked integer-arithmetic
;; toy models of isolated local steps.  They are weaker in kind, not
;; just in generality, and should not be cited as formalizations of the
;; named results.
;;
;; 1. A toy model of Lemma 3 (the path character sum), only for the
;;    field E = F_2 and dimension d = 1, with integer weights bounded by T.
;;    The recursion uses the single 2x2 Hadamard matrix [[1,1],[1,-1]]
;;    and proves the squared estimate
;;
;;        S^2 <= T^(2k) 2^(k+1).
;;
;;    This captures the Fourier-matrix/interleaved-weight structure in
;;    the special real integer case.  It does NOT treat a general finite
;;    field F_Q, complex additive characters, general bilinear forms, or
;;    the hyperplane-detection step that separates the h = 0 term M^k
;;    from the remainder R.  See `toy-path-character-sum-bound'.
;;
;; 2. A toy model of Lemma 2 (power sums of an actual module), only
;;    for integer eigenvalues and even powers.  In this model, positivity
;;    of multiplicities and the choice of even exponents make every term
;;    nonnegative, so the complex-phase cancellation that motivates the
;;    paper's generating-function/pole argument disappears.  The fixed
;;    constants B and C and the single even-power argument also omit the
;;    paper's varying auxiliary spaces K_k, constants C_k, exponents c_k,
;;    and the k -> infinity passage with c_k/k -> 0.  The method here is
;;    therefore NOT a faithful version of Lemma 2; see
;;    `toy-power-sum-bound'.
;;
;; 3. A toy model of Proposition 4's sign cancellation: only the final
;;    scalar alternating-sum identity for finite lists of integers.  It
;;    verifies that paired signs cancel and leave K plus the lowest term;
;;    it contains no sheaves, cohomology, Tate twists, Gysin maps, or
;;    Künneth identification.  See `toy-gysin-alternating-sum'.
;;
;; In particular, Lemma 8 (weak Lefschetz with a fixed bilinear part),
;; the reduction to smooth affine varieties, and Poincaré duality/purity
;; are entirely outside this file.  Everything below is still checked by
;; Lean's kernel from the displayed integer definitions, but it is only
;; a set of elementary toy models inspired by the paper.

(require 'tel)

;;;; Toy analogue 1 (not Lemma 3): F_2, d = 1 path character sum

(tel-type weights (or (weights int int)))
(tel-type vec2 (or (vec2 int int)))

(defun vec2-first (v) (pcase v (`(vec2 ,x ,_) x)))
(tel-declare vec2-first ((v vec2)) :returns int)
(defun vec2-second (v) (pcase v (`(vec2 ,_ ,y) y)))
(tel-declare vec2-second ((v vec2)) :returns int)

(defun path-tail (ws)
  (if (null ws)
      (list 'vec2 1 1)
    (pcase (car ws)
      (`(weights ,a ,b)
       (pcase (path-tail (cdr ws))
         (`(vec2 ,x ,y)
          (list 'vec2 (+ (* a x) (* b y))
                (- (* a x) (* b y)))))))))
(tel-declare path-tail ((ws (list weights))) :returns vec2
  :termination-by (length ws))

(defun path-character-sum (ws prev started)
  (if (null ws)
      1
    (pcase (car ws)
      (`(weights ,a ,b)
       (+ (* a (path-character-sum (cdr ws) 0 t))
          (* b (if (and started (= prev 1)) -1 1)
             (path-character-sum (cdr ws) 1 t)))))))
(tel-declare path-character-sum ((ws (list weights)) (prev nat) (started bool)) :returns int
  :termination-by (length ws))

(tel-theorem path-tail-cons ((a int) (b int) (rest (list weights)))
  :prop (and (= (vec2-first (path-tail (cons (list 'weights a b) rest)))
                (+ (* a (vec2-first (path-tail rest)))
                   (* b (vec2-second (path-tail rest)))))
             (= (vec2-second (path-tail (cons (list 'weights a b) rest)))
                (- (* a (vec2-first (path-tail rest)))
                   (* b (vec2-second (path-tail rest))))))
  :by ((cases (path-tail rest) :as hpt ((vec2 x y)
        (simp (path-tail (cons (list 'weights a b) rest)))
        (rw hpt)
        (simp vec2-first vec2-second)))))

(tel-theorem character-cons-zero ((a int) (b int) (rest (list weights)))
  :prop (= (path-character-sum (cons (list 'weights a b) rest) 0 t)
           (+ (* a (path-character-sum rest 0 t))
              (* b (path-character-sum rest 1 t))))
  :by ((rw (path-character-sum (cons (list 'weights a b) rest) 0 t))
       (simp)))

(tel-theorem character-cons-one ((a int) (b int) (rest (list weights)))
  :prop (= (path-character-sum (cons (list 'weights a b) rest) 1 t)
           (- (* a (path-character-sum rest 0 t))
              (* b (path-character-sum rest 1 t))))
  :by ((rw (path-character-sum (cons (list 'weights a b) rest) 1 t))
       (simp)
       (grind)))

(tel-theorem character-cons-fresh ((a int) (b int) (rest (list weights)) (prev nat))
  :prop (= (path-character-sum (cons (list 'weights a b) rest) prev nil)
           (+ (* a (path-character-sum rest 0 t))
              (* b (path-character-sum rest 1 t))))
  :by ((rw (path-character-sum (cons (list 'weights a b) rest) prev nil))
       (simp)))

(tel-theorem path-tail-started ((ws (list weights)))
  :prop (and (= (path-character-sum ws 0 t) (vec2-first (path-tail ws)))
             (= (path-character-sum ws 1 t) (vec2-second (path-tail ws))))
  :by (induction ws
        (nil (simp path-character-sum path-tail vec2-first vec2-second))
        ((cons w rest ih)
         (cases w ((weights a b)
          (obtain (h0 h1) ih)
          (have c0 :from (character-cons-zero a b rest))
          (have c1 :from (character-cons-one a b rest))
          (have tc :from (path-tail-cons a b rest))
          (obtain (t0 t1) tc)
          (rw c0) (rw c1) (rw t0) (rw t1) (grind))))))

(tel-theorem path-character-equals-first ((ws (list weights)))
  :prop (= (path-character-sum ws 0 nil) (vec2-first (path-tail ws)))
  :by ((cases ws
         (nil (simp path-character-sum path-tail vec2-first))
         ((cons w rest)
          (cases w ((weights a b)
           (have c :from (character-cons-fresh a b rest 0))
           (have h :from (path-tail-started rest))
           (obtain (h0 h1) h)
           (have tc :from (path-tail-cons a b rest))
           (obtain (t0 t1) tc)
           (rw c)
           (rw h0)
           (rw h1)
           (rw t0)
           ))))))

(tel-theorem int-square-nonnegative ((x int))
  :prop (<= 0 (* x x))
  :by (grind *))


(tel-theorem int-mul-le-mul-of-nonneg-left ((m int) (x int) (y int))
  :prop (implies (<= 0 m) (<= x y) :then (<= (* m x) (* m y)))
  :by ((intro hm hxy) (grind *)))

(tel-theorem int-mul-le-mul-of-nonneg-right ((a int) (b int) (x int))
  :prop (implies (<= a b) (<= 0 x) :then (<= (* a x) (* b x)))
  :by ((intro hab hx) (grind *)))

(tel-theorem int-two-tt-nonneg ((T int))
  :prop (implies (<= 0 T) :then (<= 0 (* 2 (* T T))))
  :by ((intro h) (grind *)))

(tel-theorem int-le-nat-mul ((m nat) (x int))
  :prop (implies (<= 1 m) (<= 0 x) :then (<= x (* m x)))
  :by ((intro hm hx)
       (have hmi (<= (the int 1) m) :by (omega))
       (have h (<= (* (the int 1) x) (* m x))
             :by (exact (int-mul-le-mul-of-nonneg-right (the int 1) m x hmi hx)))
       (have h1 (= (* (the int 1) x) x) :by (omega))
       (rw h1 :at h)
       (exact h)))

(tel-theorem int-sq-le-sq ((a int) (T int))
  :prop (implies (<= 0 T) (<= (- T) a) (<= a T) :then (<= (* a a) (* T T)))
  :by ((intro ht h1 h2)
       (have p1 (<= 0 (- T a)) :by (omega))
       (have p2 (<= 0 (+ T a)) :by (omega))
       (have prod (<= 0 (* (- T a) (+ T a))) :by (grind *))
       (have eq (= (- (* T T) (* a a)) (* (- T a) (+ T a))) :by (grind))
       (omega)))

(tel-theorem step-norm ((x int) (y int) (a int) (b int) (T int))
  :prop (implies (<= 0 T) (<= (- T) a) (<= a T) (<= (- T) b) (<= b T)
                 :then (<= (+ (* (+ (* a x) (* b y)) (+ (* a x) (* b y)))
                              (* (- (* a x) (* b y)) (- (* a x) (* b y))))
                           (* (* 2 (* T T)) (+ (* x x) (* y y)))))
  :by ((intro ht ha1 ha2 hb1 hb2)
       (have hasq (<= (* a a) (* T T)) :by (exact (int-sq-le-sq a T ht ha1 ha2)))
       (have hbsq (<= (* b b) (* T T)) :by (exact (int-sq-le-sq b T ht hb1 hb2)))
       (have hx2 (<= 0 (* x x)) :by (exact (int-square-nonnegative x)))
       (have hy2 (<= 0 (* y y)) :by (exact (int-square-nonnegative y)))
       (have h1 (<= (* (* a a) (* x x)) (* (* T T) (* x x))) :by (grind *))
       (have h2 (<= (* (* b b) (* y y)) (* (* T T) (* y y))) :by (grind *))
       (have expand (= (+ (* (+ (* a x) (* b y)) (+ (* a x) (* b y)))
                          (* (- (* a x) (* b y)) (- (* a x) (* b y))))
                       (* 2 (+ (* (* a a) (* x x)) (* (* b b) (* y y)))))
             :by (grind))
       (rw expand)
       (omega)))

(defun weights-bounded-p (ws T)
  "Return t if every weight in WS lies between -T and T."
  (if (null ws)
      t
    (pcase (car ws)
      (`(weights ,a ,b)
       (and (<= (- T) a) (<= a T)
            (<= (- T) b) (<= b T)
            (weights-bounded-p (cdr ws) T))))))
(tel-declare weights-bounded-p ((ws (list weights)) (T int)) :returns bool
  :termination-by (length ws))

(tel-theorem path-tail-norm ((ws (list weights)) (T int))
  :prop (implies (<= 0 T) (weights-bounded-p ws T)
                 :then (<= (+ (* (vec2-first (path-tail ws))
                                 (vec2-first (path-tail ws)))
                              (* (vec2-second (path-tail ws))
                                 (vec2-second (path-tail ws))))
                           (* 2 (expt (* 2 (* T T)) (length ws)))))
  :by (induction ws
        (nil
         (intro ht hb)
         (simp path-tail vec2-first vec2-second))
        ((cons w rest ih)
         (intro ht hb)
         (cases w ((weights a b)
          (rw (weights-bounded-p (cons (list 'weights a b) rest) T) :at hb)
          (simp :at hb)
          (obtain (ha1 ha2 hb1 hb2 hrest) hb)
          (have ihb :from (ih ht hrest))
          (have tc :from (path-tail-cons a b rest))
          (obtain (t0 t1) tc)
          (have step :from (step-norm (vec2-first (path-tail rest))
                                      (vec2-second (path-tail rest))
                                      a b T ht ha1 ha2 hb1 hb2))
          (have len (= (length (cons (list 'weights a b) rest))
                       (+ 1 (length rest))) :by ((simp) (omega)))
          (have expstep (= (* 2 (expt (* 2 (* T T)) (+ 1 (length rest))))
                           (* (* 2 (* T T))
                              (* 2 (expt (* 2 (* T T)) (length rest)))))
                :by (grind))
          (have hx2 (<= 0 (* (vec2-first (path-tail rest))
                             (vec2-first (path-tail rest))))
                :by (exact (int-square-nonnegative (vec2-first (path-tail rest)))))
          (have hy2 (<= 0 (* (vec2-second (path-tail rest))
                             (vec2-second (path-tail rest))))
                :by (exact (int-square-nonnegative (vec2-second (path-tail rest)))))
          (have ht2 (<= 0 (* 2 (* T T))) :by (exact (int-two-tt-nonneg T ht)))
          (have mul (<= (* (* 2 (* T T))
                           (+ (* (vec2-first (path-tail rest))
                                 (vec2-first (path-tail rest)))
                              (* (vec2-second (path-tail rest))
                                 (vec2-second (path-tail rest)))))
                        (* (* 2 (* T T))
                           (* 2 (expt (* 2 (* T T)) (length rest)))))
                :by (exact (int-mul-le-mul-of-nonneg-left
                            (* 2 (* T T))
                            (+ (* (vec2-first (path-tail rest))
                                  (vec2-first (path-tail rest)))
                               (* (vec2-second (path-tail rest))
                                  (vec2-second (path-tail rest))))
                            (* 2 (expt (* 2 (* T T)) (length rest)))
                            ht2 ihb)))
          (rw t0 t1 len expstep)
          (omega))))))

(tel-theorem path-power-factor ((T int) (k nat))
  :prop (= (* 2 (expt (* 2 (* T T)) k))
           (* (expt 2 (+ k 1)) (expt T (* 2 k))))
  :by (induction k
        (zero (simp))
        ((succ k ih)
         (have e1 (= (+ (+ k 1) 1) (+ k 2)) :by (omega))
         (have e2 (= (* 2 (+ k 1)) (+ (* 2 k) 2)) :by (omega))
         (rw e1 e2)
         (grind))))

(tel-theorem toy-path-character-sum-bound ((ws (list weights)) (T int))
  :prop (implies (<= 0 T) (weights-bounded-p ws T)
                 :then (<= (* (path-character-sum ws 0 nil)
                              (path-character-sum ws 0 nil))
                           (* (expt 2 (+ (length ws) 1))
                              (expt T (* 2 (length ws))))))
  :by ((intro ht hb)
       (have eqf :from (path-character-equals-first ws))
       (have norm :from (path-tail-norm ws T ht hb))
       (have factor :from (path-power-factor T (length ws)))
       (have ysq (<= 0 (* (vec2-second (path-tail ws))
                          (vec2-second (path-tail ws))))
             :by (exact (int-square-nonnegative (vec2-second (path-tail ws)))))
       (rw eqf)
       (rw factor :at norm)
       (omega)))

;;;; Toy analogue 2 (not Lemma 2): even powers of integer eigenvalues

(tel-type eig (or (eig int nat)))

(defun eig-int-abs (x) (if (< x 0) (- x) x))
(tel-declare eig-int-abs ((x int)) :returns int)

(defun eig-pow (x n)
  (if (= n 0) 1 (* x (eig-pow x (- n 1)))))
(tel-declare eig-pow ((x int) (n nat)) :returns int :termination-by n)

(defun npow (b n)
  (if (= n 0) 1 (* b (npow b (- n 1)))))
(tel-declare npow ((b nat) (n nat)) :returns nat :termination-by n)

(tel-theorem npow-succ ((b nat) (n nat))
  :prop (= (npow b (+ n 1)) (* b (npow b n)))
  :by ((rw (npow b (+ n 1))) (grind)))

(tel-theorem npow-zero ((b nat))
  :prop (= (npow b 0) 1)
  :by ((rw (npow b 0)) (simp)))

(tel-theorem npow-one ((b nat))
  :prop (= (npow b 1) b)
  :by ((rw (npow b 1)) (have e (= (- 1 1) 0) :by (omega)) (rw e) (rw (npow b 0)) (simp)))

(tel-theorem npow-add ((b nat) (m nat) (n nat))
  :prop (= (npow b (+ m n)) (* (npow b m) (npow b n)))
  :by (induction m
        (zero
         (have e (= (+ 0 n) n) :by (omega))
         (rw e)
         (rw (npow b 0))
         (simp))
        ((succ m ih)
         (have e (= (+ (+ m 1) n) (+ (+ m n) 1)) :by (omega))
         (rw e)
         (rw (npow-succ b (+ m n)))
         (rw (npow-succ b m))
         (rw ih)
         (grind))))

(tel-theorem npow-binomial-lower ((B nat) (m nat))
  :prop (<= (+ (npow B (+ m 1)) (* (+ m 1) (npow B m)))
            (npow (+ B 1) (+ m 1)))
  :by (induction m
        (zero
         (rw (npow-succ B 0))
         (rw (npow-succ (+ B 1) 0))
         (rw (npow-zero B))
         (rw (npow-zero (+ B 1)))
         (simp))
        ((succ m ih)
         (have e1 (= (+ (+ m 1) 1) (+ m 2)) :by (omega))
         (have rhs (= (npow (+ B 1) (+ m 2))
                      (* (+ B 1) (npow (+ B 1) (+ m 1))))
               :by (rw (npow-succ (+ B 1) (+ m 1))))
         (have expand2 (= (npow B (+ m 1)) (* B (npow B m)))
               :by (rw (npow-succ B m)))
         (have expand1 (= (npow B (+ m 2)) (* B (npow B (+ m 1))))
               :by (rw (npow-succ B (+ m 1))))
         (have step (<= (* (+ B 1)
                           (+ (npow B (+ m 1)) (* (+ m 1) (npow B m))))
                        (* (+ B 1) (npow (+ B 1) (+ m 1))))
               :by (grind *))
         (rw expand2 :at step)
         (rw e1)
         (rw rhs)
         (rw expand1)
         (rw expand2)
         (have lift (= (+ (+ (* B (* B (npow B m)))
                             (* (+ m 2) (* B (npow B m))))
                          (* (+ m 1) (npow B m)))
                       (* (+ B 1)
                          (+ (* B (npow B m)) (* (+ m 1) (npow B m)))))
               :by (grind))
         (omega))))

(tel-theorem npow-one-base ((n nat))
  :prop (= (npow 1 n) 1)
  :by (induction n
        (zero (rw (npow 1 0)) (simp))
        ((succ n ih)
         (rw (npow-succ 1 n))
         (rw ih))))

(tel-theorem npow-positive ((b nat) (k nat))
  :prop (implies (<= 1 b) :then (<= 1 (npow b k)))
  :by (induction k
        (zero (intro h) (rw (npow b 0)) (simp))
        ((succ k ih)
         (intro h)
         (have ihv :from (ih h))
         (rw (npow-succ b k))
         (have mul (<= 1 (* b (npow b k))) :by (grind *))
         (exact mul))))

(tel-theorem npow-domination ((B nat) (C nat))
  :prop (∃ ((n nat))
          (and (<= 1 n) (= (% n 2) 0)
               (< (* C (npow B n)) (npow (+ B 1) n))))
  :by ((exists (* 2 (+ 1 (* C B))))
       (have nval (<= 1 (* 2 (+ 1 (* C B)))) :by (omega))
       (have neven (= (% (* 2 (+ 1 (* C B))) 2) 0) :by (omega))
       (have gt (<= 1 (* 2 (+ 1 (* C B)))) :by (omega))
       (by-cases zero (= B 0)
         (t
          (have nz (not (= (* 2 (+ 1 (* C 0))) 0)) :by (omega))
          (have brw (= (npow B (* 2 (+ 1 (* C B)))) 0)
                :by ((rw zero)
                     (rw (npow 0 (* 2 (+ 1 (* C 0)))))
                     (simp nz)))
          (have lrw (= (* C (npow B (* 2 (+ 1 (* C B))))) 0)
                :by ((rw brw) (simp)))
          (have eplus (= (+ B 1) 1) :by (omega))
          (have rrw (= (npow (+ B 1) (* 2 (+ 1 (* C B)))) 1)
                :by ((rw zero)
                     (have e2 (= (+ 0 1) 1) :by (omega))
                     (rw e2)
                     (exact (npow-one-base (* 2 (+ 1 (* C 0)))))))
          (rw lrw)
          (rw rrw)
          (omega))
         (nil
          (have Bpos (<= 1 B) :by (omega))
          (have npos (<= 1 (npow B (- (* 2 (+ 1 (* C B))) 1)))
                :by (exact (npow-positive B (- (* 2 (+ 1 (* C B))) 1) Bpos)))
          (have ngt (< (* C B) (* 2 (+ 1 (* C B)))) :by (grind *))
          (have nmul (< (* (* C B) (npow B (- (* 2 (+ 1 (* C B))) 1)))
                        (* (* 2 (+ 1 (* C B))) (npow B (- (* 2 (+ 1 (* C B))) 1))))
                :by (grind *))
          (have spr (= (npow B (* 2 (+ 1 (* C B))))
                       (* B (npow B (- (* 2 (+ 1 (* C B))) 1))))
                :by ((rw (<- (npow-succ B (- (* 2 (+ 1 (* C B))) 1))))
                     (have e (= (+ (- (* 2 (+ 1 (* C B))) 1) 1)
                                 (* 2 (+ 1 (* C B)))) :by (omega))
                     (rw e)))
          (have lhs (= (* C (npow B (* 2 (+ 1 (* C B)))))
                       (* (* C B) (npow B (- (* 2 (+ 1 (* C B))) 1))))
                :by ((rw spr) (grind)))
          (rw lhs)
          (have bin :from (npow-binomial-lower B (- (* 2 (+ 1 (* C B))) 1)))
          (have ebin (= (+ (- (* 2 (+ 1 (* C B))) 1) 1) (* 2 (+ 1 (* C B)))) :by (omega))
          (rw ebin :at bin)
          (have bin2 (<= (+ (npow B (* 2 (+ 1 (* C B))))
                            (* (* 2 (+ 1 (* C B)))
                               (npow B (- (* 2 (+ 1 (* C B))) 1))))
                           (npow (+ B 1) (* 2 (+ 1 (* C B)))))
                :by (exact bin))
          (omega)))))

(tel-theorem npow-monotone ((a nat) (b nat) (n nat))
  :prop (implies (<= a b) :then (<= (npow a n) (npow b n)))
  :by (induction n
        (zero (intro h) (rw (npow a 0)) (rw (npow b 0)) (simp))
        ((succ n ih)
         (intro h)
         (have i :from (ih h))
         (rw (npow-succ a n))
         (rw (npow-succ b n))
         (grind *))))

(tel-theorem eig-pow-succ ((x int) (n nat))
  :prop (= (eig-pow x (+ n 1)) (* x (eig-pow x n)))
  :by ((rw (eig-pow x (+ n 1))) (grind)))

(tel-theorem eig-pow-zero ((x int))
  :prop (= (eig-pow x 0) 1)
  :by ((rw (eig-pow x 0)) (simp)))

(tel-theorem eig-pow-one ((x int))
  :prop (= (eig-pow x 1) x)
  :by ((rw (eig-pow x 1)) (have e (= (- 1 1) 0) :by (omega)) (rw e) (rw (eig-pow x 0)) (simp)))

(tel-theorem eig-pow-add ((x int) (m nat) (n nat))
  :prop (= (eig-pow x (+ m n)) (* (eig-pow x m) (eig-pow x n)))
  :by (induction m
        (zero
         (have e (= (+ 0 n) n) :by (omega))
         (rw e)
         (rw (eig-pow x 0))
         (simp))
        ((succ m ih)
         (have e (= (+ (+ m 1) n) (+ (+ m n) 1)) :by (omega))
         (rw e)
         (rw (eig-pow-succ x (+ m n)))
         (rw (eig-pow-succ x m))
         (rw ih)
         (grind))))

(tel-theorem eig-pow-even-square ((x int) (k nat))
  :prop (= (eig-pow x (* 2 k)) (* (eig-pow x k) (eig-pow x k)))
  :by (induction k
        (zero (rw (eig-pow x 0)) (simp))
        ((succ k ih)
         (have e (= (* 2 (+ k 1)) (+ (* 2 k) 2)) :by (omega))
         (rw e)
         (have add (= (+ (* 2 k) 2) (+ (* 2 k) (+ 1 1))) :by (omega))
         (rw add)
         (rw (eig-pow-add x (* 2 k) 2))
         (rw ih)
         (rw (eig-pow-add x 1 1))
         (rw (eig-pow-one x))
         (rw (eig-pow-succ x k))
         (grind))))

(tel-theorem eig-pow-neg-square-any ((x int) (k nat))
  :prop (= (* (eig-pow (- x) k) (eig-pow (- x) k))
           (* (eig-pow x k) (eig-pow x k)))
  :by (induction k
        (zero (rw (eig-pow x 0)) (rw (eig-pow (- x) 0)) (simp))
        ((succ k ih)
         (rw (eig-pow-succ (- x) k))
         (rw (eig-pow-succ x k))
         (have expand (= (* (* (- x) (eig-pow (- x) k))
                            (* (- x) (eig-pow (- x) k)))
                         (* (* x x) (* (eig-pow (- x) k) (eig-pow (- x) k))))
               :by (grind))
         (have expand2 (= (* (* x (eig-pow x k)) (* x (eig-pow x k)))
                          (* (* x x) (* (eig-pow x k) (eig-pow x k))))
               :by (grind))
         (rw expand)
         (rw expand2)
         (rw ih)
         )))   

(tel-theorem eig-pow-even-abs ((x int) (k nat))
  :prop (= (eig-pow x (* 2 k)) (eig-pow (eig-int-abs x) (* 2 k)))
  :by ((by-cases neg (< x 0)
         (t (have e (= (eig-int-abs x) (- x)) :by (simp eig-int-abs neg))
            (rw e)
            (rw (eig-pow-even-square x k))
            (rw (eig-pow-even-square (- x) k))
            (rw (eig-pow-neg-square-any x k)))
         (nil (have e (= (eig-int-abs x) x) :by (simp eig-int-abs neg))
              (rw e)))))

(tel-theorem eig-pow-even-nonneg ((x int) (k nat))
  :prop (<= 0 (eig-pow x (* 2 k)))
  :by ((rw (eig-pow-even-square x k))
       (have h :from (int-square-nonnegative (eig-pow x k)))
       (exact h)))

(tel-theorem eig-int-abs-nonneg ((x int))
  :prop (<= 0 (eig-int-abs x))
  :by ((by-cases neg (< x 0)
         (t (simp eig-int-abs neg) (omega))
         (nil (simp eig-int-abs neg) (omega)))))


(tel-theorem eig-int-abs-natabs ((e int))
  :prop (= (abs (eig-int-abs e)) (abs e))
  :by ((by-cases neg (< e 0)
         (t (simp eig-int-abs neg))
         (nil (simp eig-int-abs neg)))))

(tel-theorem eig-int-abs-equals-abs ((e int))
  :prop (= (eig-int-abs e) (abs e))
  :by ((by-cases neg (< e 0)
         (t (simp eig-int-abs neg) (omega))
         (nil (simp eig-int-abs neg) (omega)))))

(defun power-sum (es n)
  (if (null es) 0
    (pcase (car es)
      (`(eig ,e ,m)
       (+ (* m (eig-pow e n)) (power-sum (cdr es) n))))))
(tel-declare power-sum ((es (list eig)) (n nat)) :returns int
  :termination-by (length es))

(defun eig-valid-p (es)
  "Return t if every eigenvalue in ES has multiplicity at least one."
  (if (null es) t
    (pcase (car es)
      (`(eig ,_ ,m) (and (<= 1 m) (eig-valid-p (cdr es)))))))
(tel-declare eig-valid-p ((es (list eig))) :returns bool
  :termination-by (length es))

(tel-theorem power-sum-nonneg-even ((es (list eig)) (k nat))
  :prop (implies (eig-valid-p es) :then (<= 0 (power-sum es (* 2 k))))
  :by (induction es
        (nil (intro hv) (simp power-sum))
        ((cons w rest ih)
         (intro hv)
         (cases w ((eig e m)
          (rw (eig-valid-p (cons (list 'eig e m) rest)) :at hv)
          (simp :at hv)
          (obtain (hm hrest) hv)
          (have ihv :from (ih hrest))
          (rw (power-sum (cons (list 'eig e m) rest) (* 2 k)))
          (have hpow (<= 0 (eig-pow e (* 2 k))) :by (exact (eig-pow-even-nonneg e k)))
          (have hterm (<= 0 (* m (eig-pow e (* 2 k)))) :by (grind *))
          (simp)
          (omega))))))

(tel-theorem power-sum-head-lower ((e int) (m nat) (rest (list eig)) (k nat))
  :prop (implies (eig-valid-p (cons (list 'eig e m) rest))
                 :then (<= (eig-pow (eig-int-abs e) (* 2 k))
                           (power-sum (cons (list 'eig e m) rest) (* 2 k))))
  :by ((intro hv)
       (rw (eig-valid-p (cons (list 'eig e m) rest)) :at hv)
       (simp :at hv)
       (obtain (hm hrest) hv)
       (have ihv :from (power-sum-nonneg-even rest k hrest))
       (rw (power-sum (cons (list 'eig e m) rest) (* 2 k)))
       (have habs :from (eig-pow-even-abs e k))
       (have hP (<= 0 (eig-pow (eig-int-abs e) (* 2 k)))
             :by (exact (eig-pow-even-nonneg (eig-int-abs e) k)))
       (simp)
       (rw habs)
       (have hmono (<= (eig-pow (eig-int-abs e) (* 2 k))
                       (* m (eig-pow (eig-int-abs e) (* 2 k))))
             :by (exact (int-le-nat-mul m (eig-pow (eig-int-abs e) (* 2 k)) hm hP)))
       (omega)))

(tel-theorem eig-pow-nonneg-npow ((x int) (n nat))
  :prop (implies (<= 0 x) :then (= (eig-pow x n) (npow (abs x) n)))
  :by ((intro h)
       (have e (= (abs x) x) :by (omega))
       (induction n
         (zero (rw (eig-pow x 0)) (rw (npow (abs x) 0)) (simp))
         ((succ n ih)
          (rw (eig-pow-succ x n))
          (rw (npow-succ (abs x) n))
          (rw ih)
          (grind)))))

(tel-theorem toy-power-sum-bound ((e int) (m nat) (rest (list eig)) (B nat) (C nat))
  :prop (implies (eig-valid-p (cons (list 'eig e m) rest))
                 (∀ ((n nat))
                   (implies (<= 1 n)
                            :then (<= (abs (power-sum (cons (list 'eig e m) rest) n))
                                      (* C (npow B n)))))
                 :then (<= (eig-int-abs e) B))
  :by ((intro hv hbd)
       (by-cases big (> (eig-int-abs e) B)
         (t
          (obtain ((n nat) (hn1 (hneven hlt))) (npow-domination B C))
          (have en (= n (* 2 (/ n 2))) :by (omega))
          (have hbdn :from (hbd n hn1))
          (have lower :from (power-sum-head-lower e m rest (/ n 2) hv))
          (rw (<- en) :at lower)
          (have Mnonneg :from (eig-int-abs-nonneg e))
          (have Mnp0 :from (eig-pow-nonneg-npow (eig-int-abs e) n Mnonneg))
          (have habs :from (eig-int-abs-natabs e))
          (have Mnp (= (eig-pow (eig-int-abs e) n) (npow (abs e) n))
                :by ((rw habs :at Mnp0) (exact Mnp0)))
          (have Mge (<= (+ B 1) (eig-int-abs e)) :by (omega))
          (have MgeNat (<= (+ B 1) (abs e))
                :by ((rw (eig-int-abs-equals-abs e) :at Mge) (omega)))
          (have mono :from (npow-monotone (+ B 1) (abs e) n MgeNat))
          (rw Mnp :at lower)
          (have low2 (<= (npow (+ B 1) n) (power-sum (cons (list 'eig e m) rest) n))
                :by (omega))
          (have strict (< (* C (npow B n)) (power-sum (cons (list 'eig e m) rest) n))
                :by (omega))
          (have nonnegB (<= 0 (* C (npow B n))) :by (omega))
          (have posP (< 0 (power-sum (cons (list 'eig e m) rest) n)) :by (omega))
          (have leAbs (<= (power-sum (cons (list 'eig e m) rest) n)
                          (abs (power-sum (cons (list 'eig e m) rest) n)))
                :by (omega))
          (omega))
         (nil (omega)))))

;;;; Toy analogue 3 (not Proposition 4): scalar alternating-sum arithmetic

(defun alt-sum (xs)
  "Return x0 - x1 + x2 - ... for the integer list XS."
  (if (null xs) 0 (- (car xs) (alt-sum (cdr xs)))))
(tel-declare alt-sum ((xs (list int))) :returns int
  :termination-by (length xs))

(tel-theorem toy-gysin-alternating-sum ((x0 int) (x1 int) (k int) (tail (list int)))
  :prop (= (+ (alt-sum (cons (+ k x1) tail))
              (alt-sum (cons x0 (cons x1 tail))))
           (+ k x0))
  :by ((rw (alt-sum (cons (+ k x1) tail)))
       (rw (alt-sum (cons x0 (cons x1 tail))))
       (no-unfold alt-sum)
       (rw (alt-sum (cons x1 tail)))
       (no-unfold alt-sum)
       (omega)))

;;; toy-deligne-frobenius.el ends here
