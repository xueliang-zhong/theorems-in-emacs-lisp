;;; gauss-crt.el --- Gauss's Chinese remainder theorem -*- lexical-binding: t; -*-

;; Gauss's constructive proof of the Chinese remainder theorem: for
;; coprime moduli m and n, and residues a and b, the congruence system
;;
;;     x = a (mod m),    x = b (mod n)
;;
;; has one residue class modulo m*n.  The algorithm:
;;
;;   1. extended Euclid returns x, y with m*x + n*y = gcd(m, n) = 1;
;;   2. the inverse of m modulo n is x, and the solution is
;;          a + m * (b - a) * x,
;;      reduced modulo m*n to the canonical residue in [0, m*n).
;;
;; The theorems prove the Bezout identity of the extended Euclidean
;; algorithm, that the inverse satisfies m*x = 1 (mod n), that the
;; constructed number satisfies both congruences, and that any two
;; solutions are congruent modulo m*n.

(require 'tel)

;;;; Extended Euclid and Bezout's identity

(tel-type bezout (or (bezout nat int int)))

(defun bezout-g (b)
  "Return the gcd component of the Bezout triple B."
  (pcase b (`(bezout ,g ,_ ,_) g)))
(tel-declare bezout-g ((b bezout)) :returns nat)

(defun bezout-x (b)
  "Return the coefficient of the first argument in B."
  (pcase b (`(bezout ,_ ,x ,_) x)))
(tel-declare bezout-x ((b bezout)) :returns int)

(defun bezout-y (b)
  "Return the coefficient of the second argument in B."
  (pcase b (`(bezout ,_ ,_ ,y) y)))
(tel-declare bezout-y ((b bezout)) :returns int)

(defun ext-gcd (a b)
  "Return (bezout g x y) with g = gcd(A, B) and a*x + b*y = g."
  (if (= b 0)
      (list 'bezout a 1 0)
    (let ((q (/ a b)))
      (pcase (ext-gcd b (% a b))
        (`(bezout ,g ,x ,y)
         (list 'bezout g y (- x (* q y))))))))
(tel-declare ext-gcd ((a nat) (b nat)) :returns bezout :termination-by b)

(tel-theorem gcd-mod-step ((a nat) (b nat))
  :prop (implies (not (= b 0)) :then (= (cl-gcd a b) (cl-gcd b (% a b))))
  :by ((intro h)
       (have h1 (= (cl-gcd a b) (cl-gcd b a)) :by (rw (lean "Nat.gcd_comm")))
       (rw h1)
       (have h2 (= (cl-gcd b a) (cl-gcd (% a b) b)) :by (rw (lean "Nat.gcd_rec")))
       (rw h2)
       (have h3 (= (cl-gcd (% a b) b) (cl-gcd b (% a b))) :by (rw (lean "Nat.gcd_comm")))
       (rw h3)))

(tel-theorem ext-gcd-spec ((a nat) (b nat))
  :prop (and (= (bezout-g (ext-gcd a b)) (cl-gcd a b))
             (= (+ (* a (bezout-x (ext-gcd a b)))
                   (* b (bezout-y (ext-gcd a b))))
                (bezout-g (ext-gcd a b))))
  :by (fun-induction (ext-gcd a b)
        ((a) (simp bezout-g bezout-x bezout-y cl-gcd))
        (((aa nat) (bb nat) h (qq nat) (gg nat) (xx int) (yy int) heq ih)
         (simp bezout-g bezout-x bezout-y :at ih)
         (simp heq :at ih)
         (simp bezout-g bezout-x bezout-y)
         (obtain (hg hrel) :from ih)
         (have step :from (gcd-mod-step aa bb h))
         (have divmod (= aa (+ (* bb qq) (% aa bb)))
               :by (lean "have hdm := Nat.div_add_mod aa bb\nhave hdm' : bb * qq + aa % bb = aa := hdm\nomega"))
         (have hg2 (= gg (cl-gcd aa bb)) :by (grind))
         (have hexp (= (+ (* aa yy) (* bb (- xx (* qq yy)))) gg)
               :by ((rw divmod) (grind)))
         (constructor)
         (exact hg2)
         (exact hexp))))

;;;; Modular inverse and the CRT construction

(defun gauss-mod-inverse (a m)
  "Return the Bezout coefficient x of A as an inverse modulo M."
  (bezout-x (ext-gcd a m)))
(tel-declare gauss-mod-inverse ((a nat) (m nat)) :returns int)

(tel-theorem gauss-mod-inverse-correct ((a nat) (m nat))
  :prop (implies (= (cl-gcd a m) 1)
                 :then (divides m (- (* a (gauss-mod-inverse a m)) 1)))
  :by ((intro h)
       (unfold gauss-mod-inverse)
       (have spec :from (ext-gcd-spec a m))
       (have hg (= (bezout-g (ext-gcd a m)) (cl-gcd a m)) :by (grind))
       (have hrel (= (+ (* a (bezout-x (ext-gcd a m)))
                        (* m (bezout-y (ext-gcd a m))))
                     (bezout-g (ext-gcd a m))) :by (grind))
       (have hsum (= (+ (* a (bezout-x (ext-gcd a m)))
                        (* m (bezout-y (ext-gcd a m)))) 1) :by (grind))
       (have hd (divides m (* m (bezout-y (ext-gcd a m))))
             :by (lean "exact Int.dvd_mul_right _ _"))
       (have hdneg (divides m (- (* m (bezout-y (ext-gcd a m)))))
             :by (lean "exact Int.dvd_neg.mpr hd"))
       (have heq (= (- (* a (bezout-x (ext-gcd a m))) 1)
                    (- (* m (bezout-y (ext-gcd a m))))) :by (grind))
       (rw heq)
       (exact hdneg)))

(defun gauss-crt-raw (a b m n)
  "Return a + m*(b - a)*x with x the inverse of M modulo N."
  (+ a (* m (* (- b a) (gauss-mod-inverse m n)))))
(tel-declare gauss-crt-raw ((a int) (b int) (m nat) (n nat)) :returns int)

(defun gauss-crt (a b m n)
  "Return the canonical solution in [0, M*N) of x = A mod M, x = B mod N."
  (mod (gauss-crt-raw a b m n) (* m n)))
(tel-declare gauss-crt ((a int) (b int) (m nat) (n nat)) :returns int
  :requires (and (> m 0) (> n 0)))

(tel-theorem gauss-crt-raw-m ((a int) (b int) (m nat) (n nat))
  :prop (divides m (- (gauss-crt-raw a b m n) a))
  :by ((unfold gauss-crt-raw)
       (lean "have heq : a + (m:Int) * ((b - a) * gauss_mod_inverse m n) - a = (m:Int) * ((b - a) * gauss_mod_inverse m n) := by omega\nrw [heq]\nexact Int.dvd_mul_right _ _")))

(tel-theorem gauss-crt-raw-n ((a int) (b int) (m nat) (n nat))
  :prop (implies (= (cl-gcd m n) 1)
                 :then (divides n (- (gauss-crt-raw a b m n) b)))
  :by ((intro h)
       (unfold gauss-crt-raw)
       (have inv :from (gauss-mod-inverse-correct m n h))
       (have hprod (divides n (* (- b a) (- (* m (gauss-mod-inverse m n)) 1)))
             :by (lean "exact Int.dvd_mul_of_dvd_right (b := b - a) inv"))
       (have heq (= (- (+ a (* m (* (- b a) (gauss-mod-inverse m n)))) b)
                    (* (- b a) (- (* m (gauss-mod-inverse m n)) 1))) :by (grind))
       (rw heq)
       (exact hprod)))

(tel-theorem gauss-mod-preserves-dvd ((d nat) (modulus nat) (z int) (a int))
  :prop (implies (> modulus 0) (divides d modulus) (divides d (- z a))
                 :then (divides d (- (mod z modulus) a)))
  :by ((intro hpos hdm hza)
       (lean "have h1 : (modulus : Int) ∣ z % (modulus : Int) - z := Int.dvd_emod_sub_self\nhave hdm' : (d : Int) ∣ (modulus : Int) := Int.ofNat_dvd.mpr hdm\nhave h2 : (d : Int) ∣ z % (modulus : Int) - z := Int.dvd_trans hdm' h1\nhave h3 := Int.dvd_add h2 hza\nhave heq : z % (modulus : Int) - z + (z - a) = z % (modulus : Int) - a := by omega\nrwa [heq] at h3")))

(tel-theorem gauss-crt-solves ((a int) (b int) (m nat) (n nat))
  :prop (implies (> m 0) (> n 0) (= (cl-gcd m n) 1)
                 :then (and (divides m (- (gauss-crt a b m n) a))
                            (divides n (- (gauss-crt a b m n) b))))
  :by ((intro hm hn hc)
       (unfold gauss-crt)
       (have rawm :from (gauss-crt-raw-m a b m n))
       (have rawn :from (gauss-crt-raw-n a b m n hc))
       (have hmn (> (* m n) 0) :by (grind *))
       (have mdiv (divides m (* m n)) :by (grind divides *))
       (have ndiv (divides n (* m n)) :by (grind divides *))
       (constructor)
       (exact (gauss-mod-preserves-dvd m (* m n) (gauss-crt-raw a b m n) a hmn mdiv rawm))
       (exact (gauss-mod-preserves-dvd n (* m n) (gauss-crt-raw a b m n) b hmn ndiv rawn))))

(tel-theorem gauss-crt-in-range ((a int) (b int) (m nat) (n nat))
  :prop (implies (> m 0) (> n 0)
                 :then (and (<= 0 (gauss-crt a b m n))
                            (< (gauss-crt a b m n) (* m n))))
  :by ((intro hm hn)
       (unfold gauss-crt)
       (have hmn (> (* m n) 0) :by (grind *))
       (grind mod)))

;;;; Uniqueness modulo m*n

(tel-theorem gauss-int-mul-dvd ((m nat) (n nat) (z int))
  :prop (implies (= (cl-gcd m n) 1) (divides m z) (divides n z)
                 :then (divides (* m n) z))
  :by ((intro hc hm hn)
       (lean "have hm' : m ∣ z.natAbs := Int.ofNat_dvd_left.mp hm\nhave hn' : n ∣ z.natAbs := Int.ofNat_dvd_left.mp hn\nhave hmn : m * n ∣ z.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hm' hn'\nexact Int.ofNat_dvd_left.mpr hmn")))

(tel-theorem gauss-crt-unique ((a int) (b int) (m nat) (n nat) (x1 int) (x2 int))
  :prop (implies (= (cl-gcd m n) 1)
                 (divides m (- x1 a)) (divides m (- x2 a))
                 (divides n (- x1 b)) (divides n (- x2 b))
                 :then (divides (* m n) (- x1 x2)))
  :by ((intro hc hm1 hm2 hn1 hn2)
       (have hmd (divides m (- x1 x2))
             :by (lean "have h := Int.dvd_sub hm1 hm2\nhave heq : (x1 - a) - (x2 - a) = x1 - x2 := by omega\nrwa [heq] at h"))
       (have hnd (divides n (- x1 x2))
             :by (lean "have h := Int.dvd_sub hn1 hn2\nhave heq : (x1 - b) - (x2 - b) = x1 - x2 := by omega\nrwa [heq] at h"))
       (exact (gauss-int-mul-dvd m n (- x1 x2) hc hmd hnd))))

(tel-theorem gauss-crt-example ()
  :prop (and (= (gauss-crt 2 3 3 5) 8)
             (= (gauss-crt 1 2 5 7) 16))
  :by (decide))

;;; gauss-crt.el ends here
