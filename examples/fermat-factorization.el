;;; fermat-factorization.el --- Fermat's difference-of-squares factorization -*- lexical-binding: t; -*-

;; Fermat's factorization method searches for a representation
;;
;;     n = a^2 - b^2 = (a - b)(a + b).
;;
;; For each a up to (n + 1)/2 it checks whether a^2 - n is a square b^2
;; with b <= a.  `fermat-square-root' checks the square by bounded trial
;; search; `fermat-search' scans the values of a; and `fermat-factor'
;; returns the factor pair (a - b) . (a + b).
;;
;; The theorems prove:
;;   * every root returned by the bounded search is a genuine square;
;;   * the search returns a solution iff one exists in the range;
;;   * every solution yields n = a^2 - b^2 with b <= a;
;;   * every pair returned by `fermat-factor' multiplies to n.
;;
;; The concrete check finds 5959 = 59 * 101 and 15 = 3 * 5.  The method
;; works best when the two factors are close, as for 5959 = 59 * 101.

(require 'tel)

(tel-type fermat-root (or fermat-no-root (fermat-root nat)))
(tel-type fermat-result (or fermat-none (fermat-solution nat nat)))

(defun fermat-square-root (m limit)
  "Return (fermat-root b) with b <= LIMIT and b*b = M, or fermat-no-root."
  (named-let next ((b 0))
    (cond ((> b limit) 'fermat-no-root)
          ((= (* b b) m) (list 'fermat-root b))
          (t (next (+ b 1))))))
(tel-declare fermat-square-root ((m nat) (limit nat)) :returns fermat-root
  :loops ((next ((b nat)) fermat-root
            :termination-by (max 0 (- (+ limit 1) b)))))

(tel-theorem fermat-square-root-next-sound ((m nat) (limit nat) (start nat) (b nat))
  :prop (implies (equal (fermat-square-root/next m limit start) (list 'fermat-root b))
                 :then (and (<= start b) (<= b limit) (= (* b b) m)))
  :by ((fun-induction (fermat-square-root/next m limit start))
       (all-goals (grind *))))

(tel-theorem fermat-square-root-sound ((m nat) (limit nat) (b nat))
  :prop (implies (equal (fermat-square-root m limit) (list 'fermat-root b))
                 :then (and (<= b limit) (= (* b b) m)))
  :by ((intro h)
       (unfold fermat-square-root :at h)
       (have h0 :from (fermat-square-root-next-sound m limit 0 b h))
       (grind)))


(tel-theorem fermat-square-root-next-complete ((m nat) (limit nat) (start nat) (b nat))
  :prop (implies (<= start b) (<= b limit) (= (* b b) m)
                 :then (not (equal (fermat-square-root/next m limit start) 'fermat-no-root)))
  :by (fun-induction (fermat-square-root/next m limit start)
        (((s nat) hgt)
         (intro hsb hbl hm)
         (omega))
        (((s nat) hlimit heq)
         (intro hsb hbl hm)
         (grind))
        (((s nat) hlimit hne ih)
         (intro hsb hbl hm)
         (by-cases same (= s b)
           (t (subst same) (grind))
           (nil (have hnext (<= (+ s 1) b) :by (omega))
                (exact (ih hnext hbl hm)))))))

(tel-theorem fermat-square-root-complete ((m nat) (limit nat) (b nat))
  :prop (implies (<= b limit) (= (* b b) m)
                 :then (not (equal (fermat-square-root m limit) 'fermat-no-root)))
  :by ((intro hbl hm)
       (unfold fermat-square-root)
       (have zero (<= 0 b) :by (omega))
       (have h0 :from (fermat-square-root-next-complete m limit 0 b))
       (exact (h0 zero hbl hm))))

(defun fermat-search (n)
  "Return (fermat-solution a b) with n + b^2 = a^2, or fermat-none."
  (named-let next ((a 0))
    (cond ((> a (/ (+ n 1) 2)) 'fermat-none)
          ((< (* a a) n) (next (+ a 1)))
          (t (pcase (fermat-square-root (- (* a a) n) a)
               ('fermat-no-root (next (+ a 1)))
               (`(fermat-root ,b) (list 'fermat-solution a b)))))))
(tel-declare fermat-search ((n nat)) :returns fermat-result
  :loops ((next ((a nat)) fermat-result
            :termination-by (max 0 (- (+ (/ (+ n 1) 2) 1) a)))))

(defun fermat-factor (n)
  "Return (low . high) when Fermat's method finds n = low*high, else nil."
  (pcase (fermat-search n)
    ('fermat-none nil)
    (`(fermat-solution ,a ,b)
     (cons (max 0 (- a b)) (+ a b)))))
(tel-declare fermat-factor ((n nat)) :returns (or null (cons nat nat)))

(tel-theorem fermat-search-next-sound ((n nat) (start nat) (a nat) (b nat))
  :prop (implies (equal (fermat-search/next n start) (list 'fermat-solution a b))
                 :then (and (<= start a) (<= b a) (= (+ n (* b b)) (* a a))))
  :by (fun-induction (fermat-search/next n start)
        (((x nat) hgt) (intro h) (grind))
        (((x nat) hlimit hlt ih)
         (intro h)
         (have hi :from (ih h))
         (grind))
        (((x nat) hlimit hge hroot ih)
         (intro h)
         (have hi :from (ih h))
         (grind))
        (((x nat) hlimit hge (b0 nat) hroot)
         (intro h)
         (have hle (<= n (* x x)) :by (omega))
         (have rs :from (fermat-square-root-sound (- (* x x) n) x b0 hroot))
         (have hident (= (+ n (* b0 b0)) (* x x)) :by (grind *))
         (inject h with hx hb)
         (subst hx)
         (subst hb)
         (grind *))))

(tel-theorem fermat-search-sound ((n nat) (a nat) (b nat))
  :prop (implies (equal (fermat-search n) (list 'fermat-solution a b))
                 :then (and (<= b a) (= (+ n (* b b)) (* a a))))
  :by ((intro h)
       (unfold fermat-search :at h)
       (have h0 :from (fermat-search-next-sound n 0 a b h))
       (grind)))

(tel-theorem fermat-search-next-complete ((n nat) (start nat) (a nat) (b nat))
  :prop (implies (<= start a) (<= a (/ (+ n 1) 2))
                 (= (+ n (* b b)) (* a a)) (<= b a)
                 :then (not (equal (fermat-search/next n start) 'fermat-none)))
  :by (fun-induction (fermat-search/next n start)
        (((s nat) hgt)
         (intro hsa hal hab hba)
         (omega))
        (((s nat) hlimit hlt ih)
         (intro hsa hal hab hba)
         (by-cases same (= s a)
           (t (subst same) (grind))
           (nil (have hnext (<= (+ s 1) a) :by (omega))
                (exact (ih hnext hal hab hba)))))
        (((s nat) hlimit hge hroot ih)
         (intro hsa hal hab hba)
         (by-cases same (= s a)
           (t (exfalso)
              (have hbs (<= b s) :by (omega))
              (have hle (<= n (* s s)) :by (omega))
              (have hs2 (= (+ n (* b b)) (* s s)) :by (grind))
              (have hb2 (= (* b b) (- (* s s) n)) :by (omega))
              (have found :from (fermat-square-root-complete (- (* s s) n) s b hbs hb2))
              (grind))
           (nil (have hnext (<= (+ s 1) a) :by (omega))
                (exact (ih hnext hal hab hba)))))
        (((s nat) hlimit hge (b0 nat) hroot)
         (intro hsa hal hab hba h)
         (cases h))))

(tel-theorem fermat-search-complete ((n nat) (a nat) (b nat))
  :prop (implies (<= a (/ (+ n 1) 2)) (= (+ n (* b b)) (* a a)) (<= b a)
                 :then (not (equal (fermat-search n) 'fermat-none)))
  :by ((intro hal hab hba)
       (unfold fermat-search)
       (have zero (<= 0 a) :by (omega))
       (exact (fermat-search-next-complete n 0 a b zero hal hab hba))))

(tel-theorem fermat-factor-correct ((n nat) (a nat) (b nat))
  :prop (implies (equal (fermat-search n) (list 'fermat-solution a b))
                 :then (and (equal (fermat-factor n)
                                   (cons (max 0 (- a b)) (+ a b)))
                            (= (* (max 0 (- a b)) (+ a b)) n)))
  :by ((intro h)
       (have s :from (fermat-search-sound n a b h))
       (unfold fermat-factor)
       (simp h)
       (grind *)))

(tel-theorem fermat-factor-sound ((n nat) (low nat) (high nat))
  :prop (implies (equal (fermat-factor n) (cons low high))
                 :then (= (* low high) n))
  :by ((intro h)
       (unfold fermat-factor :at h)
       (cases (fermat-search n) :as hs
         (fermat-none (grind))
         ((fermat-solution a b)
          (have sound :from (fermat-search-sound n a b hs))
          (simp hs :at h)
          (obtain (hl hh) :from h)
          (subst hl)
          (subst hh)
          (grind *)))))

(tel-theorem fermat-factor-example ()
  :prop (and (equal (fermat-factor 5959) (cons 59 101))
             (equal (fermat-factor 15) (cons 3 5)))
  :by (decide))
