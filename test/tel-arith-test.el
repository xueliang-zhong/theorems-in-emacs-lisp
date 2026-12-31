;;; tel-arith-test.el --- Divisibility, gcd, products -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(ert-deftest tel-arith-int-products ()
  "Signed products have their order facts in `(grind *)` too."
  (let ((r (tel-check-program (tel-test-read "
\(tel-theorem sq ((x int)) :prop (<= 0 (* x x)) :by (grind *))
\(tel-theorem mono ((a int) (b int) (c int))
  :prop (implies (<= 0 c) (<= a b) :then (<= (* a c) (* b c))) :by (grind *))
\(tel-theorem nonneg ((a int) (b int))
  :prop (implies (<= 0 a) (<= 0 b) :then (<= 0 (* a b))) :by (grind *))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-arith-gcd-agrees-with-emacs ()
  (let ((p (tel-test-read "
\(defun g (a b c) (list (cl-gcd a b) (cl-gcd a b c) (cl-gcd b 0)))
\(tel-declare g ((a nat) (b nat) (c nat)) :returns (list nat))
\(defun h (a b) (list (cl-gcd a b) (cl-gcd a -6)))
\(tel-declare h ((a int) (b int)) :returns (list nat))")))
    (should (equal (tel-program-errors p) nil))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 60 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 10)))))

(ert-deftest tel-arith-theorems ()
  (let ((r (tel-check-program (tel-test-read "
\(defun half (n) (/ (* 2 n) 2)) (tel-declare half ((n nat)) :returns nat)
\(tel-theorem euclid ((q nat) (p nat) (k nat))
  :prop (implies (= (cl-gcd q p) 1) (divides q (* p k)) (divides q k)) :by (grind divides cl-gcd))
\(tel-theorem common ((d nat) (a nat) (b nat))
  :prop (implies (divides d a) (divides d b) (divides d (cl-gcd a b))) :by (grind cl-gcd))
\(tel-theorem bigger ((p nat) (k nat)) :prop (implies (<= 2 p) (<= 1 k) (<= 2 (* p k))) :by (grind *))
\(tel-theorem through ((a nat) (b nat) (c nat)) :prop (implies (divides a b) (< 0 c) (divides a (* c b)))
  :by (grind divides))
\(tel-theorem halves ((n nat)) :prop (= (half n) n) :by ((unfold half) (grind /)))
\(tel-theorem named ((n nat))
  :prop (forall ((m nat)) (implies (< 0 n) (= (% m n) 0) (divides n m)))
  :by ((intro m pos h) (generalize (% m n) r :as e) (subst h) (grind %)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-arith-mod ()
  "Elisp's mod on integers stays within a positive divisor."
  (let ((r (tel-check-program (tel-test-read "
\(defun wrap (i d n) (mod (+ i d) n))
\(tel-declare wrap ((i int) (d int) (n int)) :returns int :requires (> n 0))
\(tel-theorem bounds ((i int) (d int) (n int))
  :prop (implies (> n 0) (and (<= 0 (wrap i d n)) (< (wrap i d n) n)))
  :by ((intro h) (simp wrap) (omega)))
\(tel-theorem bounds-grind ((i int) (d int) (n int))
  :prop (implies (> n 0) (< (wrap i d n) n))
  :by ((intro h) (simp wrap) (grind mod)))
\(tel-theorem twice ((i int) (a int) (b int) (n int))
  :prop (implies (> n 0) (= (wrap (wrap i a n) b n) (wrap i (+ a b) n)))
  :by ((intro h) (simp wrap) (omega)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(defun tel-test-arith-proof (proof)
  "Return the Lean lines for PROOF of a theorem about a number n, or the error."
  (let ((p (tel-test-read (format "(tel-theorem th ((n nat)) :prop t :by %s)" proof))))
    (if (tel-program-errors p) (cdar (tel-program-errors p))
      (mapcar (lambda (l) (substring (car l) 2)) (tel-item-proof (car (tel-program-items p)))))))

(ert-deftest tel-arith-text ()
  (should (equal (tel-test-arith-proof "(generalize (+ n 1) m :as e)")
                 '("generalize e : n + 1 = m at *")))
  (should (equal (tel-test-arith-proof "(grind divides)")
                 '("grind [Tel.Arith.dvd_trans, Tel.Arith.dvd_mul_left, Tel.Arith.dvd_mul_right, Tel.Arith.le_of_dvd, Tel.Arith.euclid, Nat.dvd_refl, Nat.dvd_zero]")))
  (should (string-match-p "simp cannot use \\*; try grind"
                          (tel-test-arith-proof "(simp *)"))))

(ert-deftest tel-arith-intro-types ()
  "A plain name in intro takes its type from the statement."
  (let ((r (tel-check-program (tel-test-read "
\(tel-theorem a () :prop (forall ((n nat) (xs (list nat))) (implies (> n 0) (<= (length xs) (+ (length xs) n))))
  :by ((intro n xs h) (have k (< 0 (+ n (length xs))) :by (omega)) (omega)))"))))
    (should (equal (plist-get r :diagnostics) nil))))


(ert-deftest tel-arith-int-bridges ()
  "Standard Nat/Int and abs facts are available to (grind *)."
  (let ((r (tel-check-program (tel-test-read "
\(tel-theorem sq-bound ((a int) (T int))
  :prop (implies (<= (- T) a) (<= a T) :then (<= (* a a) (* T T)))
  :by ((intro h1 h2) (grind *)))
\(tel-theorem nat-mul ((m nat) (x int))
  :prop (implies (<= 1 m) (<= 0 x) :then (<= x (* m x)))
  :by ((intro hm hx) (grind *)))
\(tel-theorem abs-pos ((x int))
  :prop (implies (<= 0 x) :then (= (abs x) x))
  :by ((intro h) (grind abs)))
\(tel-theorem abs-neg ((x int))
  :prop (implies (<= x 0) :then (= (abs x) (- x)))
  :by ((intro h) (grind abs)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

;;; tel-arith-test.el ends here

(ert-deftest tel-arith-min-max-sub-and-omega-fallback ()
  "`omega` falls back to grind with min, max, subtraction and division facts."
  (let ((r (tel-check-program (tel-test-read "
\(defun mix (b tint p) (/ (+ (* b (- 100 p)) (* tint p)) 100))
\(tel-declare mix ((b nat) (tint nat) (p nat)) :returns nat :requires (<= p 100))
\(tel-theorem mix-between ((b nat) (tint nat) (p nat))
  :prop (implies (<= p 100)
                 (and (<= (min b tint) (mix b tint p))
                      (<= (mix b tint p) (max b tint))))
  :by ((intro h) (simp mix) (omega)))
\(tel-theorem min-bounds ((a nat) (b nat))
  :prop (and (<= (min a b) a) (<= (min a b) b)) :by (omega))
\(tel-theorem max-bounds ((a nat) (b nat))
  :prop (and (<= a (max a b)) (<= b (max a b))) :by (omega))
\(tel-theorem sub-bound ((a nat) (b nat))
  :prop (implies (<= b a) (<= (- a b) a)) :by ((intro h) (omega)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))
