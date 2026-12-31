;;; tel-tactics-test.el --- Tactics at work in Lean -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-proof-new-tactics-in-lean ()
  "The tactics that name what a step introduces work as described."
  (let ((r (tel-check-program (tel-test-read "\
\(defun clip (n m) (if (< n m) n m)) (tel-declare clip ((n nat) (m nat)) :returns nat)
\(defun down (n) (if (= n 0) 0 (down (- n 1))))
\(tel-declare down ((n nat)) :returns nat :termination-by n)
\(tel-theorem named-split ((n nat) (m nat)) :prop (<= (clip n m) m)
  :by ((unfold clip) (split (small (omega)) (large (exact (lean \"Nat.le_refl _\"))))))
\(tel-theorem on-prop ((n nat) (m nat)) :prop (or (= (clip n m) n) (= (clip n m) m))
  :by (by-cases h (< n m) (t (left) (simp clip h)) (nil (right) (simp clip h))))
\(tel-theorem on-term ((n nat)) :prop (or (= (clip n 5) 0) (> (clip n 5) 0))
  :by (cases (clip n 5) :as h (zero (left) (rfl)) ((succ k) (right) (omega))))
\(tel-theorem apart ((n nat)) :prop (implies (exists ((k nat)) (and (= n (* 2 k)) (> k 3))) (> n 6))
  :by ((intro h) (obtain ((k nat) (double big)) h) (omega)))
\(tel-theorem down-zero ((n nat)) :prop (= (down n) 0)
  :by ((fun-induction (down n)) (all-goals (simp-all))))
\(tel-theorem uses ((n nat)) :prop (= (+ 1 (down n)) 1)
  :by ((have z :from (down-zero n)) (simpa :using z)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-proof-division ()
  "Lisp division needs no Lean names, whatever the signs."
  (let ((r (tel-check-program (tel-test-read "\
\(tel-theorem a ((x int)) :prop (implies (< x -1) (< (/ x 2) 0)) :by ((intro h) (omega)))
\(tel-theorem b ((x int)) :prop (= (+ (* 3 (/ x 3)) (% x 3)) x) :by (omega))
\(tel-theorem c ((x int)) :prop (and (<= 0 (mod x 5)) (< (mod x 5) 5)) :by (omega))
\(tel-theorem d ((x int)) :prop (implies (< x 0) (and (<= (% x -3) 0) (<= (mod x -5) 0) (>= (/ x -2) 0)))
  :by (omega))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

;;; tel-tactics-test.el ends here


(ert-deftest tel-proof-either-statement-spelling ()
  "Both `(implies p q)` and `(implies p :then q)`, and `∀`/`∃` aliases, work."
  (let ((r (tel-check-program (tel-test-read "
\(tel-theorem plain ((p prop) (q prop)) :prop (implies p (implies q p))
  :by ((intro hp hq) (exact hp)))
\(tel-theorem marked ((p prop) (q prop)) :prop (implies p :then (implies q p))
  :by ((intro hp hq) (exact hp)))
\(tel-theorem all-prop () :prop (∀ ((q prop)) (implies q q))
  :by ((intro q hq) (exact hq)))
\(tel-theorem some-nat ((n nat)) :prop (∃ ((m nat)) (< n m))
  :by ((exists (+ n 1)) (omega)))
\(tel-theorem mixed ((n nat))
  :prop (∃ ((m nat)) (∀ ((k nat)) (<= k (+ k m))))
  :by ((exists 0) (intro k) (omega)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))
