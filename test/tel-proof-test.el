;;; tel-proof-test.el --- Proofs as s-expressions -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defconst tel-test-prelude "\
\(defun my-half (a) (/ a 2)) (tel-declare my-half ((a int)) :returns int)
\(defun my-len (xs) (if (null xs) 0 (+ 1 (my-len (cdr xs)))))
\(tel-declare my-len ((xs (list nat))) :returns nat :termination-by (length xs))
\(tel-theorem half-pos ((a int)) :prop (implies (>= a 0) (>= (my-half a) 0)))
"
  "Declarations for the proofs below; five lines.")

(defun tel-test-proof (args proof)
  "Return the Lean lines for PROOF of a theorem over ARGS, both given as text.
On failure return the error as a string."
  (let ((p (tel-test-read (format "%s(tel-theorem th %s :prop t :by %s)"
                                  tel-test-prelude args proof))))
    (if (tel-program-errors p) (cdar (tel-program-errors p))
      (mapcar (lambda (l) (substring (car l) 2))
              (tel-item-proof (car (last (tel-program-items p))))))))

(ert-deftest tel-proof-tactics ()
  (pcase-dolist
      (`(,proof . ,lines)
       '(("(rfl)" "rfl")
         ("((intro h _) (exact h))" "intro h _" "exact h")
         ("((intro (m nat) h) (exists (+ m 1)))" "intro m h" "refine ⟨m + 1, ?_⟩")
         ("(simp)" "simp")
         ("((intro h-1) (simp my-half (<- h-1) (lean \"Nat.add_comm\") :at h-1))"
          "intro h_1" "simp [my_half, ← h_1, Nat.add_comm] at h_1")
         ("((intro h k) (rw h :at (k h)) (simp-only h :at *))"
          "intro h k" "rw [h] at k h" "simp only [h] at *")
         ("(grind my-half half-pos)" "grind [my_half, half_pos]")
         ("(unfold my-half)" "unfold my_half" "try dsimp only")
         ("((intro h) (unfold my-half my-len :at h))"
          "intro h" "unfold my_half my_len at h" "try dsimp only at h")
         ("(rw (my-len nil))" "rw [my_len.eq_def ([] : List Nat)]")
         ("((intro h) (apply (half-pos (+ n 1) h)))"
          "intro h" "apply half_pos ((n : Int) + 1) h")
         ("(have (> (+ n 1) 0) :by (omega))" "have this : n + 1 > 0 := by"
          "  first | omega | grind [Tel.Arith.mul_le_mul_of_le_left, Tel.Arith.mul_le_mul_of_le_right, Tel.Arith.mul_pos, Tel.Arith.int_mul_nonneg, Tel.Arith.int_mul_nonneg_of_nonpos, Tel.Arith.int_mul_pos, Tel.Arith.int_sq_nonneg, Tel.Arith.int_mul_le_mul_of_le_left, Tel.Arith.int_mul_le_mul_of_le_right, Tel.Arith.int_sq_le_sq, Tel.Arith.int_le_nat_mul, Tel.Arith.int_natCast_nonneg, Tel.Arith.int_natCast_one, Tel.Arith.int_natCast_le, Tel.Arith.mul_add, Tel.Arith.add_mul, Tel.Arith.mul_sub_left_distrib, Tel.Arith.mul_div_left, Tel.Arith.mul_div_right, Tel.Arith.div_lt, Tel.Arith.div_le, Tel.Arith.div_mul_le, Tel.Arith.div_lt_of_lt_mul, Tel.Arith.le_div_iff_mul_le, Tel.Arith.div_le_of_le_mul, Tel.Arith.div_le_of_le_mul_comm, Tel.Arith.min_le_left, Tel.Arith.min_le_right, Tel.Arith.le_min, Tel.Arith.min_eq_left, Tel.Arith.min_eq_right, Tel.Arith.le_max_left, Tel.Arith.le_max_right, Tel.Arith.max_le, Tel.Arith.sub_le, Tel.Arith.sub_add_cancel, Tel.Arith.le_sub_iff_add_le, Tel.Arith.sub_eq_zero_of_le] | omega")
         ("((have p (= n n) :by ((simp) (rfl))) (exact p))"
          "have p : n = n := by" "  simp" "  rfl" "exact p")
         ("(induction n (zero (simp)) ((succ m ih) (rw ih) (rfl)))"
          "induction n with" "| zero =>" "  simp" "| succ m ih =>" "  rw [ih]" "  rfl")
         ("(induction xs :generalizing (n) (nil (rfl)) ((cons x xs ih) (exists x)))"
          "induction xs generalizing n with" "| nil =>" "  rfl" "| cons x xs ih =>"
          "  refine ⟨x, ?_⟩")
         ("(cases b (t (rfl)) (nil (rfl)))"
          "cases b with" "| true =>" "  rfl" "| false =>" "  rfl")
         ("((intro h) (cases h ((inl p) (exact p)) ((inr q) (exact q))))"
          "intro h" "cases h with" "| inl p =>" "  exact p" "| inr q =>" "  exact q")
         ("((constructor) (goal (rfl)) (all-goals (simp) (rfl)))"
          "constructor" "·" "  rfl" "all_goals" "  simp" "  rfl")
         ("(split (h (exact h)) ((h k) (rfl)))"
          "split" "next h =>" "  exact h" "next h k =>" "  rfl")
         ("(by-cases h (= n 0) (nil (rfl)) (t (subst h) (rfl)))"
          "by_cases h : n = 0" "·" "  subst h" "  rfl" "·" "  rfl")
         ("(cases (my-len xs) :as h (zero (exact h)) ((succ m) (rfl)))"
          "cases h : my_len xs with" "| zero =>" "  exact h" "| succ m =>" "  rfl")
         ("((intro h) (obtain ((m nat) (p q)) h) (exists m) (have r :from (q n)) (exact r))"
          "intro h" "obtain ⟨m, ⟨p, q⟩⟩ := h" "refine ⟨m, ?_⟩" "have r := q n" "exact r")
         ("((funext (x nat)) (congr) (show (= x n)))" "funext x" "congr" "show x = n")
         ("((intro h) (revert h n) (simpa my-half :using (half-pos n)) (simp-all my-half))"
          "intro h" "revert h n" "simpa [my_half] using half_pos (n : Int)" "simp_all [my_half]")
         ("(fun-induction (my-len xs))" "fun_induction my_len xs")
         ("(fun-induction (my-len xs) ((xs e) (rfl)) ((xs e ih) (exact ih)))"
          "fun_induction my_len xs with" "| case1 xs_1 e =>" "  rfl" "| case2 xs_1 e ih =>" "  exact ih")
         ("(lean \"intro h\n          exact h\")" "intro h" "exact h")
         ("((have (id (m nat)) (= m m) :by (rfl)) (exact (id n)))"
          "have id : ∀ (m : Nat), m = m := by" "  intro m" "  rfl" "exact id n")
         ("((have (add0 (m nat)) (= (+ m 0) m) :by (induction m (zero (rfl)) ((succ k ih) (simp) (rw ih)))) (exact (add0 n)))"
          "have add0 : ∀ (m : Nat), m + 0 = m := by" "  intro m"
          "  induction m with" "  | zero =>" "    rfl" "  | succ k ih =>"
          "    simp" "    rw [ih]" "exact add0 n")
         ("((intro h) (if-true h))" "intro h" "rw [if_pos h]")
         ("((intro h) (if-false h))" "intro h" "rw [if_neg h]")
         ("((intro h) (inject h))" "intro h" "injection h")
         ("((intro h) (inject h with e f))" "intro h" "injection h with e f")
         ("(change (= n n))" "change n = n")
         ("((intro h) (rw (if-pos h)))" "intro h" "rw [(if_pos h)]")
         ("(exact (apply-fact Nat.add_comm n n))" "exact Nat.add_comm n n")
         ("(exact (use-lean Nat.le_refl n))" "exact Nat.le_refl n")
         ("(norm my-half)" "simp only [my_half]")
         ("(norm)" "simp only")
         ("(no-unfold my-len)" "simp [- my_len]")
         ("((intro h) (no-unfold List.append my-half :at h))"
          "intro h" "simp [- List.append, - my_half] at h")
         ("((intro h) (rw h :after (norm my-half)))"
          "intro h" "simp only [my_half]" "rw [h]")
         ("(rw (literal-length \"abc\"))"
          "rw [show String.length \"abc\" = 3 from by decide]")
         ("(exact (literal-length \"abc\"))"
          "exact show String.length \"abc\" = 3 from by decide")))
    (should (equal (cons proof (tel-test-proof
                                "((n nat) (xs (list nat)) (b bool))" proof))
                   (cons proof lines)))))

(ert-deftest tel-proof-rejections ()
  (pcase-dolist
      (`(,proof ,message)
       '(("\"rfl\"" "goes in :by-lean")
         ("(frob)" "frob is not a known tactic")
         ("(omega 1)" "malformed tactic")
         ("()" "expected a tactic")
         ("omega" "expected a tactic")
         ("(simp my-hlaf)" "my-hlaf is not a declared function")
         ("(simp [my-half])" "no square brackets; write my-half")
         ("(rw)" "rw needs a fact")
         ("(rw :at h)" "rw needs a fact")
         ("(simp :at h my-half)" "")
         ("(simp n)" "a variable, not a fact")
         ("(simp th)" "not a declared function, an earlier theorem")
         ("(simp :at h)" "h is not a hypothesis")
         ("(grind :at h)" "unexpected :at")
         ("(unfold half-pos)" "not a declared function")
         ("(rw (my-len 1))" "is needed")
         ("(have p (= n n))" "expected (have")
         ("(induction n)" "needs its cases")
         ("(by-cases h (= n 0) (t (rfl)))" "expected (by-cases")
         ("(split (rfl))" "expected (NAMES TACTIC...)")
         ("(subst h)" "h is not known here")
         ("(cases (my-half -1) ((succ m) (rfl)))" "no cases are known for the type int")
         ("(have h (= n n) :by (rfl) :from h)" "expected (have")
         ("(fun-induction (half-pos n))" "not a declared function")
         ("(loop-induction (my-len xs) :invariant (lambda (xs) t) ((xs e) (rfl)))"
          "")
         ("(loop-induction (my-len xs) :invariant (lambda (xs n) t) ((xs e) (rfl)))"
          "the invariant takes 2 parameters")
         ("(loop-induction (my-len xs))" "expected (loop-induction")
         ("(exact (apply-fact \"bad name\" n))" "not a Lean name")
         ("(no-unfold)" "no-unfold needs a function")
         ("(norm [] )" "no square brackets")
         ("(induction n (nil (rfl)))" "expected zero or succ")
         ("(induction n ((succ a b c) (rfl)))" "too many names")
         ("(cases b ((t x y) (rfl)))" "too many names")
         ("(induction m (zero (rfl)))" "m is not a variable")
         ;; The variable is gone inside its own cases.
         ("(induction n ((succ m) (exists n)) (zero (rfl)))" "unknown variable: n")))
    (let ((result (tel-test-proof "((n nat) (b bool))" proof)))
      (should (stringp result))
      (should (string-match-p (regexp-quote message) result)))))

(ert-deftest tel-proof-options ()
  (pcase-dolist
      (`(,options ,message)
       '(("(= 1 1)" "expected (tel-theorem")
         (":by (rfl) :by-lean \"rfl\"" "the statement is missing")
         (":prop t :by (rfl) :by-lean \"rfl\"" "not both")
         (":prop t :by-lean (rfl)" "needs a string")
         (":prop t :by-lean \" \"" "no Lean text")
         (":prop t :prop t" "exactly one")))
    (let ((errors (tel-test-errors (format "(tel-theorem a () %s)" options))))
      (should errors)
      (should (string-match-p message (nth 2 (car errors)))))))

(ert-deftest tel-proof-error-positions ()
  "A misspelt name is found without Lean; a failing tactic has its own line."
  (should (equal (seq-take (car (tel-test-errors "(tel-theorem a ((n nat))
  :prop (= n n)
  :by ((intro h)
       (simp oops)))")) 2)
                 '(4 14)))
  (let* ((r (tel-check-program (tel-test-read "(tel-theorem a ((n nat))
  :prop (= n n)
  :by (induction n
        (zero (rfl))
        ((succ m ih)
         (omega)
         (rfl))))")))
         (d (car (plist-get r :diagnostics))))
    (should (equal (list (plist-get d :line) (plist-get d :column)) '(7 10)))))

(ert-deftest tel-proof-simp-hint ()
  "Endless unfolding is explained in Lisp terms."
  (let* ((r (tel-check-program (tel-test-read
                                (concat tel-test-prelude "\
\(tel-theorem loop ((xs (list nat)))
  :prop (= (my-len xs) (my-len (append xs nil nil)))
  :by (simp-only my-len))"))))
         (d (cl-find "loop" (plist-get r :diagnostics) :test #'equal
                     :key (lambda (d) (plist-get d :name)))))
    (should (string-prefix-p "simp can unfold the recursive my-len without end"
                             (plist-get d :message)))))

(ert-deftest tel-proof-hole ()
  "A hole shows the goal there, and the theorem is incomplete."
  (let* ((r (tel-check-program (tel-test-read "(tel-theorem a ((n nat) (m nat))
  :prop (implies (< n m) (<= (+ n 1) m))
  :by ((intro h) (hole)))")))
         (notes (cl-remove "note" (plist-get r :diagnostics) :key (lambda (d) (plist-get d :severity))
                           :test-not #'equal)))
    (should (equal (plist-get r :exit) 1))
    (should (equal (tel-test-status r) '(("a" . "incomplete"))))
    (should (= (length notes) 1))
    (should (equal (plist-get (car notes) :line) 3))
    (should (string-match-p "h : n < m\n⊢ n \\+ 1 ≤ m" (plist-get (car notes) :message)))))


(ert-deftest tel-proof-local-bindings-and-unfold-calls ()
  "Proof-local let/abbrev bind terms and unfold-calls batches recursive calls."
  (let* ((r (tel-check-program
             (tel-test-read "
\(defun my-add (n m) (if (= n 0) m (+ 1 (my-add (- n 1) m))))
\(tel-declare my-add ((n nat) (m nat)) :returns nat :termination-by n)
\(tel-theorem local-let ((n nat))
  :prop (= (+ n 1) (+ 1 n))
  :by ((let ((m (+ n 1)))
         (abbrev k m)
         (have h (= k (+ 1 n)) :by (omega))
         (exact h))))
\(tel-theorem unfold-calls-test ((n nat))
  :prop (= (my-add (+ n 1) 0) (+ 1 (my-add n 0)))
  :by ((unfold-calls (my-add (+ n 1) 0))))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-proof-by-sequence-sugar ()
  "Several tactics may follow :by directly, and one tactic still works."
  (let ((r (tel-check-program
            (tel-test-read "(tel-theorem seq ((n nat))
  :prop (= n n)
  :by (induction n (zero (rfl)) ((succ m ih) (rfl))))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0)))
  (should (equal (tel-test-proof "((n nat))" "(change (= n n)) (rfl)")
                 '("change n = n" "rfl"))))

(ert-deftest tel-proof-obtain-from ()
  "Both (obtain PATTERN :from FACT) and the old form translate alike."
  (let* ((text "(tel-theorem obt ((p prop) (q prop))
  :prop (implies (and p q) :then (and q p))
  :by ((intro h) (obtain (hp hq) :from h)
       (constructor) (exact hq) (exact hp)))")
         (p (tel-test-read text))
         (r (tel-check-program p)))
    (should (equal (tel-program-errors p) nil))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0)))
  (let ((proof (tel-test-proof "((p prop) (q prop))"
                              "((intro h) (obtain (hp hq) :from h) (exact hq))")))
    (should (equal proof '("intro h" "obtain ⟨hp, hq⟩ := h" "exact hq")))))

(ert-deftest tel-proof-lint-warnings ()
  "Duplicate and unreferenced haves are warnings, not errors."
  (let* ((r (tel-check-program
             (tel-test-read "(tel-theorem lint ((n nat))
  :prop (= n n)
  :by ((have a (= n n) :by (rfl))
       (have b (= n n) :by (rfl))
       (have unused (= n n) :by (rfl))
       (rfl)))")))
         (warnings (cl-remove-if-not (lambda (d) (equal (plist-get d :severity) "warning"))
                                     (plist-get r :diagnostics))))
    (should (equal (plist-get r :exit) 0))
    (should (>= (length warnings) 3))
    (should (cl-some (lambda (d) (string-match-p "duplicate have" (plist-get d :message)))
                     warnings))
    (should (cl-some (lambda (d) (string-match-p "never used by name" (plist-get d :message)))
                     warnings))))

(ert-deftest tel-proof-local-theorem-with-parameters ()
  "A parameterized `have` is a local theorem, with its parameters in scope
for the proof and usable with arguments afterwards."
  (let ((r (tel-check-program
            (tel-test-read "(tel-theorem local-induction ((n nat))
  :prop (= (+ n 1) (+ 1 n))
  :by ((have (assoc-add (m nat)) (= (+ m 1) (+ 1 m))
          :by ((induction m (zero (rfl)) ((succ k ih) (rw ih) (omega)))))
       (exact (assoc-add n))))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-proof-branch-and-lean-fact-tactics ()
  "Branch selectors, `change`, injection and Lean fact applications work."
  (let ((r (tel-check-program
            (tel-test-read "
\(tel-theorem if-t ((n nat)) :prop (implies (> n 0) (= (if (> n 0) 1 2) 1))
  :by ((intro h) (if-true h)))
\(tel-theorem if-f ((n nat)) :prop (implies (not (> n 0)) (= (if (> n 0) 1 2) 2))
  :by ((intro h) (if-false h)))
\(tel-theorem chg ((n nat)) :prop (= (+ n 0) n)
  :by ((change (= n n)) (rfl)))
\(tel-theorem inj ((n nat) (m nat)) :prop (implies (equal (+ n 1) (+ m 1)) (= n m))
  :by ((intro h) (inject h)))
\(tel-theorem comm ((n nat) (m nat)) :prop (= (+ n m) (+ m n))
  :by (exact (apply-fact Nat.add_comm n m)))
\(tel-theorem reflexive ((n nat)) :prop (<= n n)
  :by (exact (use-lean Nat.le_refl n)))
\(tel-theorem if-fact ((n nat)) :prop (implies (> n 0) (= (if (> n 0) 1 2) 1))
  :by ((intro h) (rw (if-pos h))))
\(tel-theorem app-fact ((xs (list nat)) (ys (list nat)))
  :prop (= (length (append xs ys)) (+ (length xs) (length ys)))
  :by (exact (apply-fact List.length_append)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-proof-normalization-and-literal-length ()
  "`norm`, `no-unfold`, `rw :after` and literal length helpers work in Lean."
  (let ((r (tel-check-program
            (tel-test-read "
\(tel-theorem lit ((n nat))
  :prop (= (+ (literal-length \"abc\") n) (+ 3 n))
  :by ((rw (literal-length \"abc\"))))
\(tel-theorem lit-simp ((n nat))
  :prop (= (+ (literal-length \"abc\") n) (+ 3 n))
  :by ((norm (literal-length \"abc\"))))
\(tel-theorem norm-at ((xs (list nat)) (ys (list nat)))
  :prop (implies (= (length xs) (length ys))
                (= (length (append xs ys)) (+ (length xs) (length xs))))
  :by ((intro h) (norm h) (rw (apply-fact List.length_append)) (omega)))
\(tel-theorem no-unfold-test ((xs (list nat)))
  :prop (= (length (append xs nil)) (length xs))
  :by ((no-unfold List.append)))
\(tel-theorem with-after ((n nat))
  :prop (= (+ n 0) n)
  :by ((rw (apply-fact Nat.add_zero n) :after (change (= (+ n 0) n)))))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-proof-lean-fact-errors-map-to-source ()
  "An arity or type error from a Lean fact is reported at its .el form."
  (let* ((r (tel-check-program
             (tel-test-read "(tel-theorem bad ((n nat)) :prop (= (+ n n) (+ n n))
  :by ((exact (apply-fact Nat.add_comm n))))")))
         (d (car (plist-get r :diagnostics))))
    (should (equal (plist-get r :exit) 1))
    (should (= (plist-get d :line) 2))
    (should (<= 8 (plist-get d :column)))
    (should (string-match-p "Nat.add_comm" (plist-get d :message)))))
