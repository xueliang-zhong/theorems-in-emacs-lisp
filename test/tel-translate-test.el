;;; tel-translate-test.el --- Surface translation -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-names ()
  (should (equal (tel-lean-name 'my-sum-to) "my_sum_to"))
  (should (equal (tel-lean-name 'foo/bar?) "«foo/bar?»"))
  (should (equal (tel-lean-name 'end) "«end»"))
  (should (equal (tel-lean-name '1+x) "«1+x»"))
  (should-error (tel-lean-name (intern "a»b")) :type 'tel-untranslatable))

(ert-deftest tel-name-collision ()
  (should (string-match-p
           "already used"
           (nth 2 (car (tel-test-errors "(tel-theorem a-b () :prop t :by-lean \"trivial\")
(tel-theorem a_b () :prop t :by-lean \"trivial\")"))))))

(ert-deftest tel-statements ()
  (pcase-dolist
      (`(,args ,form ,lean)
       '(("((n nat))" "(= (* 2 (+ n 1)) (+ n n 2))" "2 * (n + 1) = n + n + 2")
         ("((n nat) (i int))" "(= n i)" "(n : Int) = i")
         ("((n nat) (i int))" "(= (- n 1) i)" "(n : Int) - 1 = i")
         ("((a int) (b int))" "(= (- a (- b 1)) 0)" "a - (b - 1) = 0")
         ("((a int))" "(= (/ a 2) (% a 2) (mod a -2))"
          "Int.tdiv a 2 = Int.tmod a 2 ∧ Int.tmod a 2 = Int.fmod a (-2)")
         ("((a int) (n nat))" "(implies (> n 0) (= (mod a n) (mod a 3)))" "n > 0 → a % (n : Int) = a % 3")
         ("((xs (list nat)) (ys (list int)))" "(equal xs ys)" "xs.map (fun e => (e : Int)) = ys")
         ("((a nat) (b nat))" "(= (max 0 (- a b 1)) (+ b 1))" "a - b - 1 = b + 1")
         ("((a nat) (b int))" "(implies (divides a 4) (divides a b))" "a ∣ 4 → (a : Int) ∣ b")
         ("()" "(= -1 -1)" "(-1 : Int) = -1")
         ("((xs (list int)))" "(implies xs (consp xs))" "xs ≠ [] → xs ≠ []")
         ("((xs (list int)))" "(equal (append xs nil) xs)" "xs ++ [] = xs")
         ("((xs (list nat)))" "(equal (cons 1 xs) '(1 2))" "1 :: xs = [1, 2]")
         ("()" "(equal '() (cdr '(1)))" "[] = ([1] : List Nat).tail")
         ("((b bool))" "(iff (not b) (equal b nil))" "¬ b = true ↔ b = false")
         ("((p prop) (q prop))" "(implies (and p q) (or q p))" "p ∧ q → q ∨ p")
         ("((p prop) (q prop))" "(implies p q :then (and p q))" "p → q → p ∧ q")
         ("((p prop) (q prop))" "(implies p :then q)" "p → q")
         ("((p prop) (q prop))" "(implies p q)" "p → q")
         ("((p prop))" "(not (implies p nil))" "¬ (p → False)")
         ("()" "(forall ((n nat)) (exists ((m nat)) (< n m)))"
          "∀ (n : Nat), ∃ (m : Nat), n < m")
         ("()" "(∀ ((n nat)) (∃ ((m nat)) (< n m)))"
          "∀ (n : Nat), ∃ (m : Nat), n < m")
         ("()" "(∃ ((n nat)) (∀ ((m nat)) (< n m)))"
          "∃ (n : Nat), ∀ (m : Nat), n < m")
         ("((n nat))" "(let ((n (+ n 1))) (> n 0))" nil)
         ("((n nat))" "(= (let ((n (+ n 1))) n) 0)"
          "(let n_1 : Nat := n + 1; n_1) = 0")
         ("((x nat) (y nat))" "(= (let ((x y) (y x)) (+ x y)) 0)"
          "(let x_1 : Nat := y; let y_1 : Nat := x; x_1 + y_1) = 0")
         ("((max nat))" "(= max (max max 1))" "max_1 = max max_1 1")
         ("((n nat))" "(lean \"n = n\")" "(n = n)")))
    (when lean
      (should (equal (tel-test-statement args form) lean)))))

(ert-deftest tel-side-conditions ()
  (cl-flet ((sides (args form)
              (mapcar #'tel-side-statement
                      (tel-item-sides
                       (car (tel-program-items
                             (tel-test-read (format "(tel-theorem th %s :prop %s)"
                                                    args form))))))))
    (should (equal (sides "((n nat))" "(implies (> n 0) (= (- n 1) 0))")
                   '("∀ (n : Nat), n > 0 → 1 ≤ n")))
    (should (equal (sides "((a int) (b int))" "(or (= b 0) (= (/ a b) 1))")
                   '("∀ (a : Int) (b : Int), ¬ b = 0 → b ≠ 0")))
    (should (equal (sides "((a int))" "(= (/ a 2) 1)") nil))
    (should (equal (sides "((a nat) (b nat))" "(= (max 0 (- a b)) (max (- a b 1) 0))") nil))
    (should (equal (sides "((a int))" "(= (/ a 0) 1)")
                   '("∀ (a : Int), (0 : Int) ≠ 0")))
    (should (equal (sides "((xs (list nat)))" "(implies xs (= (car xs) 0))")
                   '("∀ (xs : List Nat), xs ≠ [] → xs ≠ []")))
    (should (equal (sides "((n nat))" "(= 0 (let ((m (+ n 1))) (- m 1)))")
                   '("∀ (n : Nat), ∀ (m : Nat), m = n + 1 → 1 ≤ m")))))

(ert-deftest tel-rejections ()
  (pcase-dolist
      (`(,args ,form ,message)
       '(("()" "(= x 1)" "unknown variable: x")
         ("((x nat))" "(if x t nil)" "always counts as true")
         ("((x nat))" "(= (setq x 1) 1)" "")
         ("((x nat))" "(= x 1.5)" "")
         ("((x nat))" "(= x \"a\")" "")
         ("((xs (list nat)))" "(eq xs xs)" "use equal")
         ("((x float))" "t" "unknown type: float")
         ("((x (or null bool)))" "t" "nil is already a value of bool")
         ("((x (or null (list nat))))" "t" "nil is already a value")
         ("((case-fold-search bool))" "t" "dynamically scoped")
         ("()" "(equal nil nil)" "cannot tell the type")
         ("((xs (list nat)))" "(equal (member 1 xs) t)" "list tail")
         ("((x nat) (b bool))" "(equal x b)" "but")
         ("((n nat))" "(= (car n) 1)" "")
         ("((p prop) (q prop))" "(implies :then p)" "at least one premise before :then")
         ("((p prop) (q prop))" "(implies p :then p q)" "at least one premise before :then")
         ("((p prop) (q prop))" "(implies p :then)" "at least one premise before :then")
         ("((p prop) (q prop))" "(implies p :so q)" "premises, then :then")))
    (let ((err (should-error (tel-test-statement args form))))
      (should (string-match-p message (error-message-string err))))))

(ert-deftest tel-error-position ()
  (should (equal (tel-test-errors "(foo)\n(tel-theorem th ((n nat))\n  :prop (= n (frob n)))")
                 '((3 14 "frob is not supported"))))
  (should (equal (seq-take (car (tel-test-errors "(foo)\n(bar")) 2) '(2 1))))

(ert-deftest tel-redefined-builtin ()
  (should (string-match-p "redefines"
                          (nth 2 (car (tel-test-errors "(defun take (n l) l)
(tel-theorem th ((l (list nat))) :prop (equal (take 0 l) l))"))))))

(ert-deftest tel-imports-first ()
  (let ((text (car (tel-generate (tel-test-read "(tel-theorem a () :prop t :by-lean \"trivial\")
(tel-lean \"import Std
def x := 1\")")))))
    (should (string-prefix-p "import Std\n" text))
    (should (= 1 (cl-count-if (lambda (l) (string-prefix-p "import" l))
                              (split-string text "\n"))))))

(ert-deftest tel-unknown-form ()
  "A misspelt form is an error, not silence."
  (should (equal (tel-test-errors "(foo)\n  (tel-theorm a () :prop nil)")
                 '((2 3 "tel-theorm is not a tel form; expected tel-declare, tel-theorem, tel-type, tel-relation or tel-lean"))))
  (should (equal (tel-test-errors "(tel-deftheorem a () :prop nil)")
                 '((1 1 "tel-deftheorem is not a tel form; it is now called tel-theorem"))))
  (should-not (tel-test-errors "(defmacro tel-mine (x) x) (tel-mine 1) (telephone) (5) () \"tel-x\" tel-x")))

(ert-deftest tel-constants ()
  "A defconst with a literal value stands for that value."
  (let ((p (tel-test-read "(defconst allowed '(\"a\" \"b\") \"Doc.\")
\(defconst limit 10)
\(defun ok (x n) (and (member x allowed) (< n limit))) (tel-declare ok ((x string) (n nat)) :returns bool)
\(tel-theorem a () :prop (member \"a\" allowed) :by (decide))")))
    (should (equal (tel-program-errors p) nil))
    (should (string-search "decide (x ∈ [\"a\", \"b\"] ∧ n < 10)" (car (tel-generate p)))))
  (should (string-match-p "unknown variable: other"
                          (nth 2 (car (tel-test-errors "(defvar other 1) (tel-theorem a () :prop (= other 1))"))))))

;;; tel-translate-test.el ends here
