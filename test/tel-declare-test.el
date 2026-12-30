;;; tel-declare-test.el --- Declared functions -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defun tel-test-definition (text)
  "Return the Lean definition for the last function declared in TEXT."
  (let ((p (tel-test-read text)))
    (if (tel-program-errors p) (error "%s" (cdar (tel-program-errors p)))
      (tel-item-head (car (last (tel-program-items p)))))))

(ert-deftest tel-declare-definition ()
  (should (equal (tel-test-definition "(defun my-sum-to (n)
  \"Doc.\" (declare (pure t))
  (if (= n 0) 0 (+ n (my-sum-to (- n 1)))))
(tel-declare my-sum-to ((n nat)) nat :termination-by n)")
                 "def my_sum_to (n : Nat) : Nat :=
  if n = 0 then 0 else n + my_sum_to (n - 1)"))
  (should (equal (tel-test-definition "(defun f (a b) (and (> a 0) b))
(tel-declare f ((a int) (b bool)) bool)")
                 "def f (a : Int) (b : Bool) : Bool :=
  decide (a > 0 ∧ b = true)"))
  (should (equal (tel-test-definition "(defun f (xs) (when (> (length xs) 2) (cdr xs)))
(tel-declare f ((xs (list nat))) (list nat))")
                 "def f (xs : List Nat) : List Nat :=
  if xs.length > 2 then xs.tail else []")))

(ert-deftest tel-declare-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(tel-declare f () nat)" "no defun of f")
         ("(defun f () 1) (defun f () 2) (tel-declare f () nat)" "more than once")
         ("(defun f () 1) (defalias 'f #'g) (tel-declare f () nat)" "more than once")
         ("(defun f (x) x) (tel-declare f ((y nat)) nat)" "arguments differ")
         ("(defun f (x &optional y) x) (tel-declare f ((x nat)) nat)" "arguments differ")
         ("(defun f (x) (message \"\") x) (tel-declare f ((x nat)) nat)" "single expression")
         ("(defvar g 0) (defun f (x) (setq g 1) x) (tel-declare f ((x nat)) nat)" "g is not a local variable")
         ("(defun f (x) (forall ((y nat)) x)) (tel-declare f ((x bool)) bool)" "only be used in a statement")
         ("(defun f (x) (lean \"x\")) (tel-declare f ((x nat)) nat)" "in a statement or a proof")
         ("(defun f (x) (and x 1)) (tel-declare f ((x bool)) bool)" "but bool is needed")
         ("(defun f (x) (- x)) (tel-declare f ((x nat)) nat)" "int, but nat")
         ("(defun f (x) (g x)) (defun g (x) x) (tel-declare f ((x nat)) nat)" "g needs a tel-declare")
         ("(defun f (x) x) (tel-declare f ((x nat)) nat :termination-by x)" "not recursive")
         ("(defun f (x) x) (tel-declare f ((x nat)) nat :foo x)" "unexpected :foo")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p message (nth 2 (car errors)))))))

(ert-deftest tel-declare-agrees-with-ftype ()
  "Matching and refining ftype declarations are accepted."
  (dolist (text
      '("(defun f (x) (declare (ftype (function (natnum) natnum))) x)
\(tel-declare f ((x nat)) nat)"
         "(defun f (x)
  \"Doc.\"
  (declare (pure t) (ftype (function (integer) integer)))
  (/ x 2))
(tel-declare f ((x int)) int)"
         "(defun f (x) (declare (ftype (function ((integer 1 *)) natnum))) x)
(tel-declare f ((x nat)) nat :requires (> x 0))"
         "(defun f (x) (declare (ftype (function (natnum) (member -1 1)))) 1)
(tel-declare f ((x nat)) int)"
         "(defun f (xs) (declare (ftype (function (list) natnum))) (length xs))
(tel-declare f ((xs (list nat))) nat)"
         "(defun f (x)
  (declare (ftype (function ((or null natnum)) (or null natnum))))
  x)
(tel-declare f ((x (or null nat))) (or null nat))"
         "(tel-type panel-role (or eshell :other))
(defun f (role)
  (declare (ftype (function (symbol) symbol)))
  role)
(tel-declare f ((role panel-role)) panel-role)"
         "(defun ap (f x)
  (declare (ftype (function ((function (natnum) natnum) natnum) natnum)))
  (funcall f x))
(tel-declare ap ((f (function (nat) nat)) (x nat)) nat)"))
    (should (equal (tel-test-errors text) nil))))

(ert-deftest tel-declare-ftype-rejections ()
  "An inline ftype must agree with the tel-declare prototype."
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (x) (declare (ftype (function (string) natnum))) x)
(tel-declare f ((x nat)) nat)"
          "disagree on argument 1 of f: ftype says string, tel-declare says nat")
         ("(defun f (x) (declare (ftype (function (natnum) string))) x)
(tel-declare f ((x nat)) nat)"
          "disagree on the return type of f: ftype says string, tel-declare says nat")
         ("(defun f (x) (declare (ftype (function (natnum natnum) natnum))) x)
(tel-declare f ((x nat)) nat)"
          "ftype of f takes 2 arguments, but tel-declare gives 1")
         ("(defun f (x) (declare (ftype (function (integer) integer))) x)
(tel-declare f ((x nat)) nat)"
          "disagree on argument 1 of f: ftype says integer, tel-declare says nat")
         ("(defun f (x) (declare (ftype (function (natnum) boolean))) x)
(tel-declare f ((x nat)) nat)"
          "disagree on the return type of f: ftype says boolean, tel-declare says nat")
         ("(tel-type panel-role (or eshell :other))
(defun f (role)
  (declare (ftype (function (list) boolean)))
  t)
(tel-declare f ((role panel-role)) bool)"
          "disagree on argument 1 of f: ftype says list, tel-declare says panel-role")
         ("(defun ap (f x)
  (declare (ftype (function ((function (string) natnum) natnum) natnum)))
  (funcall f x))
(tel-declare ap ((f (function (nat) nat)) (x nat)) nat)"
          "disagree on argument 1 of ap")
         ("(defun f (x) (declare (ftype (function (nonsense) natnum))) x)
(tel-declare f ((x nat)) nat)"
          "unknown Emacs type: nonsense")
         ("(defun f (x y) (declare (ftype (function (&optional natnum) natnum))) x)
(tel-declare f ((x nat) (y nat)) nat)"
          "optional and rest arguments are not supported")
         ("(defun f (x) (declare (ftype natnum)) x)
(tel-declare f ((x nat)) nat)"
          "ftype must give a function type")
         ("(defun f (x) (declare (ftype (function (natnum) natnum) other)) x)
(tel-declare f ((x nat)) nat)"
          "ftype declaration names other, not f")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p message (nth 2 (car errors)))))))

(ert-deftest tel-declare-ftype-checks-named-let-functions ()
  "An ftype is found on the original defun, before loop rewriting."
  (let ((errors (tel-test-errors "\
\(defun f (n)
  (declare (ftype (function (string) natnum)))
  (named-let next ((d 2))
    (if (>= d n) n (next (+ d 1)))))
\(tel-declare f ((n nat)) nat
  :loops ((next ((d nat)) nat :requires (> d 0)
                :termination-by (max 0 (- n d)))))")))
    (should errors)
    (should (string-match-p "ftype says string, tel-declare says nat"
                            (nth 2 (car errors))))))

(ert-deftest tel-declare-requires-at-calls ()
  "The caller must establish the precondition, without variable capture."
  (let* ((p (tel-test-read "(defun f (a b) (/ a b))
(tel-declare f ((a int) (b int)) int :requires (/= b 0))
(defun g (b a) (if (> a 0) (f b (+ a b a)) 0))
(tel-declare g ((b nat) (a nat)) int)"))
         (g (nth 1 (tel-program-items p))))
    (should (equal (tel-side-statement (car (last (tel-item-sides g))))
                   "∀ (b : Nat) (a : Nat), a > 0 → ((a : Int) + (b : Int) + (a : Int)) ≠ 0"))))

(ert-deftest tel-declare-example ()
  (let ((r (tel-check-file (expand-file-name "examples/sum.el" tel-root))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-declare-failed-side-condition ()
  (let* ((r (tel-check-program (tel-test-read "(defun f (n) (- n 1))
(tel-declare f ((n nat)) nat)
(tel-theorem th () :prop t :by-lean \"trivial\")")))
         (d (car (plist-get r :diagnostics))))
    (should (equal (plist-get r :exit) 1))
    (should (equal (tel-test-status r) '(("th" . "proved"))))
    (should (equal (list (plist-get d :line) (plist-get d :column)) '(1 14)))
    (should (equal (plist-get d :message) "cannot show that (- n 1) is not negative"))))

(ert-deftest tel-declare-own-names-and-division ()
  "Names that Lean uses itself are free, and dividing makes smaller."
  (let ((r (tel-check-program (tel-test-read "\
\(defun insert (x xs) (cons x xs)) (tel-declare insert ((x nat) (xs (list nat))) (list nat))
\(defun id (a b) (if (= b 0) a (id b (% a b))))
\(tel-declare id ((a nat) (b nat)) nat :termination-by b)
\(defun digits (b n) (if (or (= n 0) (<= b 1)) nil (cons (% n b) (digits b (/ n b)))))
\(tel-declare digits ((b nat) (n nat)) (list nat) :requires (> b 1) :termination-by n)
\(tel-theorem a ((x nat)) :prop (equal (insert x nil) (list x)) :by (unfold insert))
\(tel-theorem b ((x nat)) :prop (divides x (id x 0)) :by (simp (id x 0)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

;;; tel-declare-test.el ends here
