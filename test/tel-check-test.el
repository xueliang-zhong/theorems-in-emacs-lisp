;;; tel-check-test.el --- Checking with Lean -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-check-examples-basics ()
  (let ((r (tel-check-file (expand-file-name "examples/basics.el" tel-root))))
    (should (equal (plist-get r :exit) 0))
    (should (equal (mapcar #'cdr (tel-test-status r)) '("proved" "proved" "proved" "proved")))))

(ert-deftest tel-check-mixed ()
  "One broken theorem does not hide the state of the others."
  (let ((r (tel-check-program (tel-test-read "\
\(tel-theorem ok ((n nat)) :prop (<= 0 n) :by-lean \"omega\")
\(tel-theorem broken ((n nat))
  :prop (= n (+ n 1))
  :by-lean \"induction n with
       | zero => skip
       | succ n ih => omega\")
\(tel-theorem todo ((p prop)) :prop (implies p p))
\(tel-theorem by-sorry () :prop (= 1 2) :by-lean \"sorry\")
\(tel-theorem native () :prop (= (* 32 32) 1024) :by-lean \"native_decide\")
\(tel-theorem side ((n nat)) :prop (= (- n 1) (- n 1)) :by-lean \"rfl\")
\(tel-theorem uses-todo () :prop (implies t t) :by-lean \"exact todo True\")"))))
    (should (equal (plist-get r :exit) 1))
    (should (equal (tel-test-status r)
                   '(("ok" . "proved") ("broken" . "failed") ("todo" . "incomplete")
                     ("by-sorry" . "incomplete") ("native" . "failed")
                     ("side" . "failed") ("uses-todo" . "incomplete"))))
    (let ((d (cl-find "broken" (plist-get r :diagnostics) :test #'equal
                      :key (lambda (d) (plist-get d :name)))))
      ;; The failing tactic, not just the theorem.
      (should (= (plist-get d :line) 5))
      (should (= (plist-get d :column) 15))
      (should (string-prefix-p "unsolved goals" (plist-get d :message))))))

(ert-deftest tel-check-proof-cannot-cheat ()
  "Proof text that escapes the theorem or skips the kernel is caught."
  (let ((r (tel-check-program (tel-test-read "\
\(tel-theorem a () :prop t :by-lean \"trivial
local macro_rules | `($x = $y) => `(True)\")
\(tel-theorem b () :prop (= 1 2) :by-lean \"trivial\")"))))
    (should (equal (plist-get r :exit) 1))
    (should (string-match-p "changes the meaning"
                            (plist-get (car (plist-get r :diagnostics)) :message))))
  (let ((r (tel-check-program (tel-test-read "\
\(tel-theorem a () :prop t :by-lean \"trivial
axiom bad : 1 = 2\")
\(tel-theorem b () :prop (= 1 2) :by-lean \"exact bad\")"))))
    (should (equal (tel-test-status r) '(("a" . "proved") ("b" . "failed"))))
    (should (string-match-p "not allowed: bad"
                            (plist-get (car (plist-get r :diagnostics)) :message)))))

(ert-deftest tel-check-statement-error ()
  (let ((r (tel-check-program (tel-test-read
                               "(tel-theorem a () :prop (lean \"nope\") :by-lean \"trivial\")"))))
    (should (equal (plist-get r :exit) 1))
    (should (equal (tel-test-status r) '(("a" . "failed"))))))

(ert-deftest tel-check-untranslatable ()
  (should (equal (plist-get (tel-check-program (tel-test-read "(tel-theorem a () :prop (frob))"))
                            :exit)
                 2)))

(ert-deftest tel-check-json ()
  (let* ((r (tel-check-program (tel-test-read "(tel-theorem a () :prop (frob))")))
         (parsed (json-parse-string (tel-json (list r)) :object-type 'alist))
         (file (aref (alist-get 'files parsed) 0)))
    (should (equal (alist-get 'exit file) 2))
    (should (equal (alist-get 'line (aref (alist-get 'diagnostics file) 0)) 1))))

;;; tel-check-test.el ends here

(ert-deftest tel-check-grind-hint ()
  "A failed grind with many cases suggests splitting the goal."
  (let ((text (concat "`grind` failed\n"
                      "case grind.1\ncase grind.2\ncase grind.3\ncase grind.4")))
    (should (string-match-p "grind explored 4 cases"
                            (tel--grind-hint text))))
  (should-not (tel--grind-hint "`grind` failed\ncase grind.1")))
