;;; tel-cli-test.el --- The command as a user runs it -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-cli)

(defun tel-test-cli (text &rest args)
  "Run bin/tel with ARGS and a file that holds TEXT.
Return (EXIT . OUTPUT), with the file name shown as FILE."
  (let ((file (make-temp-file "tel" nil ".el" text)))
    (unwind-protect
        (with-temp-buffer
          (let ((exit (apply #'call-process (expand-file-name "bin/tel" tel-root) nil t nil
                             (append args (and text (list file))))))
            (cons exit (string-replace file "FILE" (buffer-string)))))
      (delete-file file))))

(ert-deftest tel-cli-exit-codes ()
  (should (equal (tel-test-cli "(tel-theorem a () :prop t :by-lean \"trivial\")" "check")
                 '(0 . "FILE: 1 of 1 theorems proved\n")))
  (should (equal (tel-test-cli "\n(tel-theorem a () :prop t)" "check")
                 '(1 . "FILE:2:1: error: a: incomplete: no :by proof
FILE: 0 of 1 theorems proved\n")))
  (should (equal (tel-test-cli "(tel-theorem a () :prop (f))" "check")
                 '(2 . "FILE:1:25: error: f is not supported
FILE: 0 of 0 theorems proved\n")))
  (should (equal (car (tel-test-cli nil "check" "/nonexistent.el")) 3))
  (should (equal (car (tel-test-cli nil "check")) 3))
  (should (equal (car (tel-test-cli nil "check" "--frob" "x")) 3))
  (should (equal (car (tel-test-cli nil "help")) 0))
  ;; Options that Emacs would take for its own reach tel.
  (should (string-search "unknown option --max" (cdr (tel-test-cli nil "check" "--max" "x"))))
  (should (string-search "unknown option --version" (cdr (tel-test-cli nil "check" "--version" "x")))))

(ert-deftest tel-cli-emit-unicode ()
  (should (string-search "n ≤ m → «ü?» = «ü?»"
                         (cdr (tel-test-cli "(tel-theorem a ((n nat) (m nat) (ü? nat))
  :prop (implies (<= n m) (= ü? ü?)))" "emit")))))

(ert-deftest tel-cli-diff-test ()
  (let ((r (tel-test-cli "(defun f (n) (* n n))\n(tel-declare f ((n int)) :returns int)" "diff-test")))
    (should (equal (car r) 0))
    (should (string-match-p "FILE:2:1: note: f: [0-9]+ distinct inputs agree" (cdr r))))
  ;; An unsatisfiable precondition means that nothing was tested.
  (let ((r (tel-test-cli "(defun f (n) n)\n(tel-declare f ((n nat)) :returns nat :requires (< n 0))"
                         "diff-test")))
    (should (equal (car r) 1))))


(ert-deftest tel-cli-natural-multi-digit ()
  "A multi-digit option value is parsed in the right order."
  (should (equal (tel-cli--natural-or-nil '(("--count" . "12")) "--count" 100) 12))
  (should (equal (tel-cli--natural-or-nil '(("--count" . "123")) "--count" 100) 123)))

;;; tel-cli-test.el ends here

(ert-deftest tel-cli-lean-escapes ()
  "`check --lean-escapes` reports raw Lean uses with their places."
  (let ((out (cdr (tel-test-cli
                   "(tel-lean \"def foo := 1\")
(tel-theorem a ((n nat)) :prop (= n n) :by (exact (lean \"rfl\")))
(tel-theorem b ((n nat)) :prop (= n n) :by-lean \"rfl\")
" "check" "--lean-escapes"))))
    (should (string-match-p "FILE:1:1: note: tel-lean: raw Lean escape" out))
    (should (string-match-p "FILE:2:5[0-9]: note: lean: raw Lean escape" out))
    (should (string-match-p "FILE:3:4[0-9]: note: by-lean: raw Lean escape" out))
    (should (string-match-p "FILE: 3 raw Lean escapes" out)))
  (let* ((r (tel-test-cli "(tel-theorem a () :prop t :by-lean \"trivial\")"
                          "check" "--lean-escapes" "--json"))
         (json (json-parse-string (cdr r) :object-type 'alist))
         (file (aref (alist-get 'files json) 0))
         (escapes (alist-get 'lean-escapes file)))
    (should (equal (car r) 0))
    (should (= (length escapes) 1))
    (should (equal (alist-get 'kind (aref escapes 0)) "by-lean"))))
