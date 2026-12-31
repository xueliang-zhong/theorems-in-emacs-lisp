;;; tel-import-test.el --- Lean imports and external functions -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-import-source "
\(tel-import Std Std)
\(tel-type integer (lean \"Int\"))
\(tel-external int-id ((x integer)) :returns integer :lean \"id\")
\(defun f (x) (int-id x))
\(tel-declare f ((x integer)) :returns integer)
\(tel-theorem int-id-rfl ((x integer))
  :prop (equal (int-id x) x)
  :by (rfl))
\(tel-theorem f-rfl ((x integer))
  :prop (equal (f x) x)
  :by ((unfold f) (rfl)))"
  "A file importing a Lean module and using a Lean-only type and function.")

(ert-deftest tel-import-parses-and-generates ()
  (let* ((p (tel-test-read tel-test-import-source))
         (text (car (tel-generate p))))
    (should (equal (tel-program-errors p) nil))
    (should (string-prefix-p "import Std\n" text))
    (should (= 1 (cl-count-if (lambda (line) (equal line "import Std"))
                              (split-string text "\n"))))
    (should (string-search "(id) x" text))))

(ert-deftest tel-import-checks-with-lean ()
  (let ((r (tel-check-program (tel-test-read tel-test-import-source))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-import-skips-diff-test-for-lean-only-functions ()
  (let* ((p (tel-test-read tel-test-import-source))
         (results (tel-diff-test-program p 10 "seed")))
    (should (equal results nil))
    (let ((item (car (cl-remove-if-not
                      (lambda (i) (eq (tel-item-name i) 'f))
                      (tel-program-items p)))))
      (should (not (tel--diff-testable-p item '(int-id)))))))

(ert-deftest tel-import-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(tel-import)" "needs at least one")
         ("(tel-import \"Std\")" "not a Lean module name")
         ("(tel-type t (lean \"\"))" "nonempty Lean type")
         ("(tel-external f ((x nat)) :returns nat)" "needs a nonempty :lean")
         ("(tel-external f ((x nat)) :returns nat :lean \"id\")
(tel-external f ((x nat)) :returns nat :lean \"id\")" "already defined")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors)))))))

;;; tel-import-test.el ends here
