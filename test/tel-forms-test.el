;;; tel-forms-test.el --- The public macros -*- lexical-binding: t; -*-

(require 'ert)
(require 'tel)

(ert-deftest tel-forms-expand-to-nil ()
  (dolist (form '((tel-declare f ((n nat)) :returns nat :termination-by n)
                  (tel-theorem th ((n nat)) :prop (= n n) :by-lean "rfl")
                  (tel-lean "def x := 1")))
    (should (null (macroexpand form)))))

;;; tel-forms-test.el ends here
