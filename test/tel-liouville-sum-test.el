;;; tel-liouville-sum-test.el --- The weak Riemann Hypothesis example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-liouville-sum-example ()
  "The summatory Liouville weak Riemann Hypothesis bound is proved."
  (let* ((r (tel-check-file (expand-file-name "examples/liouville-sum.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 5))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-liouville-sum-test.el ends here
