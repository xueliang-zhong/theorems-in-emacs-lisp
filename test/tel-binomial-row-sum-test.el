;;; tel-binomial-row-sum-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-binomial-row-sum-example ()
  "The binomial row-sum example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/binomial-row-sum.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-binomial-row-sum-test.el ends here
