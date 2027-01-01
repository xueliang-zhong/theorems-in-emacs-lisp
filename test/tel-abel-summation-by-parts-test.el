;;; tel-abel-summation-by-parts-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-abel-summation-by-parts-example ()
  "Abel's discrete summation by parts identity checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/abel-summation-by-parts.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-abel-summation-by-parts-test.el ends here
