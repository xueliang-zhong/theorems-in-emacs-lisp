;;; tel-quasi-pi-test.el --- Self-contained rational pi certificate -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-quasi-pi-example ()
  "The self-contained rational example checks completely without Mathlib."
  (let* ((r (tel-check-file (expand-file-name "examples/quasi-pi.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-quasi-pi-test.el ends here
