;;; tel-mass-energy-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-mass-energy-example ()
  "The example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/mass-energy.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-mass-energy-test.el ends here
