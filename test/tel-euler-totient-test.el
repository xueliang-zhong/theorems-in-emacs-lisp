;;; tel-euler-totient-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-euler-totient-example ()
  "Euler's totient function and phi(p) = p - 1 check completely."
  (let* ((r (tel-check-file (expand-file-name "examples/euler-totient.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-euler-totient-test.el ends here
