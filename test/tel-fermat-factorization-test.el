;;; tel-fermat-factorization-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-fermat-factorization-example ()
  "Fermat's difference-of-squares factorization checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/fermat-factorization.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-fermat-factorization-test.el ends here
