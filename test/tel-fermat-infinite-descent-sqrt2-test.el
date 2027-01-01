;;; tel-fermat-infinite-descent-sqrt2-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-fermat-infinite-descent-sqrt2-example ()
  "Fermat's infinite descent proof that sqrt 2 is irrational checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/fermat-infinite-descent-sqrt2.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-fermat-infinite-descent-sqrt2-test.el ends here
