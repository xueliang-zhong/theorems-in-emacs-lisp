;;; tel-liouville-sum-half-test.el --- The sharper Liouville-sum bound -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-liouville-sum-half-example ()
  "The cancellation bound |sum lambda| <= (n+1)/2 is proved."
  (let* ((r (tel-check-file (expand-file-name "examples/liouville-sum-half.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 15))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-liouville-sum-half-test.el ends here
