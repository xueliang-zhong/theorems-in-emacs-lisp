;;; tel-liouville-sum-three-eighths-test.el --- The 3/8 Liouville-sum bound -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-liouville-sum-three-eighths-example ()
  "The cancellation bound |sum lambda| <= (3n+5)/8 is proved."
  (let* ((r (tel-check-file (expand-file-name "examples/liouville-sum-three-eighths.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 15))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-liouville-sum-three-eighths-test.el ends here
