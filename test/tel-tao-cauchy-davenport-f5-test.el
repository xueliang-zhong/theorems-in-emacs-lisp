;;; tel-tao-cauchy-davenport-f5-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-tao-cauchy-davenport-f5-example ()
  "The finite Cauchy-Davenport check for F_5 checks completely."
  (let* ((r (tel-check-file
             (expand-file-name "examples/tao-cauchy-davenport-f5.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-tao-cauchy-davenport-f5-test.el ends here
