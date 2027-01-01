;;; tel-ramsey-3-3-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-ramsey-3-3-example ()
  "Ramsey's theorem R(3,3) = 6 checks completely."
  (let* ((r (tel-check-file
             (expand-file-name "examples/ramsey-3-3.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-ramsey-3-3-test.el ends here
