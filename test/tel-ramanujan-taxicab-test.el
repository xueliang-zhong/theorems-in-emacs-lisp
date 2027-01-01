;;; tel-ramanujan-taxicab-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-ramanujan-taxicab-example ()
  "Ramanujan's taxicab number 1729 checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/ramanujan-taxicab.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-ramanujan-taxicab-test.el ends here
