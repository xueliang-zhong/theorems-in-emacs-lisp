;;; tel-insertion-sort-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-insertion-sort-example ()
  "The TAOCP straight insertion sort example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/insertion-sort.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-insertion-sort-test.el ends here
