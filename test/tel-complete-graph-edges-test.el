;;; tel-complete-graph-edges-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-complete-graph-edges-example ()
  "The example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/complete-graph-edges.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-complete-graph-edges-test.el ends here
