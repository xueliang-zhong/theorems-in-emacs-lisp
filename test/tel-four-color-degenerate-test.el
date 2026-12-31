;;; tel-four-color-degenerate-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-four-color-degenerate-example ()
  "The pure TEL four-colouring example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/four-color-degenerate.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-four-color-degenerate-test.el ends here
