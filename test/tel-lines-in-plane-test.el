;;; tel-lines-in-plane-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-lines-in-plane-example ()
  "The Concrete Mathematics lines-in-the-plane example checks completely."
  (let* ((r (tel-check-file (expand-file-name "examples/lines-in-plane.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-lines-in-plane-test.el ends here
