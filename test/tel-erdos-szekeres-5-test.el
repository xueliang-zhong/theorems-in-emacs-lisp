;;; tel-erdos-szekeres-5-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-erdos-szekeres-5-example ()
  "The five-term Erdos-Szekeres case checks completely."
  (let* ((r (tel-check-file
             (expand-file-name "examples/erdos-szekeres-5.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-erdos-szekeres-5-test.el ends here
