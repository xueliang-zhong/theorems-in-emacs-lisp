;;; tel-zu-chongzhi-pi-test.el --- Self-contained Zu Chongzhi certificate -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-zu-chongzhi-pi-example ()
  "The Farey and rational interval certificate checks without Mathlib."
  (let* ((r (tel-check-file (expand-file-name "examples/zu-chongzhi-pi.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-zu-chongzhi-pi-test.el ends here
