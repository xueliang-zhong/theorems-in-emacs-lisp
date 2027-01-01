;;; tel-van-der-waerden-2-3-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-van-der-waerden-2-3-example ()
  "The finite van der Waerden check W(2,3) = 9 checks completely."
  (let* ((r (tel-check-file
             (expand-file-name "examples/van-der-waerden-2-3.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-van-der-waerden-2-3-test.el ends here
