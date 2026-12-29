;;; tel-chen-jingrun-1-2-test.el --- Chen's 1+2 example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-chen-1-2-example ()
  "Everything is proved except Chen's full theorem, which is left as a statement."
  (let* ((r (tel-check-file (expand-file-name "examples/chen-jingrun-1-2.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 1))
    (should (equal (cl-remove "proved" status :key #'cdr :test #'equal)
                   '(("chen-one-plus-two" . "incomplete"))))
    (should (> (length status) 8))
    (should (equal (mapcar (lambda (d) (plist-get d :name)) (plist-get r :diagnostics))
                   '("chen-one-plus-two")))))

;;; tel-chen-jingrun-1-2-test.el ends here
