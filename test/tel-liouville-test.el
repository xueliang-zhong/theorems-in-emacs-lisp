;;; tel-liouville-test.el --- The Liouville example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-liouville-example ()
  "Everything is proved but the open problem, which is left as it is."
  (let* ((r (tel-check-file (expand-file-name "examples/liouville.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 1))
    (should (equal (cl-remove "proved" status :key #'cdr :test #'equal)
                   '(("liouville-goldbach" . "incomplete"))))
    (should (> (length status) 15))
    (should (equal (mapcar (lambda (d) (plist-get d :name)) (plist-get r :diagnostics))
                   '("liouville-goldbach")))))

;;; tel-liouville-test.el ends here
