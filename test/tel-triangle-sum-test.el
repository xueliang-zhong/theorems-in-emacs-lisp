;;; tel-triangle-sum-test.el --- Triangle angle sum example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-triangle-sum-example ()
  "The triangle angle sum theorem is proved."
  (let* ((r (tel-check-file (expand-file-name "examples/triangle-sum.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal status '(("triangle-angle-sum" . "proved")
                            ("equilateral-triangle" . "proved"))))))

;;; tel-triangle-sum-test.el ends here
