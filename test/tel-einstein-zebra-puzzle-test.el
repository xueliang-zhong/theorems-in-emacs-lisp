;;; tel-einstein-zebra-puzzle-test.el --- Example -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-einstein-zebra-puzzle-example ()
  "Einstein's riddle has the unique solution found by the exhaustive search."
  (let* ((r (tel-check-file
             (expand-file-name "examples/einstein-zebra-puzzle.el" tel-root)))
         (status (tel-test-status r)))
    (should (equal (plist-get r :exit) 0))
    (should (equal (plist-get r :diagnostics) nil))
    (should (> (length status) 0))
    (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))

;;; tel-einstein-zebra-puzzle-test.el ends here
