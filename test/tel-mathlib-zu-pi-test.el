;;; tel-mathlib-zu-pi-test.el --- Zu Chongzhi best approximation in Mathlib -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defun tel-test-mathlib-available-p ()
  "Return non-nil if Mathlib's Pi oleans are on LEAN_PATH."
  (let ((path (getenv "LEAN_PATH")))
    (and path
         (cl-some (lambda (dir)
                    (file-exists-p
                     (expand-file-name "Mathlib/Analysis/Real/Pi/Bounds.olean" dir)))
                  (split-string path path-separator t)))))

(ert-deftest tel-mathlib-zu-pi-example ()
  "Translate always, and check completely when Mathlib is available."
  (let ((file (expand-file-name "examples/mathlib-zu-pi.el" tel-root)))
    (should (equal (tel-program-errors (tel-read-file file)) nil))
    (when (tel-test-mathlib-available-p)
      (let* ((r (tel-check-file file))
             (status (tel-test-status r)))
        (should (equal (plist-get r :exit) 0))
        (should (equal (plist-get r :diagnostics) nil))
        (should (> (length status) 0))
        (should (cl-every (lambda (entry) (equal (cdr entry) "proved")) status))))))

;;; tel-mathlib-zu-pi-test.el ends here
