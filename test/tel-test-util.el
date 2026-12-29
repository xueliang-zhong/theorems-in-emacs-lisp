;;; tel-test-util.el --- Helpers for tests -*- lexical-binding: t; -*-

(require 'ert)
(require 'tel-read)
(require 'tel-check)

(defun tel-test-read (text)
  "Translate the source TEXT."
  (with-current-buffer (generate-new-buffer " *tel test*" t)
    (insert text)
    (tel-read-buffer "test.el")))

(defun tel-test-errors (text)
  "Return the translation errors of TEXT as a list of (LINE COLUMN MESSAGE)."
  (let ((p (tel-test-read text)))
    (cl-loop for (pos . message) in (tel-program-errors p)
             for (line . column) = (tel--line-col p pos)
             collect (list line column message))))

(defun tel-test-statement (args statement)
  "Return the Lean text of STATEMENT over ARGS, both given as text."
  (let ((p (tel-test-read (format "(tel-theorem th %s :prop %s)" args statement))))
    (if (tel-program-errors p) (error "%s" (cdar (tel-program-errors p)))
      (let ((head (tel-item-head (car (tel-program-items p)))))
        (string-match ":\n    \\(.*\\) := by\\'" head)
        (match-string 1 head)))))

(defun tel-test-status (result)
  "Return the theorems of RESULT as an alist of (NAME . STATUS)."
  (mapcar (lambda (th) (cons (plist-get th :name) (plist-get th :status)))
          (plist-get result :theorems)))

(provide 'tel-test-util)
;;; tel-test-util.el ends here
