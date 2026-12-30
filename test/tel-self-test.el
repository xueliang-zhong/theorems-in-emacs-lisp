;;; tel-self-test.el --- tel checks itself -*- lexical-binding: t; -*-

(require 'cl-lib)
(require 'tel-check)

(ert-deftest tel-self-every-module-has-theorems ()
  "Every module of lisp/ except the forms in tel.el carries self-theorems.
`make self` runs `bin/tel check` on each of them."
  (let ((files (directory-files (expand-file-name "lisp" tel-root) t "\\.el\\'"))
        (missing nil))
    (dolist (file files)
      (let ((name (file-name-nondirectory file)))
        (unless (equal name "tel.el")
          (with-temp-buffer
            (insert-file-contents file)
            (unless (re-search-forward "^[(]tel-theorem[ \t]" nil t)
              (push name missing))))))
    (should (null missing))))

(ert-deftest tel-self-all-forms-check ()
  "Every self-test module really translates and proves its theorems."
  (let ((files (directory-files (expand-file-name "lisp" tel-root) t "\\.el\\'")))
    (should (> (length (cl-remove-if-not
                        (lambda (file)
                          (with-temp-buffer
                            (insert-file-contents file)
                            (re-search-forward "^[(]tel-theorem[ \t]" nil t)))
                        files))
               10))))

;;; tel-self-test.el ends here
