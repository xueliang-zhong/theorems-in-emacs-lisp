;;; tel-statements-test.el --- Comparing statements -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defun tel-test-changes (old new)
  "Return (NAME LINE FIRST-WORD) for each change from the text OLD to NEW."
  (mapcar (lambda (d) (list (plist-get d :name) (plist-get d :line)
                            (car (split-string (plist-get d :message)))))
          (tel-statement-changes (tel-test-read new) old "HEAD")))

(ert-deftest tel-statement-changes-reported ()
  (let ((base "(tel-theorem a ((n nat)) :prop (= n n) :by-lean \"rfl\")\n"))
    (should-not (tel-test-changes base base))
    (should-not (tel-test-changes base (string-replace "rfl" "simp" base)))
    (should-not (tel-test-changes base (concat ";; moved\n\n" base)))
    (should (equal (tel-test-changes base (string-replace "(= n n)" "t" base))
                   '(("a" 1 "changed"))))
    (should (equal (tel-test-changes base (string-replace "((n nat))" "((n int))" base))
                   '(("a" 1 "changed"))))
    (should (equal (tel-test-changes base "") '(("a" 1 "removed"))))
    (should (equal (tel-test-changes nil (concat "\n" base)) '(("a" 2 "added"))))
    (should (equal (tel-test-changes "(tel-lean \"def x := 1\")" "(tel-lean \"def x := 2\")")
                   '((nil 1 "added") (nil 1 "removed"))))))

(ert-deftest tel-statement-changes-declare ()
  (let ((base "(defun f (n) n)\n(tel-declare f ((n int)) :returns int :requires (> n 0))"))
    (should (equal (tel-test-changes base (string-replace "(> n 0)" "(> n 9)" base))
                   '(("f" 2 "changed"))))))

(ert-deftest tel-statement-changes-git ()
  (let* ((dir (make-temp-file "tel-git" t)) (default-directory (file-name-as-directory dir))
         (file (expand-file-name "a.el" dir))
         (process-environment
          (append '("GIT_CONFIG_GLOBAL=/dev/null" "GIT_AUTHOR_NAME=t" "GIT_AUTHOR_EMAIL=t@t"
                    "GIT_COMMITTER_NAME=t" "GIT_COMMITTER_EMAIL=t@t")
                  process-environment)))
    (unwind-protect
        (progn
          (write-region "old" nil file nil 'silent)
          (dolist (args '(("init" "-q") ("add" "a.el") ("commit" "-qm" "x")))
            (should (eql 0 (apply #'call-process "git" nil nil nil args))))
          (write-region "new" nil file nil 'silent)
          (should (equal (tel--git-show file "HEAD") "old"))
          (should-not (tel--git-show (expand-file-name "b.el" dir) "HEAD"))
          (should-error (tel--git-show file "nope") :type 'tel-tool-error))
      (delete-directory dir t))))

;;; tel-statements-test.el ends here
