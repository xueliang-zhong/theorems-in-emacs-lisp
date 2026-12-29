;;; tel-skill-test.el --- The skill for agents -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defun tel-test-skill-blocks (file)
  "Return the elisp code blocks of the Markdown FILE."
  (with-temp-buffer
    (insert-file-contents (expand-file-name file tel-root))
    (let (blocks)
      (while (re-search-forward "^```elisp\n\\(\\(?:.*\n\\)*?\\)```" nil t)
        (push (match-string 1) blocks))
      (nreverse blocks))))

(ert-deftest tel-skill-worked-file ()
  "The file that the skill shows checks, all of it."
  (let* ((block (car (tel-test-skill-blocks "skills/tel/SKILL.md")))
         (r (tel-check-program (tel-test-read block))))
    (should (string-search "tel-theorem" block))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))
    (should (> (length (plist-get r :theorems)) 3))))

(ert-deftest tel-skill-links ()
  "The files that the skill and AGENTS.md point to exist."
  (dolist (file '("skills/tel/SKILL.md" "AGENTS.md"))
    (with-temp-buffer
      (insert-file-contents (expand-file-name file tel-root))
      (while (re-search-forward "](\\([^)#]+\\))" nil t)
        (let ((target (expand-file-name (match-string 1)
                                        (file-name-directory (expand-file-name file tel-root)))))
          (should (file-exists-p target)))))))

;;; tel-skill-test.el ends here
