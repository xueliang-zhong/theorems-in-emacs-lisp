;;; tel-strings-test.el --- String functions and format -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-strings "
\(defun quickfix-name (search)
  \"Return the quickfix buffer's name for SEARCH, or the plain name for nil.\"
  (if search (format \"*quickfix \\\"%s\\\"*\" search) \"*quickfix*\"))
\(tel-declare quickfix-name ((search (or null string))) :returns string)
\(defun radicand (source)
  \"Return what is between the braces of the radicand SOURCE, or nil.\"
  (let ((inside (string-trim source)))
    (and (string-prefix-p \"{\" inside)
         (string-suffix-p \"}\" inside)
         (> (length inside) 2)
         (substring inside 1 -1))))
\(tel-declare radicand ((source string)) :returns (or null string))
\(defun shown (string face)
  \"STRING with FACE, its `%' kept from being read as a directive.\"
  (let ((string (string-replace \"%\" \"%%\" string)))
    (if face (propertize string 'face face) string)))
\(tel-declare shown ((string string) (face bool)) :returns string)
\(defun parts (s n)
  (list (split-string s) (split-string s \",\") (split-string s \", \" t)
        (list (string-trim-left s) (string-trim-right s) (format \"%d:%s:%s%%\" n s n))))
\(tel-declare parts ((s string) (n int)) :returns (list (list string)))
\(defun where (needle s) (string-search needle s))
\(tel-declare where ((needle string) (s string)) :returns (or null nat))"
  "Functions on strings, two of them from tuned-emacs.")

(ert-deftest tel-strings-agree-with-emacs ()
  "Emacs's string functions and Lean's agree, text properties aside."
  (let ((p (tel-test-read tel-test-strings)))
    (should (equal (tel-program-errors p) nil))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 80 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 10)))))

(ert-deftest tel-strings-theorems ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-strings "
\(tel-theorem name-quoted ((s string))
  :prop (equal (quickfix-name s) (concat \"*quickfix \\\"\" s \"\\\"*\"))
  :by ((simp quickfix-name)))
\(tel-theorem radicand-shorter ((source string))
  :prop (<= (length (or (radicand source) \"\")) (length source))
  :by ((unfold radicand) (split) (all-goals (simp-all)) (grind)))
\(tel-theorem example () :prop (equal (radicand \" {x+1} \") \"x+1\") :by (decide))
\(tel-theorem found () :prop (equal (where \"ab\" \"xxab\") 2) :by (decide))
\(tel-theorem words () :prop (equal (split-string \" a  b \") '(\"a\" \"b\")) :by (decide))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-strings-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (s) (split-string s \"[,;]\")) (tel-declare f ((s string)) :returns (list string))"
          "only a literal separator")
         ("(defun f (s b) (split-string s \",\" b)) (tel-declare f ((s string) (b bool)) :returns (list string))"
          "nil or t for OMIT-NULLS")
         ("(defun f (n) (format \"%5d\" n)) (tel-declare f ((n nat)) :returns string)" "takes only %s, %d and %%")
         ("(defun f (n) (format \"%d %d\" n)) (tel-declare f ((n nat)) :returns string)"
          "more %-sequences than arguments")
         ("(defun f (n) (format \"%d\" n n)) (tel-declare f ((n nat)) :returns string)"
          "more arguments than %-sequences")
         ("(defun f (xs) (format \"%s\" xs)) (tel-declare f ((xs (list nat))) :returns string)"
          "takes a string or a number here")
         ("(defun f (s) (format \"%d\" s)) (tel-declare f ((s string)) :returns string)"
          "takes a number here")
         ("(defun f (s) (string-trim s \"x\")) (tel-declare f ((s string)) :returns string)" "argument")
         ("(defun f (s) (propertize s 'face (car (list 'bold)))) (tel-declare f ((s string)) :returns string)"
          "a constant or a variable")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors))))))
  ;; Elisp signals an error for an empty string to replace.
  (let ((r (tel-check-program (tel-test-read "(defun f (a s) (string-replace a \"x\" s))
\(tel-declare f ((a string) (s string)) :returns string)"))))
    (should (equal (plist-get (car (plist-get r :diagnostics)) :message)
                   "cannot show that the string to replace in (string-replace a \"x\" s) is not empty"))))

;;; tel-strings-test.el ends here
