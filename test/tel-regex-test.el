;;; tel-regex-test.el --- Regexps, string-match and match-string -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-regexps
  '("a" "a*" "a+?" "ab\\|cd" "\\(a\\)\\(b\\)?" "[[:alnum:]_]+" "[^a-c]" "\\`ab" "b\\'"
    "^x" "x$" "\\bfoo\\b" "\\<b" "\\w+" "\\W" "\\s-+" "\\(?:ab\\)+" "\\(a*\\)*b"
    "\\(.\\)\\1" "a\\{2,3\\}" "a\\{2\\}" "." "[]a]" "[a-]" "x\\|" "\\(?2:x\\)\\(y\\)"
    "[[:upper:]]" "É" "é+" "中" "\\_<foo\\_>" "\\(a\\|ab\\)\\(c\\|bcd\\)" "[0-9a-f]+"
    "\\`\\([0-9a-f]+\\) [0-9]+ \\([0-9]+\\)" "«[^»]*»?\\|[^.«]+" "\\[\\([-0-9, ]+\\)\\]"
    "\\`\\(-?[0-9]+\\)\\*\\(.*\\)" "[\x01-\x07]" "\\`[ \t]" "\\`\\(?:rename\\|copy\\) to \\(.*\\)\\'")
  "Regexps that tel's engine and Emacs's must agree on.")

(defconst tel-test-regexp-strings
  '("" "a" "aab" "xAy" "ab cd" "foo bar_foo" "a1_b" "AbC" "é É" "中文" "x\ny" "aa" "abcd"
    "\t x" "3f2 1 99" "«a.b».c" "[1, -2]" "-12*x" "a\x03b" "rename to a b")
  "Texts to search.")

(defun tel-test-lean-data (data)
  "Print the match DATA from Emacs as Lean prints it."
  (format "[%s]" (mapconcat (lambda (p) (if p (format "some (%d, %d)" (car p) (cdr p)) "none"))
                            data ", ")))

(ert-deftest tel-regex-agrees-with-emacs ()
  "tel's regexp engine finds what Emacs finds, groups included."
  (let (cases)
    (dolist (re tel-test-regexps)
      (dolist (s tel-test-regexp-strings)
        (dolist (fold '(t nil))
          (dolist (start (if (> (length s) 2) '(0 2) '(0)))
            (push (list re s fold start) cases)))))
    (setq cases (nreverse cases))
    (let* ((source (concat "import Tel.Match\n"
                           (mapconcat (lambda (c)
                                        (format "#eval Tel.Match.data %s %s %s %d"
                                                (tel--lean-string (nth 0 c)) (if (nth 2 c) "true" "false")
                                                (tel--lean-string (nth 1 c)) (nth 3 c)))
                                      cases "\n")))
           (lean (tel--diff-run source))
           (wrong nil))
      (should (= (length lean) (length cases)))
      (cl-loop for c in cases for out in lean
               for emacs = (tel-test-lean-data (apply #'tel--regex-data
                                                      (list (nth 0 c) (nth 2 c) (nth 1 c) (nth 3 c))))
               unless (equal (car out) emacs)
               do (push (list c emacs (car out)) wrong))
      (should (equal wrong nil)))))

(defconst tel-test-regex-functions "
\(defun kv (line)
  \"Return (KEY . VALUE) of LINE, KEY=VALUE, or nil.\"
  (when (string-match \"\\\\`\\\\([a-z]+\\\\)=\\\\(.*\\\\)\\\\'\" line)
    (cons (match-string 1 line) (match-string 2 line))))
\(tel-declare kv ((line string)) :returns (or null (cons (or null string) (or null string))))
\(defun controls (text)
  \"Return how many control characters TEXT has, counted by a search.\"
  (let ((count 0) (pos 0))
    (while (string-match \"[\\x01-\\x07]\" text pos)
      (setq count (1+ count)
            pos (match-end 0)))
    count))
\(tel-declare controls ((text string)) :returns nat
  :loops ((while :termination-by (max 0 (- (length text) pos))
                 :requires (<= pos (length text)))))
\(defun path (lines)
  \"Return the path that a rename line among LINES names, or nil.\"
  (seq-some (lambda (line)
              (and (string-match \"\\\\`rename to \\\\(.*\\\\)\\\\'\" line)
                   (match-string 1 line)))
            lines))
\(tel-declare path ((lines (list string))) :returns (or null string))
\(defun indented (lines) (seq-filter (lambda (l) (string-match-p \"\\\\`[ \\t]\" l)) lines))
\(tel-declare indented ((lines (list string))) :returns (list string))"
  "Functions that search with regexps.")

(ert-deftest tel-regex-functions-agree-with-emacs ()
  (let ((p (tel-test-read tel-test-regex-functions)))
    (should (equal (tel-program-errors p) nil))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 60 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 5)))))

(ert-deftest tel-regex-theorems ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-regex-functions "
\(tel-theorem kv-example () :prop (equal (kv \"key=42\") '(\"key\" . \"42\")) :by (decide))
\(tel-theorem kv-none () :prop (null (kv \"Key 42\")) :by (decide))
\(tel-theorem controls-loop ((text string) (count nat) (pos nat))
  :prop (implies (<= pos (length text))
                 (<= (controls/while text count pos) (+ count (- (length text) pos))))
  :by ((fun-induction (controls/while text count pos)) (all-goals (grind))))
\(tel-theorem controls-at-most ((text string))
  :prop (<= (controls text) (length text))
  :by ((simp controls) (grind controls-loop)))
\(tel-theorem renamed () :prop (equal (path '(\"index 1\" \"rename to a b\")) \"a b\") :by (decide))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-regex-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (s) (string-match-p \"[a\" s)) (tel-declare f ((s string)) :returns (or null nat))"
          "invalid regexp")
         ("(defun f (r s) (string-match-p r s)) (tel-declare f ((r string) (s string)) :returns (or null nat))"
          "a regexp must be a literal string")
         ("(defun f (s) (match-string 1 s)) (tel-declare f ((s string)) :returns (or null string))"
          "needs a string-match before it")
         ("(defun f (s u) (when (string-match \"a\" s) (match-string 0 u)))
\(tel-declare f ((s string) (u string)) :returns (or null string))"
          "must be given the variable that string-match searched, s")
         ("(defun f (s) (when (string-match \"a\" s) (let ((parts (split-string s))) (match-string 0 s))))
\(tel-declare f ((s string)) :returns (or null string))"
          "needs a string-match before it")
         ("(defun f (s) (when (string-match \"a\" s) (setq s \"b\") (match-string 0 s)))
\(tel-declare f ((s string)) :returns (or null string))"
          "needs a string-match before it")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors))))))
  ;; After a failed search Emacs keeps the match data it had.
  (let ((r (tel-check-program (tel-test-read "(defun f (s) (string-match \"a\" s) (match-string 0 s))
\(tel-declare f ((s string)) :returns (or null string))"))))
    (should (string-match-p "found something"
                            (plist-get (car (plist-get r :diagnostics)) :message)))))

;;; tel-regex-test.el ends here
