;;; tel-cli.el --- The tel command -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Parses the command line and turns results into exit codes:
;; 0 proved, 1 failed or incomplete, 2 untranslatable, 3 tool error.

;;; Code:

(require 'cl-lib)
(require 'tel-read)
(require 'tel-check)
(require 'tel-diff)
(require 'tel-bench)
(require 'tel-mutate)

(defconst tel-cli-usage "\
Usage: tel COMMAND [ARGS]

  tel check [--json] [--statements-from REV] [--lean-escapes] FILE...
                               Translate and check every theorem; with REV,
                               list statements that differ from that Git revision;
                               with --lean-escapes count raw Lean uses
  tel emit FILE                Print the generated Lean
  tel obligations [--json] FILE...
                               List the proof obligations derived from the
                               file, without running Lean
  tel diff-test [--count N] [--seed SEED] FILE...
                               Compare Elisp and Lean on generated inputs
  tel mutate [--jobs N] [--max N] [--only FUNCTION] FILE
                               Change each declared function a little, and
                               list the changes that every theorem survives
  tel bench [--mode A|B] [--jobs N] [--sample N] [--modules PREFIX]
            [--report FILE] LIBRARY
                               Round-trip the theorems of LIBRARY, which is
                               mathlib or a module such as Std
  tel help                     Show this text

Exit codes: 0 every theorem is proved, 1 a theorem failed or is incomplete,
2 the file uses something tel cannot translate, 3 tool or environment error.
")

(define-error 'tel-usage "Usage error")

(defun tel-cli--positive-number-p (value)
  "Return non-nil when VALUE is a decimal string for a positive number."
  (declare (ftype (function (string) boolean)))
  (and (string-match-p "\\`[0-9]*[1-9][0-9]*\\'" value) t))
(tel-declare tel-cli--positive-number-p ((value string)) bool)

(tel-theorem positive-number-examples ()
  :prop (and (tel-cli--positive-number-p "1")
             (tel-cli--positive-number-p "123")
             (not (tel-cli--positive-number-p "0"))
             (not (tel-cli--positive-number-p ""))
             (not (tel-cli--positive-number-p "-1"))
             (not (tel-cli--positive-number-p "1a"))
             (tel-cli--positive-number-p "01")
             (not (tel-cli--positive-number-p " 1"))
             (not (tel-cli--positive-number-p "1 ")))
  :by (decide))

(tel-type parse-result
  (or (ok (list (cons string string)) (list string))
      (err string)))

(defun tel-cli--parse-args (rest flags options files)
  "Parse REST with FLAGS, accumulating OPTIONS and FILES."
  (declare (ftype (function (list list list list) cons)))
  (if (null rest)
      (if (null files)
          (list 'err "no file given")
        (list 'ok (reverse options) (reverse files)))
    (let* ((arg (car rest))
           (flag (assoc arg flags)))
      (cond
       ((and flag (cdr flag))
        (if (null (cdr rest))
            (list 'err (format "%s needs a value" arg))
          (tel-cli--parse-args (cddr rest) flags
                               (cons (cons arg (cadr rest)) options)
                               files)))
       (flag
        (tel-cli--parse-args (cdr rest) flags
                             (cons (cons arg "") options) files))
       ((string-prefix-p "-" arg)
        (list 'err (format "unknown option %s" arg)))
       (t
        (tel-cli--parse-args (cdr rest) flags options
                             (cons arg files)))))))
(tel-declare tel-cli--parse-args
  ((rest (list string)) (flags (list (cons string bool)))
   (options (list (cons string string))) (files (list string)))
  parse-result
  :termination-by (length rest))

(defun tel-cli--parse (args flags)
  "Parse ARGS with FLAGS into (ok OPTIONS FILES) or (err MESSAGE).
FLAGS is an alist of (FLAG . TAKES-VALUE)."
  (declare (ftype (function (list list) cons)))
  (tel-cli--parse-args args flags nil nil))
(tel-declare tel-cli--parse
  ((args (list string)) (flags (list (cons string bool))))
  parse-result)

(tel-theorem parse-no-args ((flags (list (cons string bool))))
  :prop (equal (tel-cli--parse nil flags) (list 'err "no file given"))
  :by ((unfold tel-cli--parse) (simp tel-cli--parse-args)))

(tel-theorem parse-one-file ()
  :prop (equal (tel-cli--parse (list "a.el") nil)
               (list 'ok nil (list "a.el")))
  :by (decide))

(tel-theorem parse-unknown-option ()
  :prop (equal (tel-cli--parse (list "-x") nil)
               (list 'err "unknown option -x"))
  :by (decide))

(tel-theorem parse-missing-value ()
  :prop (equal (tel-cli--parse (list "--seed") '(("--seed" . t)))
               (list 'err "--seed needs a value"))
  :by (decide))

(tel-theorem parse-json-flag ()
  :prop (equal (tel-cli--parse (list "--json" "a.el") '(("--json")))
               (list 'ok (list (cons "--json" "")) (list "a.el")))
  :by (decide))

(tel-theorem parse-value-flag ()
  :prop (equal (tel-cli--parse (list "--count" "12" "a.el") '(("--count" . t)))
               (list 'ok (list (cons "--count" "12")) (list "a.el")))
  :by (decide))

(tel-theorem parse-two-files ()
  :prop (equal (tel-cli--parse (list "a.el" "b.el") nil)
               (list 'ok nil (list "a.el" "b.el")))
  :by (decide))

(defmacro tel-cli--with-parsed (form options files &rest body)
  "Bind OPTIONS and FILES from FORM, or signal a usage error."
  (declare (indent 3))
  `(let ((parsed ,form))
     (if (eq (car parsed) 'err)
         (signal 'tel-usage (list (cadr parsed)))
       (let ((,options (nth 1 parsed))
             (,files (nth 2 parsed)))
         ,@body))))

(defun tel-cli--check (args)
  "Run tel check with ARGS."
  (tel-cli--with-parsed
      (tel-cli--parse args '(("--json") ("--lean-escapes")
                            ("--statements-from" . t)))
      options files
    (let* ((revision (cdr (assoc "--statements-from" options)))
               (entries
                (mapcar (lambda (file)
                          (let* ((program (tel-read-file file))
                                 (result (tel-check-program program)))
                            (when (assoc "--lean-escapes" options)
                              (let ((escapes (tel-lean-escapes program)))
                                (plist-put result :lean-escapes
                                           (vconcat (mapcar (lambda (e)
                                                              (list :line (nth 0 e)
                                                                    :column (nth 1 e)
                                                                    :kind (symbol-name (nth 2 e))))
                                                            escapes)))))
                            (if revision
                                (tel-add-statement-changes result program revision)
                              result)))
                        files))
               (results (mapcar (lambda (result) result) entries)))
    (if (assoc "--json" options)
        (princ (concat (tel-json results) "\n"))
      (mapc #'tel-print-result results))
    (when (assoc "--lean-escapes" options)
      (cl-mapc (lambda (result file)
                 (let ((program (tel-read-file file)))
                   (unless (assoc "--json" options)
                     (tel-print-lean-escapes result (tel-lean-escapes program)))))
               results files))
    (apply #'max (mapcar (lambda (r) (plist-get r :exit)) results)))))

(defun tel-cli--emit (args)
  "Run tel emit with ARGS."
  (tel-cli--with-parsed (tel-cli--parse args nil) _options files
    (when (cdr files) (signal 'tel-usage '("emit takes one file")))
    (let ((program (tel-read-file (car files))))
      (if (tel-program-errors program)
          (let ((result (tel-check-program program)))
            (tel-print-result result)
            (plist-get result :exit))
        (princ (car (tel-generate program)))
        0))))

(defun tel-cli--obligations (args)
  "Run tel obligations with ARGS."
  (tel-cli--with-parsed (tel-cli--parse args '(("--json"))) options files
    (let ((results
           (mapcar (lambda (file)
                     (tel-obligations-result (tel-read-file file)))
                   files)))
      (if (assoc "--json" options)
          (princ (concat (tel-json results) "\n"))
        (mapc #'tel-print-obligations results))
      (apply #'max (mapcar (lambda (r) (plist-get r :exit)) results)))))

(defun tel-cli--digits-value (digits)
  "Return the number whose decimal character codes are DIGITS."
  (declare (ftype (function (list) natnum)))
  (if (null digits) 0
    (+ (* 10 (tel-cli--digits-value (cdr digits))) (max 0 (- (car digits) 48)))))
(tel-declare tel-cli--digits-value ((digits (list nat))) nat
  :termination-by (length digits))

(tel-theorem digits-value-empty ()
  :prop (equal (tel-cli--digits-value nil) 0)
  :by (simp tel-cli--digits-value))

(tel-theorem digits-value-one ()
  :prop (equal (tel-cli--digits-value (list 49)) 1)
  :by (decide))

(tel-theorem digits-value-twelve ()
  :prop (equal (tel-cli--digits-value (list 50 49)) 12)
  :by ((rw (tel-cli--digits-value (list 50 49)))
       (simp)
       (rw (tel-cli--digits-value (list 49)))
       (simp)
       (rw (tel-cli--digits-value nil))
       (simp)))

(defun tel-cli--natural-or-nil (options flag fallback)
  "Return the number given for FLAG in OPTIONS, FALLBACK if absent, or nil."
  (declare (ftype (function (list string natnum) (or null natnum))))
  (let ((entry (assoc flag options)))
    (if entry
        (let ((value (cdr entry)))
          (if (tel-cli--positive-number-p value)
              (tel-cli--digits-value (reverse (string-to-list value)))
            nil))
      fallback)))
(tel-declare tel-cli--natural-or-nil
  ((options (list (cons string string))) (flag string) (fallback nat))
  (or null nat))

(tel-theorem natural-or-nil-absent ((flag string) (fallback nat))
  :prop (equal (tel-cli--natural-or-nil nil flag fallback) fallback)
  :by (simp tel-cli--natural-or-nil))

(defun tel-cli--diff-test (args)
  "Run tel diff-test with ARGS."
  (tel-cli--with-parsed
      (tel-cli--parse args '(("--count" . t) ("--seed" . t))) options files
    (let ((count (or (tel-cli--natural-or-nil options "--count" 100)
                     (signal 'tel-usage '("--count needs a positive number"))))
          (seed (or (cdr (assoc "--seed" options)) "tel")))
      (apply #'max (mapcar (lambda (f) (tel-diff-test-file f count seed)) files)))))

(defun tel-cli--mutate (args)
  "Run tel mutate with ARGS."
  (tel-cli--with-parsed
      (tel-cli--parse args '(("--jobs" . t) ("--max" . t) ("--only" . t)))
      options files
    (when (cdr files) (signal 'tel-usage '("mutate takes one file")))
    (tel-mutate-file (car files)
                     (or (tel-cli--natural-or-nil options "--jobs" 2)
                         (signal 'tel-usage '("--jobs needs a positive number")))
                     (or (tel-cli--natural-or-nil options "--max" 12)
                         (signal 'tel-usage '("--max needs a positive number")))
                     (when-let* ((only (cdr (assoc "--only" options)))) (intern only)))))

(defun tel-cli--bench (args)
  "Run tel bench with ARGS."
  (tel-cli--with-parsed
      (tel-cli--parse args '(("--mode" . t) ("--jobs" . t) ("--sample" . t)
                            ("--modules" . t) ("--report" . t)))
      options files
    (when (cdr files) (signal 'tel-usage '("bench takes one library")))
    (let* ((library (if (equal (car files) "mathlib") "Mathlib" (car files)))
           (mode (upcase (or (cdr (assoc "--mode" options)) "A")))
           (file (cdr (assoc "--report" options))))
      (unless (member mode '("A" "B")) (signal 'tel-usage '("--mode is A or B")))
      (let* ((sample (or (tel-cli--natural-or-nil options "--sample" 1)
                         (signal 'tel-usage '("--sample needs a positive number"))))
             (result
              (progn
                (when (and (equal mode "B") (> sample 1))
                  (signal 'tel-usage '("--sample needs mode A")))
                (tel-bench-run library (or (cdr (assoc "--modules" options)) library)
                               mode
                               (or (tel-cli--natural-or-nil options "--jobs" 2)
                                   (signal 'tel-usage '("--jobs needs a positive number")))
                               sample)))
             (report (tel-bench-report result)))
        (princ report)
        (when file
          (let ((coding-system-for-write 'utf-8-unix))
            (write-region report nil file nil 'silent)))
        (when (zerop (plist-get result :total))
          (signal 'tel-tool-error (list "no theorem was selected")))
        (if (or (plist-get result :failures) (plist-get result :broken)) 1 0)))))

(defun tel-cli-run (args)
  "Run the command in ARGS and return its exit code."
  (pcase args
    (`(,(or "help" "--help" "-h") . ,_) (princ tel-cli-usage) 0)
    (`("check" . ,rest) (tel-cli--check rest))
    (`("emit" . ,rest) (tel-cli--emit rest))
    (`("obligations" . ,rest) (tel-cli--obligations rest))
    (`("diff-test" . ,rest) (tel-cli--diff-test rest))
    (`("bench" . ,rest) (tel-cli--bench rest))
    (`("mutate" . ,rest) (tel-cli--mutate rest))
    ('nil (signal 'tel-usage '("no command given")))
    (`(,command . ,_)
     (signal 'tel-usage (list (format "unknown command %s" command))))))

(defun tel-cli-main ()
  "Entry point for bin/tel."
  (let ((args (if-let* ((count (getenv "TEL_ARG_COUNT")))
                  (cl-loop for i from 1 to (string-to-number count)
                           collect (decode-coding-string
                                    (encode-coding-string (getenv (format "TEL_ARG_%d" i))
                                                          locale-coding-system)
                                    'utf-8))
                command-line-args-left)))
    (setq command-line-args-left nil)
    (set-terminal-coding-system 'utf-8-unix)
    (setq locale-coding-system 'utf-8-unix)
    (kill-emacs
     (condition-case err
         (tel-cli-run args)
       (tel-usage
        (message "tel: %s\n\n%s" (cadr err) tel-cli-usage)
        3)
       (tel-tool-error (message "tel: %s" (cadr err)) 3)
       (error
        (message "tel: %s" (error-message-string err))
        3)))))

(provide 'tel-cli)
;;; tel-cli.el ends here
