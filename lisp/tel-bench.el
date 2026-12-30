;;; tel-bench.el --- Round-trip whole libraries -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Sends every theorem of a Lean library through the core layer and
;; reports the pass rate.  Mode A checks each theorem on its own against
;; the loaded library, in several processes.  Mode B rebuilds everything
;; from an empty environment, in one process.

;;; Code:

(require 'tel-core)

(defun tel-bench--jobs-run (commands jobs)
  "Run the shell COMMANDS, at most JOBS at a time; return their outputs."
  (tel--with-lean
    (let* ((outputs (make-vector (length commands) nil))
           (queue (cl-loop for c in commands for i from 0 collect (cons i c)))
           (default-directory temporary-file-directory)
           (process-connection-type nil)
           (running nil))
      (while (or queue running)
        (while (and queue (< (length running) jobs))
          (pcase-let* ((`(,i . ,command) (pop queue))
                       (buffer (generate-new-buffer " *tel bench*" t)))
            (push (cons i (make-process :name "tel-bench" :buffer buffer :noquery t
                                        :coding 'utf-8-unix :sentinel #'ignore
                                        :command (list "/bin/sh" "-c" command)))
                  running)))
        (accept-process-output nil 0.2)
        (dolist (r running)
          (unless (process-live-p (cdr r))
            (while (accept-process-output (cdr r) 0))
            (with-current-buffer (process-buffer (cdr r))
              (aset outputs (car r) (buffer-string))
              (kill-buffer))
            (setq running (delq r running)))))
      (append outputs nil))))

(defun tel-bench--commit (module)
  "Return the Git commit of the library that holds MODULE, or nil."
  (when-let* ((olean (tel--with-lean
                       (locate-file (concat (string-replace "." "/" module) ".olean")
                                    (split-string (getenv "LEAN_PATH") ":" t))))
              (default-directory (file-name-directory olean)))
    (with-temp-buffer
      (and (eql 0 (call-process "git" nil '(t nil) nil "rev-parse" "HEAD"))
           (string-trim (buffer-string))))))

(defun tel-bench-run (module prefix mode jobs sample)
  "Round-trip the theorems of MODULE in modules under PREFIX.
MODE is \"A\" or \"B\".  JOBS processes share the work in mode A.  With
SAMPLE greater than 1, only every SAMPLE-th theorem is checked."
  (let* ((isolated (equal mode "A"))
         (shards (if isolated jobs 1))
         (start (float-time))
         (reports
          (mapcar #'tel-core-parse-report
                  (tel-bench--jobs-run
                   (cl-loop for i below shards
                            collect (tel-core-pipeline (if isolated "isolated" "rebuild")
                                                       module prefix (* i sample)
                                                       (* shards sample)))
                   jobs))))
    (cl-flet ((sum (key) (cl-loop for r in reports sum (plist-get r key)))
              (all (key) (cl-loop for r in reports append (plist-get r key))))
      (list :library module :modules prefix :commit (tel-bench--commit module)
            :lean (plist-get (car reports) :lean) :mode mode :sample sample
            :pass (sum :pass) :total (sum :total) :other (sum :other)
            :seconds (round (- (float-time) start))
            :failures (all :failures) :broken (all :broken)))))

(defun tel-bench--mode-label (mode)
  "Return the mode description shown in the report."
  (declare (ftype (function (string) string)))
  (if (equal mode "A") "A, isolated" "B, full rebuild"))
(tel-declare tel-bench--mode-label ((mode string)) string)

(tel-theorem mode-label-iff ((mode string))
  :prop (iff (equal (tel-bench--mode-label mode) "A, isolated")
             (equal mode "A"))
  :by ((unfold tel-bench--mode-label) (split) (all-goals (simp-all))))

(tel-theorem mode-label-b ()
  :prop (equal (tel-bench--mode-label "B") "B, full rebuild")
  :by ((unfold tel-bench--mode-label) (simp)))

(defun tel-bench--selection-label (sample)
  "Return the selection description for SAMPLE."
  (declare (ftype (function (natnum) string)))
  (if (= 1 sample) "every theorem"
    (format "a sample, one theorem in %d" sample)))
(tel-declare tel-bench--selection-label ((sample nat)) string)

(tel-theorem selection-label-examples ((sample nat))
  :prop (and (equal (tel-bench--selection-label 1) "every theorem")
             (implies (> sample 1)
                      :then (string-prefix-p "a sample" (tel-bench--selection-label sample))))
  :by ((constructor)
       (unfold tel-bench--selection-label) (simp)
       (intro h) (unfold tel-bench--selection-label) (split)
       (all-goals (simp-all h))))

(defun tel-bench--count-category (category counts)
  "Increment CATEGORY in COUNTS."
  (declare (ftype (function (string list) list)))
  (if (null counts)
      (list (cons category 1))
    (if (equal (car (car counts)) category)
        (cons (cons category (1+ (cdr (car counts)))) (cdr counts))
      (cons (car counts) (tel-bench--count-category category (cdr counts))))))
(tel-declare tel-bench--count-category
  ((category string) (counts (list (cons string nat))))
  (list (cons string nat))
  :termination-by (length counts))

(defun tel-bench--count-categories (categories counts)
  "Add each of CATEGORIES to COUNTS."
  (declare (ftype (function (list list) list)))
  (if (null categories) counts
    (tel-bench--count-categories (cdr categories)
                                 (tel-bench--count-category (car categories) counts))))
(tel-declare tel-bench--count-categories
  ((categories (list string)) (counts (list (cons string nat))))
  (list (cons string nat))
  :termination-by (length categories))

(defun tel-bench--insert-count (entry counts)
  "Insert ENTRY into COUNTS, largest count first."
  (declare (ftype (function (cons list) list)))
  (if (null counts) (list entry)
    (if (> (cdr entry) (cdr (car counts)))
        (cons entry counts)
      (cons (car counts) (tel-bench--insert-count entry (cdr counts))))))
(tel-declare tel-bench--insert-count
  ((entry (cons string nat)) (counts (list (cons string nat))))
  (list (cons string nat))
  :termination-by (length counts))

(defun tel-bench--sort-counts (counts)
  "Return COUNTS largest count first."
  (declare (ftype (function (list) list)))
  (if (null counts) nil
    (tel-bench--insert-count (car counts) (tel-bench--sort-counts (cdr counts)))))
(tel-declare tel-bench--sort-counts
  ((counts (list (cons string nat)))) (list (cons string nat))
  :termination-by (length counts))

(defun tel-bench--categories (categories)
  "Return an alist of (CATEGORY . COUNT) for CATEGORIES, largest first."
  (declare (ftype (function (list) list)))
  (tel-bench--sort-counts (tel-bench--count-categories categories nil)))
(tel-declare tel-bench--categories ((categories (list string)))
  (list (cons string nat)))

(tel-theorem categories-empty ()
  :prop (null (tel-bench--categories nil))
  :by ((unfold tel-bench--categories tel-bench--count-categories
               tel-bench--sort-counts)
       (simp)))

(tel-theorem categories-single ()
  :prop (equal (tel-bench--categories (list "x"))
               (list (cons "x" 1)))
  :by ((unfold tel-bench--categories)
       (rw (tel-bench--count-categories (list "x") nil))
       (simp)
       (rw (tel-bench--count-category "x" nil))
       (simp)
       (rw (tel-bench--count-categories nil (list (cons "x" 1))))
       (simp)
       (rw (tel-bench--sort-counts (list (cons "x" 1))))
       (simp)
       (rw (tel-bench--sort-counts nil))
       (simp)
       (rw (tel-bench--insert-count (cons "x" 1) nil))
       (simp)))

(defun tel-bench-report (result)
  "Return RESULT as Markdown."
  (let ((pass (plist-get result :pass)) (total (plist-get result :total)))
    (cl-flet ((table (title failures)
                (when failures
                  (concat
                   (format "\n## %s\n\n| Category | Count | Example |\n|---|---:|---|\n" title)
                   (mapconcat
                    (lambda (c)
                      (let ((f (cl-find (car c) failures :test #'equal
                                        :key (lambda (f) (plist-get f :category)))))
                        (format "| %s | %d | `%s`: %s |\n" (car c) (cdr c)
                                (plist-get f :name)
                                (truncate-string-to-width
                                 (replace-regexp-in-string "[\n|]" " " (plist-get f :detail))
                                 200))))
                    (tel-bench--categories (mapcar (lambda (f) (plist-get f :category)) failures)) "")))))
      (concat
       (format "# Core round trip: %s\n\n" (plist-get result :modules))
       (format "| | |\n|---|---|\n| Pass | %d of %d theorems (%s%%) |\n" pass total
               ;; Never round a failure up to 100.
               (if (zerop total) "0"
                 (format "%.3f" (/ (ffloor (/ (* 100000.0 pass) total)) 1000))))
       (format "| Mode | %s |\n"
               (tel-bench--mode-label (plist-get result :mode)))
       (format "| Selection | %s |\n"
               (tel-bench--selection-label (plist-get result :sample)))
       (if (equal (plist-get result :mode) "B")
           (format "| Other declarations | %d, %d of them wrong |\n" (plist-get result :other)
                   (length (plist-get result :broken)))
         "")
       (format "| Lean | %s |\n| Library | %s |\n| Commit | %s |\n| Time | %d s |\n"
               (plist-get result :lean) (plist-get result :library)
               (or (plist-get result :commit) "part of the Lean toolchain")
               (plist-get result :seconds))
       (table "Failed theorems" (plist-get result :failures))
       (table "Other wrong declarations" (plist-get result :broken))))))

(provide 'tel-bench)
;;; tel-bench.el ends here
