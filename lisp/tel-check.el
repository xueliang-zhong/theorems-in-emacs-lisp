;;; tel-check.el --- Run Lean and report in Elisp terms -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; A file is proved when Lean compiles it and lean/Verify.lean
;; accepts the result.  Theorems that fail are replaced by sorry and the
;; file is compiled again, so one failure does not hide the state of the
;; others.

;;; Code:

(require 'cl-lib)
(require 'pp)
(require 'tel-read)
(require 'tel)

(defconst tel-root
  (file-name-directory
   (directory-file-name (file-name-directory (or load-file-name buffer-file-name))))
  "The directory that holds bin/, lisp/ and lean/.")

(defconst tel-allowed-axioms '("propext" "Classical.choice" "Quot.sound")
  "Axioms a proved theorem may use.")

(define-error 'tel-tool-error "Tool error")

;;;; Running Lean

(defun tel-toolchain ()
  "Return the pinned toolchain, such as leanprover/lean4:v4.36.0."
  (with-temp-buffer
    (insert-file-contents (expand-file-name "lean/lean-toolchain" tel-root))
    (string-trim (buffer-string))))

(defun tel-lean-version ()
  "Return the pinned Lean version."
  (cadr (split-string (tel-toolchain) ":v")))

(defmacro tel--with-lean (&rest body)
  "Evaluate BODY with the pinned toolchain selected."
  (declare (indent 0))
  `(let ((process-environment
          (append (list (concat "ELAN_TOOLCHAIN=" (tel-toolchain))
                        (concat "LEAN_PATH="
                                (expand-file-name "lean/.lake/build/lib/lean" tel-root)
                                (if-let* ((p (getenv "LEAN_PATH"))) (concat ":" p) "")))
                  process-environment))
         (coding-system-for-read 'utf-8-unix)
         (coding-system-for-write 'utf-8-unix))
     ,@body))

(defun tel--call (dir input program &rest args)
  "Run PROGRAM with ARGS in DIR, with the string INPUT on standard input.
Return (STATUS STDOUT STDERR)."
  (tel--with-lean
    (let ((default-directory (file-name-as-directory dir))
          (err-file (make-temp-file "tel-err")))
      (unwind-protect
          (with-temp-buffer
            (when input (insert input))
            (let ((status
                   (condition-case nil
                       (apply #'call-process-region (point-min) (point-max)
                              program t (list t err-file) nil args)
                     (file-missing
                      (signal 'tel-tool-error
                              (list (format "cannot find %s; install the Lean toolchain %s"
                                            program (tel-toolchain))))))))
              (list status (buffer-string)
                    (with-temp-buffer (insert-file-contents err-file)
                                      (buffer-string)))))
        (delete-file err-file)))))

(defun tel--json-lines (text)
  "Parse each line of TEXT that holds a JSON object."
  (cl-loop for line in (split-string text "\n" t)
           when (string-prefix-p "{" line)
           collect (json-parse-string line :object-type 'plist :array-type 'list
                                      :null-object nil :false-object nil)))

(defun tel--compile (dir source &optional severity)
  "Compile the Lean text SOURCE in DIR and return Lean's error messages.
If SEVERITY is non-nil, return (ERRORS . MESSAGES) with the messages of
that severity as well."
  (make-directory dir t)
  (let ((coding-system-for-write 'utf-8-unix))
    (write-region source nil (expand-file-name "TelFile.lean" dir) nil 'silent))
  (pcase-let* ((`(,status ,out ,err)
                (tel--call dir nil "lean" "--json" "-o" "TelFile.olean" "TelFile.lean"))
               (messages (tel--json-lines out))
               (select (lambda (wanted)
                         (cl-remove wanted messages :test-not #'equal
                                    :key (lambda (m) (plist-get m :severity)))))
               (errors (funcall select "error")))
    (unless (or (eql status 0) errors)
      (signal 'tel-tool-error (list (format "lean failed: %s" (string-trim (concat err out))))))
    (if severity (cons errors (funcall select severity)) errors)))

(defun tel--lake-build (target)
  "Build TARGET of the Lean project that comes with tel."
  (pcase-let ((`(,status ,out ,err)
               (tel--call (expand-file-name "lean" tel-root) nil "lake" "build" target)))
    (unless (eql status 0)
      (signal 'tel-tool-error (list (format "lake build %s failed: %s%s" target out err))))))

(defun tel--executable (target &rest sources)
  "Return the program TARGET, building it if any of SOURCES is newer."
  (let ((program (expand-file-name (concat "lean/.lake/build/bin/" target) tel-root)))
    (when (cl-some (lambda (f) (file-newer-than-file-p
                                (expand-file-name (concat "lean/" f) tel-root) program))
                   (append '("lean-toolchain" "lakefile.toml") sources))
      (tel--lake-build target)
      ;; Lake leaves the file alone when nothing relevant changed.
      (when (file-exists-p program) (set-file-times program)))
    program))

(defun tel--build-library (imports)
  "Build the Lean library of this project if IMPORTS mention it."
  (when (cl-some (lambda (i) (string-match-p "\\_<Tel\\." i)) imports)
    (tel--lake-build "Tel")))

;;;; Checking

;; A result is a plist with :file, :exit, :theorems and :diagnostics.
;; A theorem is a plist with :name, :status, :line, :column and :axioms.
;; Its status is proved, failed, incomplete or unchecked.
;; A diagnostic is a plist with :line, :column, :severity, :name, :message.

(defun tel--diagnostic (program pos name message &optional severity)
  "Return a diagnostic about NAME at POS in PROGRAM, saying MESSAGE.
POS is a buffer position or (LINE . COLUMN)."
  (pcase-let ((`(,line . ,column) (if (consp pos) pos (tel--line-col program pos))))
    (list :line line :column column :severity (or severity "error")
          :name (and name (symbol-name name)) :message message)))

(defun tel--grind-hint (text)
  "Return a hint when a failed grind TEXT enumerated too many cases."
  (declare (ftype (function (string) (or null string))))
  (when (string-match-p "grind.*failed" text)
    (let ((cases (cl-count-if
                  (lambda (line) (string-prefix-p "case grind" (string-trim-left line)))
                  (split-string text "\n"))))
      (when (>= cases 4)
        (format "grind explored %d cases; split with (cases ...) or (by-cases ...) first"
                cases)))))
(tel-declare tel--grind-hint ((text string)) (or null string))

(tel-theorem grind-hint-nonmatching ((text string))
  :prop (implies (not (string-match-p "grind.*failed" text))
                 :then (null (tel--grind-hint text)))
  :by ((intro h) (unfold tel--grind-hint) (simp h)))

(defun tel--lean-diagnostic (program origins message)
  "Return (ITEM . DIAGNOSTIC) for the Lean MESSAGE, located by ORIGINS."
  (let* ((at (plist-get message :pos))
         (origin (or (aref origins (min (1- (plist-get at :line))
                                        (1- (length origins))))
                     (cl-find-if #'identity origins :from-end t
                                 :end (min (plist-get at :line) (length origins)))))
         (item (car origin)))
    (cons item
          (tel--diagnostic
           program
           (if origin (tel-origin-position program origin (plist-get at :column))
             '(1 . 1))
           (and item (tel-item-name item))
           (or (nth 3 origin)
               (let ((text (tel--without-namespace
                            (string-trim
                             ;; The goal says more than grind's own account.
                             (car (split-string (plist-get message :data)
                                                "^ *\\[grind\\] Goal diagnostics")))
                            tel-namespace)))
                 (cond
                  ((and (stringp (nth 4 origin))
                        (string-match-p "maximum \\(?:number of heartbeats\\|recursion depth\\)"
                                        text))
                   (concat (nth 4 origin) "\n" text))
                  ((tel--grind-hint text)
                   (concat text "\n" (tel--grind-hint text)))
                  (t text))))))))

(defun tel--theorems (program)
  "Return the theorem items of PROGRAM."
  (cl-remove 'theorem (tel-program-items program) :key #'tel-item-kind :test-not #'eq))

(defun tel--verify (dir program)
  "Verify the compiled PROGRAM in DIR.
Return an alist of (NAME PROBLEM AXIOMS)."
  (let ((names (cl-loop for item in (tel-program-items program)
                        when (eq (tel-item-kind item) 'theorem)
                        collect (symbol-name (tel-item-name item))
                        end
                        append (cl-loop for i from 1 to (length (tel-item-sides item))
                                        collect (tel-side-name (symbol-name (tel-item-name item)) i)))))
    (pcase-let* ((lean-names
                  (mapcar (lambda (name)
                            (if (string-prefix-p "tel-side:" name)
                                name
                              (tel--plain-lean-name (tel-lean-name (intern name)))))
                          names))
                 (`(,status ,out ,err)
                  (tel--call dir (concat (string-join lean-names "\n") "\n")
                             (tel--executable "tel-verify" "Verify.lean")
                             (tel-lean-version) tel-namespace
                             (expand-file-name "main" dir)
                             (expand-file-name "ref" dir)))
                 (reports (tel--json-lines out)))
      (unless (and (eql status 0) (= (length reports) (length names)))
        (signal 'tel-tool-error
                (list (format "verification failed: %s" (string-trim (concat err out))))))
      (cl-loop for name in names for r in reports
               collect (list name (tel--without-namespace (plist-get r :problem) tel-namespace)
                             (mapcar (lambda (a) (tel--without-namespace a tel-namespace))
                                     (plist-get r :axioms)))))))

(defun tel--without-namespace (text namespace)
  "Return the Lean TEXT with the NAMESPACE prefix removed."
  (declare (ftype (function ((or null string) string) (or null string))))
  (and text (string-replace (concat namespace ".") "" text)))
(tel-declare tel--without-namespace
  ((text (or null string)) (namespace string)) (or null string))

(tel-theorem without-namespace-nil ((namespace string))
  :prop (null (tel--without-namespace nil namespace))
  :by (simp tel--without-namespace))

(defun tel--plain-lean-name (lean)
  "Return the Lean name LEAN without French quotes."
  (declare (ftype (function (string) string)))
  (string-replace "»" "" (string-replace "«" "" lean)))
(tel-declare tel--plain-lean-name ((lean string)) string)

(defun tel--disallowed (axioms)
  "Return those of AXIOMS that are not in `tel-allowed-axioms'."
  (declare (ftype (function (list) list)))
  (seq-remove (lambda (a) (member a tel-allowed-axioms)) axioms))

(tel-declare tel--disallowed ((axioms (list string))) (list string))

(tel-theorem disallowed-members ((a string) (axioms (list string)))
  :prop (iff (member a (tel--disallowed axioms))
             (and (member a axioms)
                  (not (member a tel-allowed-axioms))))
  :by ((unfold tel--disallowed) (grind seq-remove)))

(defun tel--axiom-problem (problem axioms)
  "Return what is wrong with a theorem, given the verifier's PROBLEM, if any,
and the AXIOMS that the theorem uses.  Return nil if nothing is."
  (declare (ftype (function ((or null string) list) (or null string))))
  (cond (problem problem)
        ((member "sorryAx" axioms) "incomplete: the proof depends on sorry")
        ((tel--disallowed axioms)
         (concat "uses axioms that are not allowed: "
                 (string-join (tel--disallowed axioms) ", ")))))

(tel-declare tel--axiom-problem ((problem (or null string)) (axioms (list string)))
  (or null string))

;; What a pass rests on: tel accepts a theorem only if every axiom that it
;; uses is one of Lean's standard three.
(tel-theorem accepted-means-allowed ((axioms (list string)))
  :prop (implies (null (tel--axiom-problem nil axioms))
                 :then (∀ ((a string)) (implies (member a axioms) :then (member a tel-allowed-axioms))))
  :by ((intro h a m) (unfold tel--axiom-problem tel--disallowed :at h) (grind)))

;; In particular a proof with sorry is never accepted.
(tel-theorem sorry-is-refused ((problem (or null string)) (axioms (list string)))
  :prop (implies (member "sorryAx" axioms) :then (tel--axiom-problem problem axioms))
  :by ((intro m) (unfold tel--axiom-problem) (grind)))

;; And the verifier's own word is never overruled.
(tel-theorem problem-stands ((problem string) (axioms (list string)))
  :prop (equal (tel--axiom-problem problem axioms) problem)
  :by (simp tel--axiom-problem))

(tel-theorem problem-returned ((problem (or null string)) (axioms (list string)))
  :prop (implies problem :then (equal (tel--axiom-problem problem axioms) problem))
  :by ((intro h) (unfold tel--axiom-problem) (simp h)))

;; The other way: a theorem on the standard axioms is accepted.
(tel-theorem allowed-is-accepted ((axioms (list string)))
  :prop (implies (∀ ((a string)) (implies (member a axioms) :then (member a tel-allowed-axioms)))
                 :then (null (tel--axiom-problem nil axioms)))
  :by ((intro h) (unfold tel--axiom-problem tel--disallowed)
       (have no-sorry (not (member "sorryAx" axioms)) :by ((intro m) (have k :from (h "sorryAx" m)) (simp :at k)))
       (simp no-sorry) (grind seq-remove)))


(tel-theorem allowed-not-disallowed ((a string) (axioms (list string)))
  :prop (implies (member a tel-allowed-axioms)
                 :then (not (member a (tel--disallowed axioms))))
  :by ((intro h) (have dm :from (disallowed-members a axioms)) (grind)))

(tel-theorem absent-not-disallowed ((a string) (axioms (list string)))
  :prop (implies (not (member a axioms))
                 :then (not (member a (tel--disallowed axioms))))
  :by ((intro h) (have dm :from (disallowed-members a axioms)) (grind)))

(tel-theorem sorry-problem ((axioms (list string)))
  :prop (implies (member "sorryAx" axioms)
                 :then (not (null (tel--axiom-problem nil axioms))))
  :by ((intro h) (unfold tel--axiom-problem) (simp h)))

(defun tel--judge (problem axioms)
  "Return what is wrong with a theorem, given PROBLEM and AXIOMS."
  (declare (ftype (function ((or null string) list) (or null string))))
  (tel--axiom-problem problem axioms))
(tel-declare tel--judge ((problem (or null string)) (axioms (list string)))
  (or null string))

(tel-theorem judge-is-axiom-problem ((problem (or null string)) (axioms (list string)))
  :prop (equal (tel--judge problem axioms)
               (tel--axiom-problem problem axioms))
  :by (simp tel--judge))

(defun tel--check-in (dir program)
  "Check PROGRAM, using DIR for generated files.
Return (STATUSES . DIAGNOSTICS); STATUSES maps items to (STATUS . AXIOMS)."
  (let ((ref (expand-file-name "ref" dir)) (main (expand-file-name "main" dir))
        (statuses nil) (diagnostics nil) (broken nil) (done nil) (holes nil))
    (cl-labels
        ((run (where omit)
           (pcase-let* ((`(,text . ,origins) (tel-generate program omit))
                        (`(,errors . ,infos) (tel--compile where text "information")))
             ;; The goals at holes, from the last run that had them.
             (setq holes
                   (cl-loop for m in infos
                            for line = (plist-get (plist-get m :pos) :line)
                            for origin = (and (<= 1 line (length origins)) (aref origins (1- line)))
                            when (eq (nth 4 origin) 'hole)
                            collect (let ((d (cdr (tel--lean-diagnostic program origins m))))
                                      (plist-put (plist-put d :severity "note") :message
                                                 (concat "the goal here:\n" (plist-get d :message))))))
             (mapcar (lambda (m) (tel--lean-diagnostic program origins m)) errors)))
         ;; Items whose proofs, or side conditions, can be left out.
         (provable-p (item) (and item (memq (tel-item-kind item) '(theorem declare))))
         (side-problem (item reports)
           (cl-loop for i from 1 to (length (tel-item-sides item))
                    thereis (tel--judge (nth 1 (assoc (tel-side-name (symbol-name (tel-item-name item)) i) reports))
                                       (nth 2 (assoc (tel-side-name (symbol-name (tel-item-name item)) i) reports)))))
         (note (found)
           (dolist (f found)
             (cl-pushnew (cdr f) diagnostics :test #'equal)
             (when (provable-p (car f))
               (setf (alist-get (car f) statuses) '(failed))))))
      (tel--build-library (tel-imports program))
      ;; Without proofs, any error is in a statement or a definition.
      (let ((found (run ref t)))
        (when found (note found) (setq broken t done t)))
      (while (not done)
        (let* ((omit (mapcar #'car statuses))
               (found (run main omit))
               (new (cl-remove-if (lambda (f) (or (not (provable-p (car f)))
                                                  (assq (car f) statuses)))
                                  found)))
          (note found)
          (cond ((null found) (setq done t))
                ;; An error outside the proofs that omitting cannot remove.
                ((null new) (setq broken t done t)))))
      (unless broken
        (let ((reports (tel--verify dir program)))
          (dolist (item (tel-program-items program))
            (when-let* (((eq (tel-item-kind item) 'declare))
                        ((not (assq item statuses)))
                        (problem (side-problem item reports)))
              (push (tel--diagnostic program (tel-item-pos item)
                                     (tel-item-name item) problem)
                    diagnostics)))
          (dolist (item (tel--theorems program))
            (let* ((name (symbol-name (tel-item-name item)))
                   (report (assoc name reports))
                   (problem (or (tel--judge (nth 1 report) (nth 2 report))
                           (side-problem item reports))))
              (cond
               ((assq item statuses))
               ((null (tel-item-proof item)) (push (list item 'incomplete) statuses))
               (problem
                (push (cons item (cons (if (string-prefix-p "incomplete" problem)
                                           'incomplete 'failed)
                                       (nth 2 report)))
                      statuses)
                (push (tel--diagnostic program (tel-item-pos item)
                                       (tel-item-name item) problem)
                      diagnostics))
               (t (push (cons item (cons 'proved (nth 2 report))) statuses)))))))
      (cons statuses (append holes diagnostics)))))

(defun tel--insert-keyed (item sorted)
  "Insert ITEM into SORTED by its (LINE . COLUMN) key, stably."
  (declare (ftype (function (cons list) list)))
  (if (null sorted) (list item)
    (let ((key (car item)) (other (car (car sorted))))
      (if (or (< (car key) (car other))
              (and (= (car key) (car other)) (< (cdr key) (cdr other))))
          (cons item sorted)
        (cons (car sorted) (tel--insert-keyed item (cdr sorted)))))))
(tel-declare tel--insert-keyed
  ((item (cons (cons nat nat) a)) (sorted (list (cons (cons nat nat) a))))
  (list (cons (cons nat nat) a))
  :types (a) :termination-by (length sorted))

(defun tel--sort-keyed-1 (items sorted)
  "Insert ITEMS into SORTED by their keys, stably."
  (declare (ftype (function (list list) list)))
  (if (null items) sorted
    (tel--sort-keyed-1 (cdr items) (tel--insert-keyed (car items) sorted))))
(tel-declare tel--sort-keyed-1
  ((items (list (cons (cons nat nat) a))) (sorted (list (cons (cons nat nat) a))))
  (list (cons (cons nat nat) a))
  :types (a) :termination-by (length items))

(defun tel--sort-keyed (items)
  "Return ITEMS, pairs of (LINE . COLUMN) key and value, sorted stably."
  (declare (ftype (function (list) list)))
  (tel--sort-keyed-1 items nil))
(tel-declare tel--sort-keyed
  ((items (list (cons (cons nat nat) a))))
  (list (cons (cons nat nat) a))
  :types (a))

(tel-theorem sort-keyed-empty ()
  :prop (null (tel--sort-keyed (the (list (cons (cons nat nat) nat)) nil)))
  :by ((unfold tel--sort-keyed tel--sort-keyed-1) (simp)))



(defun tel--result (program statuses diagnostics)
  "Assemble the result for PROGRAM from STATUSES and DIAGNOSTICS."
  (let* ((theorems
          (mapcar (lambda (item)
                    (let ((status (cdr (assq item statuses)))
                          (at (tel--line-col program (tel-item-pos item))))
                      (list :name (symbol-name (tel-item-name item))
                            :status (symbol-name (or (car status) 'unchecked))
                            :line (car at) :column (cdr at)
                            :axioms (vconcat (cdr status)))))
                  (tel--theorems program)))
         (incomplete
          (cl-loop for item in (tel--theorems program)
                   unless (tel-item-proof item)
                   collect (tel--diagnostic program (tel-item-pos item)
                                            (tel-item-name item)
                                            "incomplete: no :by proof"))))
    (list :file (tel-program-file program)
          :exit (cond ((tel-program-errors program) 2)
                      ((or diagnostics incomplete) 1)
                      (t 0))
          :theorems theorems
          :diagnostics (mapcar #'cdr
                 (tel--sort-keyed
                  (mapcar (lambda (d) (cons (cons (plist-get d :line) (plist-get d :column)) d))
                          (append diagnostics incomplete)))))))

(defun tel-check-program (program)
  "Check PROGRAM and return a result plist."
  (cond
   ((tel-program-errors program)
    (tel--result program nil
                 (cl-loop for (pos . message) in (tel-program-errors program)
                          collect (tel--diagnostic program pos nil message))))
   ((null (tel-program-items program)) (tel--result program nil nil))
   (t (let ((dir (make-temp-file "tel" t)))
        (unwind-protect
            (pcase-let ((`(,statuses . ,diagnostics) (tel--check-in dir program)))
              (tel--result program statuses diagnostics))
          (delete-directory dir t))))))

(defun tel-check-file (file)
  "Check FILE and return a result plist."
  (tel-check-program (tel-read-file file)))

;;;; Comparing statements with a Git revision

(defun tel--specification (item)
  "Return the part of ITEM that a person has to review: all but the proof."
  (pcase (tel-item-kind item)
    ('theorem (let ((form (tel-item-form item)))
                (append (seq-take form 3)
                        (list :prop (plist-get (nthcdr 3 form) :prop)))))
    (_ (tel-item-form item))))

(defun tel--specifications (program)
  "Return an alist of (KEY . ITEM) for PROGRAM.
Raw Lean forms have no name, so their text is the key."
  (cl-loop for item in (tel-program-items program)
           collect (cons (if (eq (tel-item-kind item) 'lean)
                             (cons 'lean (tel-item-text item))
                           (cons (tel-item-kind item) (tel-item-name item)))
                         item)))

(defun tel--git-show (file revision)
  "Return the contents of FILE at REVISION, or nil if it did not exist."
  (let ((default-directory (file-name-directory (expand-file-name file)))
        (name (concat "./" (file-name-nondirectory file))))
    (cl-flet ((git (&rest args)
                (with-temp-buffer
                  (let ((coding-system-for-read 'utf-8))
                    (cons (apply #'call-process "git" nil '(t nil) nil args)
                          (buffer-string))))))
      (unless (eql 0 (car (git "rev-parse" "--verify" "--quiet" "--end-of-options"
                               (concat revision "^{commit}"))))
        (signal 'tel-tool-error (list (format "no Git revision %s" revision))))
      (unless (string-empty-p (cdr (git "ls-tree" "--name-only" revision "--" name)))
        (let ((result (git "show" (concat revision ":" name))))
          (unless (eql 0 (car result))
            (signal 'tel-tool-error (list (format "git cannot show %s at %s" file revision))))
          (cdr result))))))

(defun tel-statement-changes (program old-text revision)
  "Compare PROGRAM with OLD-TEXT, the same file at REVISION.
Return diagnostics for every statement, declaration or raw Lean form
that was added, changed or removed."
  (let* ((old-program (with-current-buffer (generate-new-buffer " *tel old*" t)
                        (insert (or old-text ""))
                        (tel-read-buffer (tel-program-file program))))
         (old (tel--specifications old-program))
         (new (tel--specifications program))
         (changes nil))
    (cl-flet ((note (pos item fmt &rest args)
                (push (tel--diagnostic program pos (and item (tel-item-name item))
                                       (apply #'format fmt args) "note")
                      changes)))
      (pcase-dolist (`(,_ . ,message) (tel-program-errors old-program))
        (note 1 nil "%s has a form that cannot be compared: %s" revision message))
      (pcase-dolist (`(,key . ,item) new)
        (let ((before (cdr (assoc key old))))
          (cond
           ((null before)
            (note (tel-item-pos item) item "added since %s: %S" revision
                  (tel--specification item)))
           ((not (equal (tel--specification before) (tel--specification item)))
            (note (tel-item-pos item) item "changed since %s:\nold: %S\nnew: %S"
                  revision (tel--specification before) (tel--specification item))))))
      (pcase-dolist (`(,key . ,item) old)
        (unless (assoc key new)
          (note 1 item "removed since %s: %S" revision (tel--specification item)))))
    (nreverse changes)))

(defun tel-add-statement-changes (result program revision)
  "Add to RESULT what changed in the statements of PROGRAM since REVISION."
  (plist-put result :changes
             (tel-statement-changes
              program (tel--git-show (tel-program-file program) revision) revision)))

;;;; Proof obligations

;; Obligations are read from the translation IR without running Lean:
;; every theorem, the side conditions that translation requires, and
;; the termination measure of each recursive declaration.

(defun tel--obligation-at (program pos kind name &rest fields)
  "Return an obligation plist for PROGRAM at POS.
KIND and NAME describe it; FIELDS are additional plist entries."
  (pcase-let ((`(,line . ,column) (tel--line-col program pos)))
    (append (list :kind kind :name (symbol-name name)
                  :line line :column column)
            fields)))

(defun tel--theorem-names (program)
  "Return the names of the theorems of PROGRAM."
  (cl-loop for item in (tel-program-items program)
           when (eq (tel-item-kind item) 'theorem)
           collect (tel-item-name item)))

(defun tel--using-support (item theorem-names)
  "Return (THEOREMS . OTHER-FACTS) from the :using facts of ITEM.
THEOREMS are names of theorems in THEOREM-NAMES, as strings;
OTHER-FACTS are pretty source texts of the remaining facts."
  (let (theorems others)
    (dolist (fact (tel-item-using-facts item))
      (let* ((head (if (consp fact) (car-safe fact) fact))
             (name (and (symbolp head) (bare-symbol head))))
        (if (and name (memq name theorem-names))
            (cl-pushnew (symbol-name name) theorems :test #'equal)
          (push (string-trim (pp-to-string fact)) others))))
    (cons (nreverse theorems) (nreverse others))))

(defun tel--obligation-support (item theorem-names)
  "Return support fields for a side condition or termination of ITEM.
THEOREM-NAMES are the theorems of the same program."
  (let* ((facts (tel-item-using-facts item))
         (split (tel--using-support item theorem-names)))
    (list :support (if facts "using" "auto")
          :theorems (vconcat (car split))
          :other-facts (vconcat (cdr split)))))

(defun tel--obligations-of-item (program item theorem-names)
  "Return the proof obligations of ITEM in PROGRAM.
THEOREM-NAMES are the theorem names of PROGRAM."
  (let* ((name (tel-item-name item))
         (kind (tel-item-kind item))
         (support (tel--obligation-support item theorem-names))
         (sides
          (cl-loop for side in (tel-item-sides item)
                   for index from 1
                   collect (append
                            (tel--obligation-at
                             program (tel-side-pos side)
                             "side-condition" name
                             :origin (if (eq kind 'declare)
                                         "implicit-declaration"
                                       "inside-theorem")
                             :index index
                             :message (tel-side-message side)
                             :statement (tel-side-statement side))
                            support))))
    (pcase kind
      ('declare
       (append
        (when (tel-item-termination item)
          (list (append
                 (tel--obligation-at
                  program (tel-item-pos item)
                  "termination" name
                  :origin "implicit-declaration"
                  :message "recursive calls must decrease"
                  :statement (caar (tel-item-termination item)))
                 support)))
        sides))
      ('theorem
       (let ((given (and (tel-item-proof item) t)))
         (append
          (list (tel--obligation-at
                 program (tel-item-pos item)
                 "theorem" name
                 :origin "theorem"
                 :status (if given "proof-given" "proof-missing")
                 :message (if given "proof given" "proof missing (add :by)")
                 :statement (string-trim
                             (pp-to-string (tel--specification item)))))
          sides)))
      (_ nil))))

(defun tel--source-defuns (program)
  "Return (NAME POS ARGLIST) for each top-level defun of PROGRAM."
  (with-current-buffer (tel-program-buffer program)
    (save-excursion
      (let ((symbols-with-pos-enabled t))
        (cl-loop for (pos . form) in (tel--read-forms)
                 when (and (eq (car-safe form) 'defun)
                           (symbolp (car-safe (cdr form)))
                           (cadr form))
                 collect (list (bare-symbol (cadr form)) pos
                               (tel--bare (nth 2 form))))))))

(defun tel--unannotated-obligations (program)
  "Return obligations for the defuns of PROGRAM without a tel-declare."
  (let ((declared (cl-loop for item in (tel-program-items program)
                           when (eq (tel-item-kind item) 'declare)
                           collect (tel-item-name item)))
        out)
    (pcase-dolist (`(,name ,pos ,arglist) (tel--source-defuns program))
      (unless (memq name declared)
        (push (tel--obligation-at
               program pos "function" name
               :origin "unannotated-function"
               :status "no-tel-declare"
               :message "no tel-declare: not translated or covered by any tel-theorem"
               :statement (string-trim
                           (pp-to-string (list 'defun name arglist))))
              out)))
    (nreverse out)))

(defun tel-obligations (program)
  "Return the proof obligations of PROGRAM in source order.
Each obligation is a plist with :kind, :name, :origin, :line, :column,
:message and :statement.  :origin is \"theorem\" for a tel-theorem,
\"inside-theorem\" for a side condition of its statement,
\"implicit-declaration\" for a side condition or termination condition
of a tel-declare that no tel-theorem states, and
\"unannotated-function\" for a top-level defun without a tel-declare.
A theorem also has :status, and a side condition has :index.  Side
conditions and termination conditions have :support (\"auto\" or
\"using\"), :theorems naming the :using theorems that support them,
and :other-facts for :using facts that are not theorems."
  (let ((theorem-names (tel--theorem-names program))
        out)
    (dolist (item (tel-program-items program))
      (setq out (append out (tel--obligations-of-item program item theorem-names))))
    (append out (tel--unannotated-obligations program))))

(defun tel-obligations-result (program)
  "Return the obligations result plist for PROGRAM."
  (let* ((errors (tel-program-errors program))
         (diagnostics
          (cl-loop for (pos . message) in errors
                   collect (tel--diagnostic program pos nil message))))
    (list :file (tel-program-file program)
          :exit (if errors 2 0)
          :diagnostics (mapcar #'cdr
                      (tel--sort-keyed
                       (mapcar (lambda (d) (cons (cons (plist-get d :line) (plist-get d :column)) d))
                               diagnostics)))
          :obligations (vconcat (unless errors (tel-obligations program))))))

(defun tel--print-indented-text (text)
  "Print TEXT with its lines indented for a proof obligation."
  (dolist (line (split-string text "\n"))
    (princ (format "  %s\n" line))))

(defun tel--obligation-support-text (support theorems others)
  "Return how SUPPORT, THEOREMS and OTHERS describe an obligation."
  (declare (ftype (function (string list list) string)))
  (if (not (equal support "using"))
      "handled by automatic tactic"
    (cond
     ((and (consp theorems) (consp others))
      (format "supported by :using theorem%s %s and other fact%s %s"
              (if (= (length theorems) 1) "" "s") (string-join theorems ", ")
              (if (= (length others) 1) "" "s") (string-join others ", ")))
     ((consp theorems)
      (format "supported by :using theorem%s %s"
              (if (= (length theorems) 1) "" "s") (string-join theorems ", ")))
     ((consp others)
      (format "supported by :using fact%s %s"
              (if (= (length others) 1) "" "s") (string-join others ", ")))
     (t "via :using"))))
(tel-declare tel--obligation-support-text
  ((support string) (theorems (list string)) (others (list string))) string)

(tel-theorem obligation-support-auto ((theorems (list string)) (others (list string)))
  :prop (equal (tel--obligation-support-text "auto" theorems others)
               "handled by automatic tactic")
  :by (simp tel--obligation-support-text))

(tel-theorem obligation-support-one-theorem ((name string))
  :prop (equal (tel--obligation-support-text "using" (list name) nil)
               (concat "supported by :using theorem " name))
  :by (simp tel--obligation-support-text))

(tel-theorem obligation-support-theorem-and-fact ((name string) (fact string))
  :prop (equal (tel--obligation-support-text "using" (list name) (list fact))
               (concat "supported by :using theorem " name
                       " and other fact" " " fact))
  :by (simp tel--obligation-support-text))

(tel-theorem obligation-support-other-fact ((fact string))
  :prop (equal (tel--obligation-support-text "using" nil (list fact))
               (concat "supported by :using fact " fact))
  :by (simp tel--obligation-support-text))

(tel-theorem obligation-support-two-theorems ((a string) (b string))
  :prop (equal (tel--obligation-support-text "using" (list a b) nil)
               (concat "supported by :using theorems " (concat a ", " b)))
  :by (simp tel--obligation-support-text))

(defun tel-print-obligations (result)
  "Print the proof obligations of the file in RESULT."
  (dolist (d (plist-get result :diagnostics))
    (princ (format "%s:%d:%d: %s: %s%s\n"
                   (plist-get result :file) (plist-get d :line) (plist-get d :column)
                   (plist-get d :severity)
                   (if-let* ((name (plist-get d :name))) (concat name ": ") "")
                   (plist-get d :message))))
  (let ((obligations (append (plist-get result :obligations) nil)))
    (dolist (o obligations)
      (let ((at (format "%s:%d:%d: obligation: %s: "
                        (plist-get result :file)
                        (plist-get o :line) (plist-get o :column)
                        (plist-get o :name)))
            (support (tel--obligation-support-text
                      (plist-get o :support)
                      (append (plist-get o :theorems) nil)
                      (append (plist-get o :other-facts) nil))))
        (pcase (plist-get o :origin)
          ("implicit-declaration"
           (pcase (plist-get o :kind)
             ("termination"
              (princ (format "%simplicit termination (not a tel-theorem; %s): %s\n"
                             at support (plist-get o :message))))
             (_
              (princ (format "%simplicit side condition %d (not a tel-theorem; %s): %s\n"
                             at (plist-get o :index) support (plist-get o :message))))))
          ("inside-theorem"
           (princ (format "%sinside-theorem side condition %d (%s): %s\n"
                          at (plist-get o :index) support (plist-get o :message))))
          ("unannotated-function"
           (princ (format "%sunannotated function: %s\n" at (plist-get o :message))))
          (_
           (princ (format "%sexplicit theorem: %s\n" at (plist-get o :message)))))
        (tel--print-indented-text (or (plist-get o :statement) ""))))
    (unless (plist-get result :diagnostics)
      (let* ((by-origin (lambda (origin &optional kind)
                         (cl-count-if
                          (lambda (o)
                            (and (equal (plist-get o :origin) origin)
                                 (or (null kind)
                                     (equal (plist-get o :kind) kind))))
                          obligations)))
            (theorems (cl-count "theorem" obligations :key (lambda (o) (plist-get o :kind))
                                :test #'equal))
            (missing (cl-count "proof-missing" obligations :key (lambda (o) (plist-get o :status))
                               :test #'equal))
            (inside (funcall by-origin "inside-theorem"))
            (implicit (funcall by-origin "implicit-declaration"))
            (implicit-sides (funcall by-origin "implicit-declaration" "side-condition"))
            (implicit-terminations (funcall by-origin "implicit-declaration" "termination"))
            (automatic (cl-count-if
                        (lambda (o)
                          (and (equal (plist-get o :origin) "implicit-declaration")
                               (equal (plist-get o :support) "auto")))
                        obligations))
            (via-using (- implicit automatic))
            (unannotated (funcall by-origin "unannotated-function")))
        (princ (format (concat "%s: %d proof obligations: %d explicit theorems (%d missing proof), "
                               "%d theorem-internal side conditions, %d implicit declaration obligations "
                               "(%d side conditions, %d terminations; %d automatic tactic, %d via :using), "
                               "%d unannotated functions\n")
                       (plist-get result :file) (length obligations)
                       theorems missing inside implicit implicit-sides implicit-terminations
                       automatic via-using unannotated)))))
  nil)

;;;; Output

(defun tel--lean-escapes-in (form)
  "Return (POS . KIND) for each raw Lean escape in FORM.
KIND is `lean' for (lean \"...\"), `by-lean' for a `:by-lean' string,
and `tel-lean' for a top-level tel-lean form."
  (let (found)
    (cl-labels
        ((name (x) (and (or (symbolp x) (symbol-with-pos-p x)) (bare-symbol x)))
         (walk (x)
           (cond
            ((consp x)
             (let ((head-name (name (car x))))
               (unless (memq head-name '(quote function))
                 (cond
                  ((and (eq head-name 'lean) (consp (cdr x)) (stringp (cadr x)))
                   (push (cons (or (tel--find-pos x) tel--form-pos) 'lean) found))
                  ((eq head-name 'tel-lean)
                   (push (cons (or (tel--find-pos x) tel--form-pos) 'tel-lean) found))
                  (t
                   (let ((tail x))
                     (while (consp tail)
                       (when (and (eq (name (car tail)) :by-lean)
                                  (consp (cdr tail)) (stringp (cadr tail)))
                         (push (cons (or (tel--find-pos (car tail))
                                         (tel--find-pos (cadr tail))
                                         tel--form-pos)
                                     'by-lean)
                               found))
                       (walk (car tail))
                       (setq tail (cdr tail)))))))))
            ((vectorp x) (mapc #'walk x)))))
      (walk form))
    found))

(defun tel-lean-escapes (program)
  "Return (LINE COLUMN KIND) for each raw Lean escape in PROGRAM."
  (let (forms)
    (with-current-buffer (tel-program-buffer program)
      (save-excursion
        (goto-char (point-min))
        (setq forms (tel--read-forms))))
    (let (out)
      (dolist (entry (tel--lean-escapes-in (cons 'progn (mapcar #'cdr forms))))
        (pcase-let ((`(,line . ,column) (tel--line-col program (car entry))))
          (push (list line column (cdr entry)) out)))
      (sort out (lambda (a b)
                   (or (< (nth 0 a) (nth 0 b))
                       (and (= (nth 0 a) (nth 0 b)) (<= (nth 1 a) (nth 1 b)))))))))

(defun tel-print-lean-escapes (result escapes)
  "Print the raw Lean ESCAPES of the file in RESULT."
  (dolist (e escapes)
    (princ (format "%s:%d:%d: note: %s: raw Lean escape\n"
                   (plist-get result :file) (nth 0 e) (nth 1 e) (nth 2 e))))
  (princ (format "%s: %d raw Lean escape%s\n"
                 (plist-get result :file) (length escapes)
                 (if (= (length escapes) 1) "" "s")))
  nil)

(defun tel-print-result (result)
  "Print RESULT in compiler format."
  (dolist (d (append (plist-get result :diagnostics) (plist-get result :changes)))
    (princ (format "%s:%d:%d: %s: %s%s\n"
                   (plist-get result :file) (plist-get d :line) (plist-get d :column)
                   (plist-get d :severity)
                   (if-let* ((name (plist-get d :name))) (concat name ": ") "")
                   (string-replace "\n" "\n  " (plist-get d :message)))))
  (let ((theorems (plist-get result :theorems)))
    (princ (format "%s: %d of %d theorems proved\n" (plist-get result :file)
                   (cl-count "proved" theorems :test #'equal
                             :key (lambda (th) (plist-get th :status)))
                   (length theorems)))))

(defun tel-json (results)
  "Return RESULTS, a list of result plists, as JSON text."
  (cl-labels
      ((encode (x)
         (cond ((null x) :null)
               ((and (consp x) (keywordp (car x)))
                (cl-loop for (k v) on x by #'cddr
                         collect k
                         collect (if (memq k '(:theorems :diagnostics :changes :obligations))
                                     (vconcat (mapcar #'encode v))
                                   (encode v))))
               (t x))))
    (decode-coding-string
     (json-serialize (list :files (vconcat (mapcar #'encode results)))
                     :null-object :null)
     'utf-8)))

(provide 'tel-check)
;;; tel-check.el ends here
