;;; tel-core.el --- The core layer: kernel terms in Elisp -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; A core declaration is an ordinary s-expression, for example
;;
;;   (core-theorem imp-self :levels ()
;;     :type  (pi p (sort 0) (pi h (var 0) (var 1)))
;;     :value (lam p (sort 0) (lam h (var 0) (var 0))))
;;
;; `var' counts binders outwards from the variable.  Repeated subterms
;; are one shared object; `read' and `prin1' keep the sharing in the
;; standard #1= notation, and neither of them recurses in Emacs 29 and
;; later.  lean/CoreFormat.lean describes the format in full.

;;; Code:

(require 'bytecomp)
(require 'cl-lib)
(require 'tel-check)

(define-error 'tel-core-malformed "Malformed core declaration")

(defun tel-core--fail (fmt &rest args)
  "Signal that a declaration is malformed, as FMT and ARGS say."
  (signal 'tel-core-malformed (list (apply #'format fmt args))))

(defun tel-core--summary (x)
  "Print the outermost part of X."
  (let ((print-level 2) (print-length 4)) (prin1-to-string x)))

(defun tel-core--name-p (x)
  "Return non-nil if X is a name."
  (and x (symbolp x)))

(defun tel-core--check-level (level params)
  "Fail unless LEVEL is well formed over the level parameters PARAMS."
  (let ((stack (list level)))
    (while stack
      (let ((l (pop stack)))
        (cond ((natnump l))
              ((symbolp l)
               (unless (memq l params) (tel-core--fail "unknown level parameter %s" l)))
              ((and (eq (car-safe l) 'succ) (eql (proper-list-p l) 2))
               (push (nth 1 l) stack))
              ((and (memq (car-safe l) '(max imax)) (eql (proper-list-p l) 3))
               (push (nth 1 l) stack) (push (nth 2 l) stack))
              (t (tel-core--fail "malformed level %s" (tel-core--summary l))))))))

(defun tel-core-loose (term params &optional table)
  "Check TERM and return how many enclosing binders its variables need.
PARAMS are the level parameters.  TABLE, an `eq' hash table, remembers
the terms seen before, so shared terms are visited once.  The traversal
keeps its own stack because Lisp limits the depth of recursion."
  (let ((table (or table (make-hash-table :test #'eq)))
        (stack (list term)))
    (while stack
      (let ((e (car stack)))
        (if (gethash e table) (pop stack)
          (let ((head (car-safe e)) (size (proper-list-p e)) (value nil))
            ;; VALUE stays nil while a child still has to be visited.
            (cl-flet ((visit (child under)
                        ;; Return what CHILD needs outside UNDER binders.
                        (let ((n (gethash child table)))
                          (if n (max 0 (- n under))
                            (push child stack)
                            nil))))
              (cond
               ((and (eq head 'app) (eql size 3))
                (let ((f (visit (nth 1 e) 0)) (a (visit (nth 2 e) 0)))
                  (when (and f a) (setq value (max f a)))))
               ((and (eq head 'const) (>= (or size 0) 2) (tel-core--name-p (nth 1 e)))
                (dolist (l (cddr e)) (tel-core--check-level l params))
                (setq value 0))
               ((and (eq head 'var) (eql size 2) (natnump (nth 1 e)))
                (setq value (1+ (nth 1 e))))
               ((and (memq head '(lam pi)) (eql size 4) (tel-core--name-p (nth 1 e)))
                (let ((ty (visit (nth 2 e) 0)) (b (visit (nth 3 e) 1)))
                  (when (and ty b) (setq value (max ty b)))))
               ((and (eq head 'sort) (eql size 2))
                (tel-core--check-level (nth 1 e) params)
                (setq value 0))
               ((and (memq head '(let have)) (eql size 5) (tel-core--name-p (nth 1 e)))
                (let ((ty (visit (nth 2 e) 0)) (v (visit (nth 3 e) 0))
                      (b (visit (nth 4 e) 1)))
                  (when (and ty v b) (setq value (max ty v b)))))
               ((and (eq head 'lit) (eql size 2)
                     (or (natnump (nth 1 e)) (stringp (nth 1 e))))
                (setq value 0))
               ((and (eq head 'proj) (eql size 4) (tel-core--name-p (nth 1 e))
                     (natnump (nth 2 e)))
                (setq value (visit (nth 3 e) 0)))
               (t (tel-core--fail "malformed term %s" (tel-core--summary e)))))
            (when value
              (puthash e value table)
              (pop stack))))))
    (gethash term table)))

(defun tel-core-check (decl)
  "Fail unless DECL is a well-formed core declaration with closed terms.
This does not type-check anything; that is the kernel's work."
  (unless (proper-list-p decl)
    (tel-core--fail "not a declaration: %s" (tel-core--summary decl)))
  (let* ((kind (car decl))
         (named (memq kind '(core-axiom core-theorem core-opaque core-def)))
         (plist (if named (cddr decl) (cdr decl)))
         (params (plist-get plist :levels))
         (table (make-hash-table :test #'eq)))
    (cl-flet ((closed (term)
                (unless (eql 0 (tel-core-loose term params table))
                  (tel-core--fail "a variable has no binder in %s"
                                  (tel-core--summary term))))
              (name (x)
                (unless (tel-core--name-p x)
                  (tel-core--fail "expected a name, got %s" (tel-core--summary x)))))
      (unless (and (proper-list-p params) (cl-every #'tel-core--name-p params))
        (tel-core--fail "malformed :levels"))
      (cond
       (named
        (name (nth 1 decl))
        (closed (plist-get plist :type))
        (unless (eq kind 'core-axiom) (closed (plist-get plist :value)))
        (when (eq kind 'core-def)
          (let ((hints (plist-get plist :hints)))
            (unless (or (natnump hints) (memq hints '(opaque abbrev)))
              (tel-core--fail "malformed :hints")))))
       ((eq kind 'core-inductive)
        (unless (natnump (plist-get plist :params)) (tel-core--fail "malformed :params"))
        (pcase-dolist (`(,type-name ,type . ,constructors) (plist-get plist :types))
          (name type-name)
          (closed type)
          (pcase-dolist (`(,constructor ,type) constructors)
            (name constructor)
            (closed type))))
       ((equal decl '(core-quot)))
       (t (tel-core--fail "unknown declaration %s" (tel-core--summary kind)))))
    decl))

;;;; Reading and printing

(defmacro tel-core--with-syntax (&rest body)
  "Evaluate BODY with the printer and reader set up for the core format."
  (declare (indent 0))
  `(let ((print-circle t) (print-quoted nil) (print-escape-newlines t)
         (print-length nil) (print-level nil) (print-symbols-bare t)
         (integer-width (ash 1 24)))
     ,@body))

(defun tel-core-read (line)
  "Return the declaration in the text LINE."
  (car (read-from-string line)))

(defun tel-core-to-string (decl)
  "Return DECL as one line of text."
  (tel-core--with-syntax (prin1-to-string decl)))

(defun tel-core-filter ()
  "Copy core declarations from standard input to standard output.
Each one is read into its Elisp form, checked, and printed from that
form, one at a time.  One that fails is replaced by a core-error."
  (setq gc-cons-threshold (* 256 1024 1024))
  (mapc (lambda (f) (let ((byte-compile-warnings nil)) (byte-compile f)))
        '(tel-core-loose tel-core-check tel-core--check-level tel-core--name-p))
  (tel-core--with-syntax
    (condition-case nil
        (while t
          (let ((line (read-from-minibuffer "")))
            (prin1 (condition-case err (tel-core-check (tel-core-read line))
                     (error (list 'core-error nil (error-message-string err)))))
            (terpri)))
      (end-of-file nil))))

;;;; Lean

(defun tel-core--program ()
  "Return the Lean side of the core layer, building it if needed."
  (tel--executable "tel-core" "CoreFormat.lean" "CoreMain.lean"))

(defun tel-core-kernel-check (decls &optional module)
  "Send the core declarations DECLS to the kernel, on top of MODULE.
Return a list with \"ok\" or the reason for rejection for each."
  (pcase-let ((`(,status ,out ,err)
               (tel--call temporary-file-directory
                          (mapconcat (lambda (d)
                                       (concat (tel-core-to-string (tel-core-check d)) "\n"))
                                     decls "")
                          (tel-core--program) "kernel" (or module "Init.Prelude"))))
    (unless (eql status 0)
      (signal 'tel-tool-error (list (format "tel-core failed: %s" (string-trim err)))))
    (split-string out "\n" t)))

;;;; Round trips

(defun tel-core--pipeline-args (mode module prefix shard shards)
  "Return the export/import arguments of one round-trip pipeline."
  (declare (ftype (function (string string string natnum natnum) list)))
  (list mode module prefix (number-to-string shard) (number-to-string shards)))
(tel-declare tel-core--pipeline-args
  ((mode string) (module string) (prefix string) (shard nat) (shards nat))
  (list string))

(tel-theorem pipeline-args-shape
    ((mode string) (module string) (prefix string) (shard nat) (shards nat))
  :prop (and (equal (length (tel-core--pipeline-args mode module prefix shard shards)) 5)
             (equal (nth 0 (tel-core--pipeline-args mode module prefix shard shards)) mode)
             (equal (nth 1 (tel-core--pipeline-args mode module prefix shard shards)) module)
             (equal (nth 2 (tel-core--pipeline-args mode module prefix shard shards)) prefix)
             (equal (nth 3 (tel-core--pipeline-args mode module prefix shard shards))
                    (number-to-string shard))
             (equal (nth 4 (tel-core--pipeline-args mode module prefix shard shards))
                    (number-to-string shards)))
  :by ((unfold tel-core--pipeline-args) (simp)))

(defun tel-core-pipeline (mode module prefix shard shards &optional filter)
  "Return a shell command that sends theorems through Elisp and back.
MODE is \"isolated\" or \"rebuild\".  MODULE is imported, and theorems in
modules under PREFIX are selected; of these, every SHARDS-th starting at
SHARD.  FILTER replaces the Elisp stage, for tests."
  (let ((program (tel-core--program))
        (args (tel-core--pipeline-args mode module prefix shard shards)))
    (cl-flet ((command (&rest words) (mapconcat #'shell-quote-argument words " ")))
      (concat (apply #'command program "export" args)
              " | "
              (or filter
                  (command (expand-file-name invocation-name invocation-directory)
                           "-Q" "--batch" "-L" (expand-file-name "lisp" tel-root)
                           "-l" "tel-core" "-f" "tel-core-filter"))
              " | "
              (apply #'command program "import" args)))))

(defun tel-core-parse-report (output)
  "Turn the OUTPUT of a pipeline into a plist.
Declarations other than theorems that went wrong are under :broken."
  (let* ((lines (tel--json-lines output))
         (report (cl-find-if (lambda (l) (plist-get l :total)) lines)))
    (unless report
      (signal 'tel-tool-error (list (format "the round trip gave no report: %s"
                                            (string-trim output)))))
    (append report
            (list :broken (cl-loop for l in lines
                                   when (plist-get l :broken) collect it)))))

(defun tel-core-round-trip (mode module prefix &optional shard shards filter)
  "Run one round trip and return its report.
MODE, MODULE, PREFIX, SHARD, SHARDS and FILTER are as for
`tel-core-pipeline'."
  (pcase-let ((`(,_ ,out ,err)
               (tel--call temporary-file-directory nil "/bin/sh" "-c"
                          (tel-core-pipeline mode module prefix (or shard 0)
                                             (or shards 1) filter))))
    (tel-core-parse-report (concat out "\n" err))))

(provide 'tel-core)
;;; tel-core.el ends here
