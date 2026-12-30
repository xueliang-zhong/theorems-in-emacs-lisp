;;; tel-mutate.el --- Break the code, and see whether the theorems notice -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; A theorem can be too weak and still be proved: it may hold of the
;; function as written and of many wrong ones too.  `tel mutate' changes
;; the body of each declared function in one small way at a time, such as
;; `<' for `<=', and checks the file again.  A change that every theorem
;; survives shows a behaviour that no theorem pins down.
;;
;; A change can also leave the function as it was, as `max' for `min' on
;; equal arguments does.  Only a person can tell, so survivors are
;; reported, not judged.

;;; Code:

(require 'tel-check)
(require 'tel-bench)
(require 'tel)

(defconst tel-mutate-operators
  '(("+" "-") ("-" "+") ("*" "+") ("/" "*") ("%" "/") ("mod" "%")
    ("1+" "1-") ("1-" "1+") ("max" "min") ("min" "max")
    ("<" "<=") ("<=" "<") (">" ">=") (">=" ">") ("=" "/=") ("/=" "=")
    ("and" "or") ("or" "and") ("when" "unless") ("unless" "when")
    ("car" "cadr") ("cdr" "cddr") ("append" "list") ("null" "consp") ("consp" "null")
    ("seq-filter" "seq-remove") ("seq-remove" "seq-filter")
    ("seq-some" "seq-every-p") ("seq-every-p" "seq-some"))
  "Operators and what each is changed to.")

(cl-defstruct tel-mutant
  function                              ; the declared function, a symbol
  start end text                        ; the text from START to END becomes TEXT
  line column                           ; where, for the report
  description)

(defun tel--symbol-at (pos)
  "Return (START END TEXT) of the symbol or number that starts at POS, or nil."
  (save-excursion
    (goto-char pos)
    (when (and (looking-at "\\(?:\\sw\\|\\s_\\)+")
               (not (memq (char-before) '(?? ?\\)))
               (or (bobp) (not (memq (char-syntax (char-before)) '(?w ?_)))))
      (list pos (match-end 0) (match-string-no-properties 0)))))

(defun tel--code-p (pos)
  "Return non-nil if POS is in code, not in a string or a comment."
  (let ((state (syntax-ppss pos)))
    (not (or (nth 3 state) (nth 4 state)))))

(defun tel--if-swap (pos)
  "Return a mutant text for the `if' form whose symbol is at POS, or nil.
The mutant has the two branches swapped; an `if' with one branch has none."
  (save-excursion
    (goto-char pos)
    (condition-case nil
        (progn
          (forward-sexp 2)               ; `if' and the condition
          (let* ((then-start (progn (forward-comment (point-max)) (point)))
                 (then-end (progn (forward-sexp) (point)))
                 (else-start (progn (forward-comment (point-max)) (point)))
                 (else-end (progn (forward-sexp) (point))))
            (forward-comment (point-max))
            ;; Only for exactly one else form.
            (when (and (> else-end else-start) (eq (char-after) ?\)))
              (list then-start else-end
                    (concat (buffer-substring-no-properties else-start else-end)
                            (buffer-substring-no-properties then-end else-start)
                            (buffer-substring-no-properties then-start then-end))))))
      (scan-error nil))))

(defun tel--body-region (program item)
  "Return (START . END) of the body of the defun of ITEM in PROGRAM, or nil."
  (with-current-buffer (tel-program-buffer program)
    (save-excursion
      (goto-char (tel-item-definition-pos item))
      (when (looking-at (format "(defun[ \t\n]+%s[ \t\n]"
                                (regexp-quote (symbol-name (tel-item-name item)))))
        (condition-case nil
            (let ((end (save-excursion (forward-sexp) (1- (point)))))
              (down-list)
              (forward-sexp 3)           ; defun, the name, the arguments
              (forward-comment (point-max))
              (when (eq (char-after) ?\") ; skip the docstring
                (forward-sexp 1)
                (forward-comment (point-max)))
              ;; Declarations are not executable code.
              (while (looking-at "(\\(?:declare\\|interactive\\)\\(?:[ \t\n]\\|)\\)")
                (forward-sexp 1)
                (forward-comment (point-max)))
              (cons (point) end))
          (scan-error nil))))))

(defconst tel-mutate-comparisons
  '("member" "equal" "string=" "string-equal" "string-prefix-p" "string-suffix-p"
    "assoc" "seq-contains-p" "string-search")
  "Operators whose string arguments are changed: a string compared with
something is data, while one that is only shown is not.")

(defun tel--compared-strings (start end)
  "Return (POS END TEXT) for each string between START and END compared with
something, as `tel-mutate-comparisons' says."
  (save-excursion
    (goto-char start)
    (let (found)
      (while (re-search-forward "\"" end t)
        (let* ((open (1- (point))) (state (syntax-ppss open)))
          (when (and (not (nth 3 state)) (not (nth 4 state)) (nth 1 state))
            (let ((head (save-excursion (goto-char (1+ (nth 1 state)))
                                        (and (looking-at "\\(?:\\sw\\|\\s_\\)+")
                                             (match-string-no-properties 0))))
                  (close (save-excursion (goto-char open) (forward-sexp) (point))))
              (when (member head tel-mutate-comparisons)
                (push (list open close (buffer-substring-no-properties open close)) found))
              (goto-char close)))
          (when (nth 3 state) (goto-char (or (ignore-errors (save-excursion (goto-char (nth 8 state)) (forward-sexp) (point))) (point))))))
      (nreverse found))))

(defun tel--other-arguments (fn)
  "Return an alist that maps each argument of FN to another of its type.
A function that returns the wrong one of its arguments is a common slip,
and a theorem that does not notice it is a weak one."
  (let ((args (tel-function-args fn)))
    (cl-loop for (name . type) in args
             for same = (cl-remove-if-not (lambda (a) (equal (cdr a) type)) args)
             for next = (cadr (memq (assq name same) same))
             for other = (car (or next (and (cdr same) (car same))))
             when (and other (not (eq other name))) collect (cons name other))))

(defun tel-mutants (program &optional only)
  "Return the mutants of the declared functions of PROGRAM.
With ONLY, a symbol, those of that function alone."
  (let (mutants)
    (dolist (item (tel-program-items program))
      (when-let* (((eq (tel-item-kind item) 'declare))
                  ((or (null only) (eq only (tel-item-name item))))
                  (region (tel--body-region program item)))
        (let ((others (tel--other-arguments (tel-item-function item))))
        (with-current-buffer (tel-program-buffer program)
          (save-excursion
            (goto-char (car region))
            (while (re-search-forward "\\(?:\\sw\\|\\s_\\)+" (cdr region) t)
              (let* ((start (match-beginning 0))
                     (token (tel--symbol-at start)))
                (when (and token (tel--code-p start))
                  (pcase-let* ((`(,s ,e ,text) token)
                               (at (tel--line-col program s)))
                    (cl-flet ((add (new-start new-end new what)
                                (push (make-tel-mutant
                                       :function (tel-item-name item) :start new-start :end new-end
                                       :text new :line (car at) :column (cdr at) :description what)
                                      mutants)))
                      (cond
                       ((assoc text tel-mutate-operators)
                        (let ((new (cadr (assoc text tel-mutate-operators))))
                          (add s e new (format "%s changed to %s" text new))))
                       ((string-match-p "\\`-?[0-9]+\\'" text)
                        (let ((new (number-to-string (1+ (string-to-number text)))))
                          (add s e new (format "%s changed to %s" text new))))
                       ((assq (intern text) others)
                        (let ((new (symbol-name (cdr (assq (intern text) others)))))
                          (add s e new (format "%s changed to %s" text new))))
                       ((member text '("t" "nil"))
                        (let ((new (if (equal text "t") "nil" "t")))
                          (add s e new (format "%s changed to %s" text new)))))
                      (when (and (equal text "if") (eq (char-before s) ?\())
                        (when-let* ((swap (tel--if-swap s)))
                          (add (nth 0 swap) (nth 1 swap) (nth 2 swap)
                               "the branches of if swapped"))))))
                (goto-char (match-end 0))))
            (pcase-dolist (`(,s ,e ,text) (tel--compared-strings (car region) (cdr region)))
              (let ((at (tel--line-col program s))
                    (new (concat (substring text 0 -1) "-\"")))
                (push (make-tel-mutant :function (tel-item-name item) :start s :end e :text new
                                       :line (car at) :column (cdr at)
                                       :description (format "%s changed to %s" text new))
                      mutants))))))))
    (sort (nreverse mutants)
          (lambda (a b) (< (tel-mutant-start a) (tel-mutant-start b))))))

(tel-theorem index-in-range ((i nat) (n nat) (size nat))
  :prop (implies (< i n) (< 0 size) :then (< (/ (* i size) n) size))
  :by ((intro h s) (have p (< (* i size) (* size n)) :by (grind *)) (grind /)))

(defun tel--spread (items n)
  "Return at most N elements of ITEMS, spread over it.  N nil means all."
  (declare (ftype (function (list (or null natnum)) list)))
  (if (or (null n) (<= (length items) n)) items
    (named-let next ((i 0))
      (if (>= i n) nil
        (cons (nth (/ (* i (length items)) n) items) (next (+ i 1)))))))

(tel-declare tel--spread ((items (list a)) (n (or null nat))) (list a)
  :types (a)
  :loops ((next ((i nat)) (list a)
                :requires (and n (< n (length items)))
                :termination-by (max 0 (- n i))
                :using ((index-in-range i n (length items))))))

(tel-theorem spread-next-length ((items (list a)) (n (or null nat)) (i nat))
  :types (a)
  :prop (implies n (< n (length items))
                 :then (= (length (tel--spread/next items n i)) (max 0 (- n i))))
  :by ((fun-induction (tel--spread/next items n i)) (all-goals (grind))))

;; What --max promises.
(tel-theorem spread-at-most ((items (list a)) (n (or null nat)))
  :types (a)
  :prop (implies n :then (<= (length (tel--spread items n)) n))
  :by ((intro h) (unfold tel--spread)
       (split (whole (grind))
              (part (have l :from (spread-next-length items n 0)) (grind)))))

(tel-theorem spread-whole ((items (list a)) (n (or null nat)))
  :types (a)
  :prop (implies (or (null n) (<= (length items) n)) :then (equal (tel--spread items n) items))
  :by ((intro h) (unfold tel--spread) (simp h)))

(tel-theorem spread-next-members ((items (list a)) (n (or null nat)) (i nat) (x a))
  :types (a)
  :prop (implies n (< n (length items)) (member x (tel--spread/next items n i)) :then (member x items))
  :by (fun-induction (tel--spread/next items n i)
        ((i done) (grind))
        ((i more ih)
         (intro some small m)
         (have r :from (index-in-range i n (length items)))
         (grind nth))))

(tel-theorem spread-members ((items (list a)) (n (or null nat)) (x a))
  :types (a)
  :prop (implies (member x (tel--spread items n)) :then (member x items))
  :by ((intro m) (unfold tel--spread :at m)
       (by-cases whole (or (null n) (<= (length items) n))
         (t (simp whole :at m) (exact m))
         (nil (simp whole :at m) (grind spread-next-members)))))

(defun tel--mutant-source (program mutant)
  "Return the text of PROGRAM's file with MUTANT made."
  (with-current-buffer (tel-program-buffer program)
    (concat (buffer-substring-no-properties (point-min) (tel-mutant-start mutant))
            (tel-mutant-text mutant)
            (buffer-substring-no-properties (tel-mutant-end mutant) (point-max)))))

(defun tel--check-command (file)
  "Return the shell command that checks FILE and prints JSON."
  (mapconcat #'shell-quote-argument
             (list (expand-file-name "bin/tel" tel-root) "check" "--json" file) " "))

(defun tel--parse-check (output)
  "Return the result plist that `tel check --json' printed in OUTPUT, or nil."
  (when-let* ((line (cl-find-if (lambda (l) (string-prefix-p "{\"files\"" l))
                                (split-string output "\n"))))
    (car (plist-get (json-parse-string line :object-type 'plist :array-type 'list
                                       :null-object nil :false-object nil)
                    :files))))

(defun tel--proved (result)
  "Return the names of the theorems that RESULT says are proved."
  (cl-loop for th in (plist-get result :theorems)
           when (equal (plist-get th :status) "proved") collect (plist-get th :name)))

(defun tel--errors (result)
  "Return the error messages of RESULT, without positions."
  (cl-loop for d in (plist-get result :diagnostics)
           when (equal (plist-get d :severity) "error")
           collect (cons (plist-get d :name) (plist-get d :message))))

(defun tel-mutate-judge (base result)
  "Return what a mutant's RESULT shows against the original's BASE.
The answer is (KIND . DETAIL): KIND is `theorem' if a theorem proved
before is not now, `tel' if tel refuses the changed code otherwise,
`untranslatable', or `survived'."
  (cond
   ((or (null result) (eql (plist-get result :exit) 2))
    (list 'untranslatable))
   ((cl-set-difference (tel--proved base) (tel--proved result) :test #'equal)
    (cons 'theorem (cl-set-difference (tel--proved base) (tel--proved result) :test #'equal)))
   ((cl-set-difference (tel--errors result) (tel--errors base) :test #'equal)
    (list 'tel))
   (t (list 'survived))))

(defun tel-mutate-file (file &optional jobs max only)
  "Check FILE with each mutant of its declared functions; print a report.
Run JOBS checks at a time, at most MAX mutants of each function, and with
ONLY, of that function alone.  Return 0 if no mutant survived, else 1."
  (let* ((program (tel-read-file file))
         (dir (make-temp-file "tel-mutate" t)))
    (when (tel-program-errors program)
      (signal 'tel-tool-error (list (format "%s does not translate; run tel check first" file))))
    (unwind-protect
        (let* ((all (tel-mutants program only))
               (mutants (cl-loop for f in (delete-dups (mapcar #'tel-mutant-function all))
                                 append (tel--spread (cl-remove f all :key #'tel-mutant-function
                                                                :test-not #'eq)
                                                     max)))
               (files (cl-loop for m in mutants for i from 0
                               collect (let ((f (expand-file-name (format "m%d.el" i) dir)))
                                         (let ((coding-system-for-write 'utf-8-unix))
                                           (write-region (tel--mutant-source program m) nil f nil 'silent))
                                         f)))
               (outputs (tel-bench--jobs-run
                         (mapcar #'tel--check-command (cons (expand-file-name file) files))
                         (or jobs 2)))
               (base (or (tel--parse-check (car outputs))
                         (signal 'tel-tool-error (list (format "cannot check %s: %s" file
                                                               (string-trim (car outputs)))))))
               (counts nil))
          (when (zerop (length (tel--proved base)))
            (signal 'tel-tool-error (list (format "%s has no proved theorem to test" file))))
          (cl-loop for m in mutants for output in (cdr outputs)
                   for verdict = (tel-mutate-judge base (tel--parse-check output))
                   do (cl-incf (alist-get (car verdict) counts 0))
                   when (eq (car verdict) 'survived)
                   do (princ (format "%s:%d:%d: warning: %s: every theorem still holds with %s\n"
                                     file (tel-mutant-line m) (tel-mutant-column m)
                                     (tel-mutant-function m) (tel-mutant-description m))))
          (princ (format "%s: %d changes: %d refused by a theorem, %d by tel's own checks, \
%d not translatable, %d survived\n"
                         file (length mutants)
                         (alist-get 'theorem counts 0) (alist-get 'tel counts 0)
                         (alist-get 'untranslatable counts 0) (alist-get 'survived counts 0)))
          (if (zerop (alist-get 'survived counts 0)) 0 1))
      (delete-directory dir t))))


(tel-theorem spread-empty ((n (or null nat)))
  :prop (equal (tel--spread (the (list nat) nil) n) nil)
  :by ((unfold tel--spread) (simp)))

(tel-theorem spread-zero ((items (list a)) (n (or null nat)))
  :types (a)
  :prop (implies (equal n 0) :then (equal (tel--spread items n) nil))
  :by ((intro h) (subst h) (unfold tel--spread)
       (split (whole (grind (apply-fact List.length_eq_zero_iff)))
              (part (rw (tel--spread/next items (the (or null nat) 0) 0)) (simp)))))

(tel-theorem spread-single ((x a))
  :types (a)
  :prop (equal (tel--spread (list x) 1) (list x))
  :by ((unfold tel--spread) (simp)))


(tel-theorem spread-exact-length ((items (list a)) (n (or null nat)))
  :types (a)
  :prop (implies n (< n (length items))
                 :then (and (<= (length (tel--spread items n)) n)
                            (<= n (length (tel--spread items n)))))
  :by ((intro hn hlt)
       (constructor)
       (exact (spread-at-most items n hn))
       (unfold tel--spread)
       (split (whole (grind)) (part (have key :from (spread-next-length items n 0 hn hlt))
                                   (simp key)))))

(tel-theorem spread-positive-length ((items (list a)) (n (or null nat)))
  :types (a)
  :prop (implies n (< 0 n) (< n (length items))
                 :then (< 0 (length (tel--spread items n))))
  :by ((intro hn hpos hlt)
       (have e :from (spread-exact-length items n hn hlt))
       (obtain (low high) e)
       (omega)))

(provide 'tel-mutate)
;;; tel-mutate.el ends here
