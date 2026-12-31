;;; tel-diff.el --- Compare Elisp and Lean on real inputs -*- lexical-binding: t; -*-

;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; Runs every declared function in Emacs and in Lean on the same
;; generated inputs.  Agreement is evidence that the translation is
;; faithful; it proves nothing.
;;
;; Only the bodies of declared functions are evaluated, and those passed
;; the translator, so they have no side effects.

;;; Code:

(require 'tel-read)
(require 'tel-check)

(defconst tel--diff-prelude "\
inductive TelValue where
  | atom (text : String)
  | cons (car cdr : TelValue)
  deriving Inhabited

def TelValue.nil : TelValue := .atom \"nil\"

mutual
partial def TelValue.show : TelValue → String
  | .atom text => text
  | .cons a b => \"(\" ++ a.show ++ b.showTail
partial def TelValue.showTail : TelValue → String
  | .atom \"nil\" => \")\"
  | .atom text => \" . \" ++ text ++ \")\"
  | .cons a b => \" \" ++ a.show ++ b.showTail
end

class TelRender (α : Type) where
  value : α → TelValue
export TelRender (value)
instance : TelRender Nat := ⟨fun n => .atom (toString n)⟩
instance : TelRender Int := ⟨fun n => .atom (toString n)⟩
instance : TelRender Float := ⟨fun x =>
  .atom (if x.isNaN then \"nan\"
    else if x == Float.inf then \"inf\"
    else if x == -Float.inf then \"-inf\"
    else toString x)⟩
instance : TelRender Rat := ⟨fun x => .atom (toString x)⟩
instance : TelRender Bool := ⟨fun b => .atom (if b then \"t\" else \"nil\")⟩
instance : TelRender String := ⟨fun s => .atom <| \"\\\"\" ++ s.foldl (fun r c =>
  if c == '\"' || c == '\\\\' then (r.push '\\\\').push c
  else if c == '\\n' then r ++ \"\\\\n\" else r.push c) \"\" ++ \"\\\"\"⟩
instance {α : Type} [TelRender α] : TelRender (List α) :=
  ⟨fun xs => xs.foldr (fun x r => .cons (value x) r) .nil⟩
instance {α β : Type} [TelRender α] [TelRender β] : TelRender (α × β) :=
  ⟨fun p => .cons (value p.1) (value p.2)⟩
instance {α : Type} [TelRender α] : TelRender (Option α) :=
  ⟨fun | none => .nil | some x => value x⟩
"
  "Lean code that prints values the way Emacs does.")

(defun tel--diff-instance (named)
  "Return the Lean instance that prints values of the type NAMED."
  (let ((lean (tel-named-lean-name named)))
    (pcase (tel-named-kind named)
      ('variant
       (format "partial def «tel:value:%s» (x : %s) : TelValue :=
  let _ : TelRender %s := ⟨«tel:value:%s»⟩
  match x with %s
instance : TelRender %s := ⟨«tel:value:%s»⟩\n" (tel-named-name named) lean lean
(tel-named-name named)
(mapconcat
 (lambda (c)
   (let ((vars (cl-loop for _ in (cddr c) for i from 1 collect (format "x%d" i)))
         (tag (format ".atom %s" (tel--lean-string (prin1-to-string (car c))))))
     (if (eq (car c) :other) "| .other x1 => .atom x1"
     (format "| .%s %s => %s" (cadr c) (string-join vars " ")
             (if vars (format ".cons (%s) (%s)" tag
                              (cl-reduce (lambda (v rest) (format ".cons (value %s) (%s)" v rest))
                                         vars :from-end t :initial-value ".nil"))
               tag)))))
 (tel-named-constructors named) " ")
lean (tel-named-name named)))
      ('enum
        (format "instance : TelRender %s := ⟨fun x => .atom (match x with %s)⟩\n" lean
                (mapconcat (lambda (c) (format "| .%s => %s" (cdr c)
                                               (tel--lean-string (prin1-to-string (car c)))))
                           (tel-named-constructors named) " ")))
      (_ (format "instance : TelRender %s := ⟨fun x => .atom (\"#s(\" ++ %s ++ %s ++ \")\")⟩\n"
              lean (tel--lean-string (prin1-to-string (tel-named-name named)))
              (mapconcat (lambda (slot) (format "\" \" ++ (value x.%s).show"
                                                (tel-lean-name (car slot))))
                         (tel-named-slots named) " ++ "))))))

(defun tel--declared (program)
  "Return the declared functions of PROGRAM as items."
  (cl-remove 'declare (tel-program-items program) :key #'tel-item-kind :test-not #'eq))

(defun tel--mentions-p (form symbols)
  "Return non-nil if FORM contains one of SYMBOLS."
  (if (consp form) (or (tel--mentions-p (car form) symbols)
                       (tel--mentions-p (cdr form) symbols))
    (and form (memq form symbols) t)))

(defun tel--recursive-names (items)
  "Return the names of ITEMS whose cost depends on the size of a number.
They recurse or build something of a given length, directly or through a
call, so they must not be tested with huge numbers."
  (let (names)
    (dolist (item items names)
      (when (or
             (tel--mentions-p (tel-item-definition item)
                              '(make-list number-sequence make-string rat-pow expt))
             (cl-some (lambda (f) (or (memq f (tel-function-group (tel-item-function item)))
                                      (memq f names)))
                     (tel-item-calls item)))
        (push (tel-item-name item) names)))))

(defun tel--random-value (type size big)
  "Return a random value of TYPE within SIZE.
If BIG, integers are sometimes beyond the fixnum range."
  (pcase type
    ('nat (if (and big (zerop (random 8)))
              (+ (ash 1 (+ 60 (random 8))) (random 1000))
            (random (1+ size))))
    ('int (let ((n (tel--random-value 'nat size big)))
            (if (zerop (random 2)) n (- n))))
    ('bool (zerop (random 2)))
    ('float
     (let* ((bound (1+ (* 8 (max 1 size))))
            (n (- (random bound) (random bound)))
            (d (1+ (random 16))))
       (/ (float n) (float d))))
    ('rat
     (let* ((bound (1+ (* 4 (max 1 size))))
            (n (- (random bound) (random bound)))
            (d (1+ (random 12))))
       (rat n d)))
    ('string (apply #'string (cl-loop repeat (random (+ 1 size))
                                      collect (aref "aab. !\"\\\né中" (random 11)))))
    (`(cons ,a ,b) (cons (tel--random-value a size big) (tel--random-value b size big)))
    (`(or null ,elem) (and (> (random 3) 0) (tel--random-value elem size big)))
    ((pred tel--enum-p)
     (let ((all (tel-named-constructors (tel--named type)))) (car (nth (random (length all)) all))))
    ((pred tel--variant-p)
     (let* ((all (tel-named-constructors (tel--named type)))
            ;; Without size left, only the cases that do not recur.
            (small (cl-remove-if (lambda (c) (tel--mentions-p (cddr c) (list type))) all))
            (from (if (and small (or (<= size 1) (zerop (random 3)))) small all))
            (c (nth (random (length from)) from)))
       (cond
        ((eq (car c) :other)
         (seq-find (lambda (s) (not (assq s all))) '(foo bar tel-other)))
        ((null (cddr c)) (car c))
        (t
         (cons (car c) (mapcar (lambda (ty) (tel--random-value ty (/ size 2) big)) (cddr c)))))))
    ((pred tel--struct-p)
     (apply #'record type (cl-loop for slot in (tel-named-slots (tel--named type))
                                   collect (tel--random-value (nth 1 slot) size big))))
    (`(list ,elem) (cl-loop repeat (random (+ 2 (/ size 3)))
                            collect (tel--random-value elem size big)))))

(defun tel--struct-definitions (types)
  "Return `cl-labels' bindings for the functions of the structures in TYPES.
They work like those of `cl-defstruct', which would define them globally."
  (cl-loop
   for (name . named) in types
   when (eq (tel-named-kind named) 'struct)
   append (let ((slots (tel-named-slots named)))
            `((,(intern (format "make-%s" name))
               (&key ,@(mapcar (lambda (s) (list (car s) (tel--bare (nth 2 s)))) slots))
               (record ',name ,@(mapcar #'car slots)))
              (,(intern (format "copy-%s" name)) (x) (copy-sequence x))
              ,@(cl-loop for (slot) in slots for i from 1
                         collect `(,(intern (format "%s-%s" name slot)) (x)
                                   (if (eq (type-of x) ',name) (aref x ,i)
                                     (signal 'wrong-type-argument (list ',name x)))))))))

(defconst tel--property-functions
  '((distinct-p (xs) (equal (length xs) (length (seq-uniq xs))))
    (sorted-p (r xs) (cl-loop for (x . rest) on xs
                              always (cl-every (lambda (y) (funcall r x y)) rest)))
    (permutation-p (xs ys)
                   (and (= (length xs) (length ys))
                        (cl-every (lambda (x) (= (cl-count x xs :test #'equal)
                                                 (cl-count x ys :test #'equal)))
                                  xs)))
    (prefix-p (xs ys) (and (<= (length xs) (length ys)) (equal xs (take (length xs) ys))))
    (suffix-p (xs ys) (and (<= (length xs) (length ys))
                           (equal xs (nthcdr (- (length ys) (length xs)) ys))))
    (subsequence-p (xs ys) (progn (while (and xs ys)
                                    (when (equal (car xs) (car ys)) (pop xs))
                                    (pop ys))
                                  (null xs))))
  "The list properties as `cl-labels' bindings, to test :requires with.")

(defun tel--closures (items &optional types)
  "Return an alist of (NAME FUNCTION REQUIRES) for ITEMS, which use TYPES.
The functions see each other but do not replace anything in Emacs."
  (eval `(cl-labels
             ,(append (cl-remove-if (lambda (f) (assq (car f) (mapcar (lambda (i) (list (tel-item-name i)))
                                                                      items)))
                                    tel--property-functions)
                      (tel--struct-definitions types)
                      (mapcar (lambda (i) (cons (tel-item-name i) (tel-item-definition i)))
                              items))
           (list ,@(mapcar
                    (lambda (i)
                      (let ((name (tel-item-name i))
                            (args (car (tel-item-definition i)))
                            (requires (tel--bare (tel-function-requires
                                                  (tel-item-function i)))))
                        `(list ',name #',name
                               (lambda ,args (ignore ,@args) ,(or requires t)))))
                    items)))
        t))

(defun tel--diff-types (item)
  "Return the argument types of ITEM, with nat for its type parameters."
  (let* ((fn (tel-item-function item))
         (bindings (mapcar (lambda (p) (cons p 'nat)) (tel-function-types fn))))
    (mapcar (lambda (a) (tel--substitute (cdr a) bindings)) (tel-function-args fn))))

(defun tel--diff-testable-p (item &optional lean-only)
  "Return non-nil if inputs for ITEM can be generated.
LEAN-ONLY is a list of names that have no Emacs implementation."
  (let ((types (append (tel--diff-types item)
                       (list (tel-function-type (tel-item-function item))))))
    (and (not (assq 'function (cl-remove-if-not #'consp (tel--diff-types item))))
         (not (cl-some #'tel--lean-only-type-p types))
         (not (cl-some (lambda (f) (memq f lean-only)) (tel-item-calls item))))))

(defun tel--diff-input-size (try n count)
  "Return the size budget for attempt TRY, N accepted so far, among COUNT."
  (min 12 (/ (* 16 (max n (/ try 10))) count)))
(tel-declare tel--diff-input-size ((try nat) (n nat) (count nat)) :returns nat
  :requires (> count 0))

(tel-theorem diff-input-size-bounds ((try nat) (n nat) (count nat))
  :prop (implies (> count 0) :then (<= (tel--diff-input-size try n count) 12))
  :by ((intro h) (unfold tel--diff-input-size) (omega)))

(defun tel--generate-inputs (item requires count big)
  "Return up to COUNT argument lists for ITEM that satisfy REQUIRES."
  (let ((types (tel--diff-types item))
        (inputs nil) (n 0))
    (cl-loop for try below (* 50 count) while (< n count)
             ;; Small inputs first: they make the most readable reports.
             ;; Rejected ones count too, or a precondition that no small
             ;; input satisfies would never see a larger one.
             for size = (tel--diff-input-size try n count)
             for args = (mapcar (lambda (ty) (tel--random-value ty size big)) types)
             do (when (ignore-errors (apply requires args))
                  (push args inputs)
                  (cl-incf n)))
    (delete-dups (nreverse inputs))))

(defun tel--diff-show-tail (x)
  "Return the rest of the printed list X, matching `TelValue.showTail'."
  (cond ((null x) ")")
        ((consp x) (concat " " (tel--diff-show (car x)) (tel--diff-show-tail (cdr x))))
        (t (concat " . " (tel--diff-show x) ")"))))

(defun tel--diff-show (x)
  "Return X printed the way the Lean diff-test renderer prints values."
  (cond
   ((floatp x)
    (cond ((isnan x) "nan")
          ((= x 1.0e+INF) "inf")
          ((= x -1.0e+INF) "-inf")
          (t (format "%f" x))))
   ((consp x) (concat "(" (tel--diff-show (car x)) (tel--diff-show-tail (cdr x))))
   ((and (recordp x) (eq (type-of x) 'tel-rat-value))
    (let ((num (tel-rat-value-num x)) (den (tel-rat-value-den x)))
      (if (= den 1) (number-to-string num) (format "%d/%d" num den))))
   ((recordp x)
    (concat "#s(" (symbol-name (type-of x))
            (cl-loop for i from 1 below (length x)
                     concat (concat " " (tel--diff-show (aref x i))))
            ")"))
   ((stringp x) (let ((print-escape-newlines t))
                  (prin1-to-string (substring-no-properties x))))
   (t (let ((print-escape-newlines t)) (prin1-to-string x)))))

(defun tel--diff-emacs (function args)
  "Return the printed result of FUNCTION on ARGS, or its error."
  (condition-case err (tel--diff-show (tel--diff-plain (apply function args)))
    (error (format "error %S" err))))

(defun tel--lean-value (x type)
  "Return the Lean text of the value X of TYPE."
  (format "(%s : %s)" (tel-term-text (tel--data x type nil)) (tel--lean-type type)))

(defun tel--diff-plain (value)
  "Return VALUE with its strings stripped of text properties, which tel
does not model and which `equal' ignores."
  (cond ((stringp value) (substring-no-properties value))
        ((consp value) (cons (tel--diff-plain (car value)) (tel--diff-plain (cdr value))))
        ((recordp value)
         (let ((copy (copy-sequence value)))
           (dotimes (i (length copy)) (aset copy i (tel--diff-plain (aref copy i))))
           copy))
        (t value)))

(defun tel--diff-eval (item inputs)
  "Return Lean code that prints the result of ITEM for each of INPUTS."
  (let ((types (tel--diff-types item)))
    (concat
     (format "#eval! (IO.println (\"\\n\".intercalate [\n  %s]) : IO Unit)\n"
             (mapconcat
              (lambda (args)
                (format "(value (%s)).show"
                        (string-join
                         (cons (tel-item-lean-name item)
                               (cl-mapcar #'tel--lean-value args types))
                         " ")))
              inputs ",\n  ")))))

(defun tel--diff-run (source)
  "Compile SOURCE and return what each #eval printed, as lists of lines."
  (let ((dir (make-temp-file "tel" t)))
    (unwind-protect
        (pcase-let ((`(,errors . ,infos) (tel--compile dir source "information")))
          (when errors
            (signal 'tel-tool-error
                    (list (format "the definitions do not compile, run tel check: %s"
                                  (plist-get (car errors) :data)))))
          (mapcar (lambda (m) (split-string (string-trim-right (plist-get m :data) "\n")
                                            "\n"))
                  infos))
      (delete-directory dir t))))

(defun tel-diff-test-program (program count seed)
  "Test the declared functions of PROGRAM on COUNT inputs chosen by SEED.
Return a list of (ITEM TESTED MISMATCHES); a mismatch is a list
\(ARGS EMACS LEAN)."
  (random seed)
  (let* ((tel--named-types (tel-program-types program))
         (items (tel--declared program))
         (external (cl-loop for item in (tel-program-items program)
                            when (eq (tel-item-kind item) 'external)
                            collect (tel-item-name item)))
         (lean-only
          (let ((names (copy-sequence external)))
            (while (let ((before (length names)))
                     (dolist (item items)
                       (when (and (not (memq (tel-item-name item) names))
                                  (cl-some (lambda (f) (memq f names))
                                           (tel-item-calls item)))
                         (push (tel-item-name item) names)))
                     (/= before (length names)))
              nil)
            names))
         (testable-p (lambda (item) (tel--diff-testable-p item lean-only)))
         (recursive (tel--recursive-names items))
         (closures (tel--closures items tel--named-types))
         (cases (cl-loop for item in items
                         for (name _ requires) in closures
                         when (funcall testable-p item)
                         collect (tel--generate-inputs item requires count
                                                       (not (memq name recursive)))))
         (tested (cl-loop for item in (cl-remove-if-not testable-p items)
                          for inputs in cases
                          when inputs collect (cons item inputs)))
         (outputs
          (when tested
            (tel--build-library (tel-imports program))
            (tel--diff-run
             (concat (car (tel-generate program t)) "\nnamespace " tel-namespace "\n" tel--diff-prelude
                     (mapconcat (lambda (ty) (tel--diff-instance (cdr ty)))
                                (reverse tel--named-types) "")
                     "\n"
                     (mapconcat (lambda (c) (tel--diff-eval (car c) (cdr c)))
                                tested "\n"))))))
    (cl-loop
     for item in (cl-remove-if-not testable-p items) for inputs in cases
     for function = (nth 1 (assq (tel-item-name item) closures))
     for lean = (and inputs (pop outputs))
     do (unless (= (length lean) (length inputs))
          (signal 'tel-tool-error
                  (list (format "Lean printed %d results for %d inputs of %s"
                                (length lean) (length inputs) (tel-item-name item)))))
     collect (list item (length inputs)
                   (cl-loop for args in inputs for expected in lean
                            for actual = (tel--diff-emacs function args)
                            unless (equal actual expected)
                            collect (list args actual expected))))))

(defun tel-diff-test-file (file count seed)
  "Test the declared functions of FILE, print a report, return the exit code.
COUNT and SEED are as for `tel-diff-test-program'."
  (let ((program (tel-read-file file)))
    (if (tel-program-errors program)
        (let ((result (tel-check-program program)))
          (tel-print-result result)
          (plist-get result :exit))
      (let ((exit 0))
        (pcase-dolist (`(,item ,tested ,mismatches)
                       (tel-diff-test-program program count seed))
          (pcase-let ((`(,line . ,column) (tel--line-col program (tel-item-pos item)))
                      (name (tel-item-name item)))
            (cl-flet ((say (severity fmt &rest args)
                        (princ (format "%s:%d:%d: %s: %s: %s\n" file line column
                                       severity name (apply #'format fmt args)))))
              (cond
               ((zerop tested)
                (setq exit 1)
                (say "error" "found no input that satisfies :requires"))
               (mismatches
                (setq exit 1)
                (pcase-let ((`(,args ,emacs ,lean) (car mismatches)))
                  (say "error" "%d of %d inputs differ; %S gives %s in Emacs, %s in Lean"
                       (length mismatches) tested
                       (cons name (mapcar (lambda (a) (if (or (consp a) (and a (symbolp a)
                                                                            (not (eq a t))))
                                                          `',a a))
                                          args))
                       emacs lean)))
               (t (say "note" "%d distinct inputs agree" tested))))))
        (let ((lean-only (cl-loop for item in (tel-program-items program)
                                  when (eq (tel-item-kind item) 'external)
                                  collect (tel-item-name item))))
          (dolist (item (tel--declared program))
            (let ((tel--named-types (tel-program-types program)))
              (unless (tel--diff-testable-p item lean-only)
                (pcase-let ((`(,line . ,column) (tel--line-col program (tel-item-pos item))))
                  (princ (format "%s:%d:%d: note: %s: not tested, since it uses a function or Lean-only type\n"
                                 file line column (tel-item-name item))))))))
        (princ (format "%s: differential test, seed %S (evidence, not proof)\n"
                       file seed))
        exit))))

(provide 'tel-diff)
;;; tel-diff.el ends here
