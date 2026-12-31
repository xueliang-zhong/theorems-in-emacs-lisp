;;; tel-mutate-test.el --- Breaking code on purpose -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-mutate)

(defconst tel-test-clamp "
\(defun clamp (x lo hi)
  \"Return X, but no less than LO and no more than HI; \\\"<\\\" here is text.\"
  ;; a comment with + and 1
  (cond ((< x lo) lo) ((> x hi) hi) (t x)))
\(tel-declare clamp ((x int) (lo int) (hi int)) :returns int)
\(defun pick (b) (if b 1 2)) (tel-declare pick ((b bool)) :returns nat)
\(tel-theorem clamp-in-range ((x int) (lo int) (hi int))
  :prop (implies (<= lo hi) (and (<= lo (clamp x lo hi)) (<= (clamp x lo hi) hi)))
  :by ((intro h) (unfold clamp) (split (a (omega)) (b (split (c (omega)) (d (omega)))))))"
  "A function whose only theorem is too weak.")

(ert-deftest tel-mutate-changes ()
  "Changes are made to code only, never to strings, comments or declarations."
  (let* ((p (tel-test-read tel-test-clamp))
         (ms (tel-mutants p)))
    (should (equal (mapcar #'tel-mutant-description ms)
                   '("< changed to <=" "x changed to lo" "lo changed to hi" "lo changed to hi"
                     "> changed to >=" "x changed to lo" "hi changed to x" "hi changed to x"
                     "t changed to nil" "x changed to lo"
                     "the branches of if swapped" "1 changed to 2" "2 changed to 3")))
    (should (equal (mapcar #'tel-mutant-function (tel-mutants p 'pick)) '(pick pick pick)))
    (should (string-search "(if b 2 1)" (tel--mutant-source p (car (tel-mutants p 'pick)))))
    (should (equal (length (tel--spread (number-sequence 1 10) 3)) 3))))

(ert-deftest tel-mutate-skips-function-declarations ()
  "An inline declare or interactive form is never mutated."
  (let* ((p (tel-test-read "(defun f (x)
  \"Doc.\"
  (declare (ftype (function (integer) integer)))
  (interactive)
  (if (< x 1) 0 x))
(tel-declare f ((x int)) :returns int)"))
         (ms (tel-mutants p)))
    (should (= (length ms) 4))
    (dolist (m ms)
      (let ((source (tel--mutant-source p m)))
        (should (string-search "(declare (ftype (function (integer) integer)))" source))
        (should (string-search "(interactive)" source))))))

(ert-deftest tel-mutate-strings ()
  "Only strings that are compared with something are changed."
  (let ((p (tel-test-read "(defun f (s) \"Doc \\\"x\\\".\" (if (equal s \"a\") (concat s \"b\") \"c\"))
\(tel-declare f ((s string)) :returns string)")))
    (should (equal (mapcar #'tel-mutant-description (tel-mutants p))
                   '("\"a\" changed to \"a-\"" "the branches of if swapped")))))

(ert-deftest tel-mutate-judge ()
  (let ((base '(:exit 0 :theorems ((:name "a" :status "proved") (:name "b" :status "proved"))
                :diagnostics nil)))
    (should (equal (tel-mutate-judge base '(:exit 1 :theorems ((:name "a" :status "proved")
                                                                (:name "b" :status "failed"))))
                   '(theorem "b")))
    (should (equal (tel-mutate-judge base '(:exit 1 :theorems ((:name "a" :status "proved")
                                                                (:name "b" :status "proved"))
                                                   :diagnostics ((:name "f" :severity "error"
                                                                  :message "cannot show"))))
                   '(tel)))
    (should (equal (tel-mutate-judge base '(:exit 2)) '(untranslatable)))
    (should (equal (tel-mutate-judge base nil) '(untranslatable)))
    (should (equal (tel-mutate-judge base base) '(survived)))))

(ert-deftest tel-mutate-finds-a-weak-theorem ()
  "Returning the bound instead of x is not noticed by the theorem."
  (let ((file (make-temp-file "tel" nil ".el" tel-test-clamp)))
    (unwind-protect
        (with-temp-buffer
          (let ((standard-output (current-buffer)))
            (should (equal (tel-mutate-file file 3 nil 'clamp) 1)))
          (should (string-search "clamp: every theorem still holds with x changed to lo" (buffer-string)))
          (should (string-match-p "10 changes: [1-9][0-9]* refused by a theorem" (buffer-string))))
      (delete-file file))))

;;; tel-mutate-test.el ends here
