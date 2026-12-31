;;; tel.el --- Lean 4 proofs next to Emacs Lisp code -*- lexical-binding: t; -*-

;; Author: Xueliang Zhong
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1"))
;; Keywords: lisp, tools
;; SPDX-License-Identifier: Apache-2.0

;;; Commentary:

;; The forms a source file uses.  They all expand to nil, so they cost
;; nothing at run time; `tel check' reads them from the source text.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)

(cl-defstruct (tel-rat-value (:constructor tel--rat-make (num den)) (:copier nil))
  num den)

(defun tel--rat-normalize (num den)
  "Return the normalized rational NUM/DEN as a `tel-rat-value'.
A zero denominator gives zero, as Lean's `mkRat` does."
  (if (zerop den)
      (tel--rat-make 0 1)
    (when (< den 0)
      (setq num (- num) den (- den)))
    (let ((g (cl-gcd (abs num) den)))
      (tel--rat-make (/ num g) (/ den g)))))

(defun tel--rat-as (x)
  "Return X as a `tel-rat-value', converting an integer if needed."
  (if (tel-rat-value-p x) x (tel--rat-normalize x 1)))

(defun rat (num den)
  "Return the rational number NUM/DEN."
  (tel--rat-normalize num den))

(defun rat-of-int (n)
  "Return the rational number N."
  (tel--rat-normalize n 1))

(defun rat-num (x)
  "Return the numerator of the rational number X."
  (tel-rat-value-num (tel--rat-as x)))

(defun rat-den (x)
  "Return the denominator of the rational number X."
  (tel-rat-value-den (tel--rat-as x)))

(defun rat-add (x y)
  "Return the sum of the rational numbers X and Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (tel--rat-normalize (+ (* (tel-rat-value-num a) (tel-rat-value-den b))
                           (* (tel-rat-value-num b) (tel-rat-value-den a)))
                        (* (tel-rat-value-den a) (tel-rat-value-den b)))))

(defun rat-sub (x y)
  "Return the difference of the rational numbers X and Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (tel--rat-normalize (- (* (tel-rat-value-num a) (tel-rat-value-den b))
                           (* (tel-rat-value-num b) (tel-rat-value-den a)))
                        (* (tel-rat-value-den a) (tel-rat-value-den b)))))

(defun rat-mul (x y)
  "Return the product of the rational numbers X and Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (tel--rat-normalize (* (tel-rat-value-num a) (tel-rat-value-num b))
                        (* (tel-rat-value-den a) (tel-rat-value-den b)))))

(defun rat-div (x y)
  "Return the quotient of the rational numbers X and Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (if (zerop (tel-rat-value-num b))
        (tel--rat-make 0 1)
      (tel--rat-normalize (* (tel-rat-value-num a) (tel-rat-value-den b))
                          (* (tel-rat-value-den a) (tel-rat-value-num b))))))

(defun rat-neg (x)
  "Return the negation of the rational number X."
  (let ((a (tel--rat-as x)))
    (tel--rat-make (- (tel-rat-value-num a)) (tel-rat-value-den a))))

(defun rat-inv (x)
  "Return the reciprocal of the rational number X, or zero if X is zero."
  (let ((a (tel--rat-as x)))
    (if (zerop (tel-rat-value-num a))
        (tel--rat-make 0 1)
      (tel--rat-normalize (tel-rat-value-den a) (tel-rat-value-num a)))))

(defun rat-abs (x)
  "Return the absolute value of the rational number X."
  (let ((a (tel--rat-as x)))
    (tel--rat-make (abs (tel-rat-value-num a)) (tel-rat-value-den a))))

(defun rat-pow (x n)
  "Return the rational number X raised to the natural power N."
  (let ((result (tel--rat-make 1 1)) (base (tel--rat-as x)))
    (dotimes (_ n result)
      (setq result (rat-mul result base)))))

(defun rat-lt (x y)
  "Return non-nil if rational X is less than rational Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (< (* (tel-rat-value-num a) (tel-rat-value-den b))
       (* (tel-rat-value-num b) (tel-rat-value-den a)))))

(defun rat-le (x y)
  "Return non-nil if rational X is at most rational Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (<= (* (tel-rat-value-num a) (tel-rat-value-den b))
        (* (tel-rat-value-num b) (tel-rat-value-den a)))))

(defun rat-gt (x y)
  "Return non-nil if rational X is greater than rational Y."
  (rat-lt y x))

(defun rat-ge (x y)
  "Return non-nil if rational X is at least rational Y."
  (rat-le y x))

(defun rat-eq (x y)
  "Return non-nil if rational X equals rational Y."
  (let ((a (tel--rat-as x)) (b (tel--rat-as y)))
    (and (= (tel-rat-value-num a) (tel-rat-value-num b))
         (= (tel-rat-value-den a) (tel-rat-value-den b)))))

(defun rat-ne (x y)
  "Return non-nil if rational X differs from rational Y."
  (not (rat-eq x y)))

(defun tel-nodup-p (xs)
  "Return non-nil if the list XS has no duplicate elements."
  (equal (length xs) (length (seq-uniq xs))))

(defun tel-sorted-p (r xs)
  "Return non-nil if relation R holds for every earlier-later pair in XS."
  (cl-loop for (x . rest) on xs
           always (cl-every (lambda (y) (funcall r x y)) rest)))

(defun tel-permutation-p (xs ys)
  "Return non-nil if XS and YS have the same elements equally often."
  (and (= (length xs) (length ys))
       (cl-every (lambda (x) (= (cl-count x xs :test #'equal)
                                (cl-count x ys :test #'equal)))
                 xs)))

(defun tel-prefix-p (xs ys)
  "Return non-nil if the list XS is a prefix of the list YS."
  (and (<= (length xs) (length ys))
       (equal xs (take (length xs) ys))))

(defun tel-suffix-p (xs ys)
  "Return non-nil if the list XS is a suffix of the list YS."
  (and (<= (length xs) (length ys))
       (equal xs (nthcdr (- (length ys) (length xs)) ys))))

(defun tel-subsequence-p (xs ys)
  "Return non-nil if XS is YS with some elements left out."
  (progn (while (and xs ys)
           (when (equal (car xs) (car ys)) (pop xs))
           (pop ys))
         (null xs)))

(defconst tel--bin
  (expand-file-name "../bin/tel"
                    (file-name-directory (or load-file-name buffer-file-name
                                             default-directory)))
  "The `tel' command that belongs to this library.")

(defmacro tel-declare (_name _args &rest _options)
  "Declare the types of the function NAME, so theorems can mention it.

\(tel-declare NAME ((ARG TYPE)...) :returns TYPE [:types (A...)]
             [:requires PROP] [:termination-by TERM] [:using (FACT...)]
             [:loops ((LOOP ((VAR TYPE)...) TYPE OPTION...)...)])

Expands to nil."
  (declare (indent 1))
  nil)

(defmacro tel-theorem (_name _args &rest _options)
  "State a theorem NAME and give its proof.

\(tel-theorem NAME ((ARG TYPE)...) :prop STATEMENT :by PROOF)

PROOF is a tactic such as (omega), or a list of tactics.  Several tactics
may also follow :by directly, without an extra list.  Instead of :by,
:by-lean takes a string of Lean tactics.  Expands to nil."
  (declare (indent 2))
  nil)

(defmacro tel-type (_name _type)
  "Declare a type NAME for use in `tel-declare' and `tel-theorem'.

\(tel-type NAME (member SYMBOL...))       one of these symbols
\(tel-type NAME (struct (SLOT TYPE)...))  the structure of cl-defstruct NAME
\(tel-type NAME (or SYMBOL (SYMBOL TYPE...) ...))  a symbol, or a list that
                                          starts with one; NAME can recur
\(tel-type NAME (lean \"TYPE\"))          NAME is a Lean type such as ℝ

Expands to nil."
  (declare (indent 1))
  nil)

(defmacro tel-import (&rest _modules)
  "Import the Lean modules MODULES, such as Mathlib.
Each module is a symbol, for example (tel-import Mathlib.Algebra.Order.Ring).
The imports are placed at the top of the generated Lean file.
Expands to nil."
  nil)

(defmacro tel-external (_name _args &rest _options)
  "Declare NAME as a Lean-only function from an external library.

\(tel-external NAME ((ARG TYPE)...) :returns TYPE :lean \"TERM\")

TERM is a Lean function of the arguments, such as \"Real.sin\".
Calls to NAME in TEL statements and proofs become applications of TERM.
There is no Emacs implementation, so functions using NAME are not
checked by `tel diff-test'."
  (declare (indent 1))
  nil)

(defmacro tel-relation (_name _args &rest _rules)
  "Define the relation NAME as what its rules give.

\(tel-relation NAME ((ARG TYPE)...) [:types (A...)] RULE...)

A rule is (RULE-NAME ((VAR TYPE)...) PREMISE... [:then] (NAME TERM...)).
Expands to nil."
  (declare (indent 2))
  nil)

(defmacro tel-lean (_text)
  "Put TEXT, which is Lean source, into the generated file.
Expands to nil."
  nil)

;;;###autoload
(defun tel-check (file)
  "Check the theorems in FILE with `compile'."
  (interactive (list (or buffer-file-name (read-file-name "Check file: "))))
  (compile (mapconcat #'shell-quote-argument
                      (list tel--bin "check" (expand-file-name file)) " ")))

(provide 'tel)
;;; tel.el ends here
