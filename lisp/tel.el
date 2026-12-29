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

(defconst tel--bin
  (expand-file-name "../bin/tel"
                    (file-name-directory (or load-file-name buffer-file-name
                                             default-directory)))
  "The `tel' command that belongs to this library.")

(defmacro tel-declare (_name _args _return-type &rest _options)
  "Declare the types of the function NAME, so theorems can mention it.

\(tel-declare NAME ((ARG TYPE)...) RETURN-TYPE [:types (A...)]
             [:requires PROP] [:termination-by TERM] [:using (FACT...)]
             [:loops ((LOOP ((VAR TYPE)...) TYPE OPTION...)...)])

Expands to nil."
  (declare (indent 1))
  nil)

(defmacro tel-theorem (_name _args &rest _options)
  "State a theorem NAME and give its proof.

\(tel-theorem NAME ((ARG TYPE)...) :prop STATEMENT :by PROOF)

PROOF is a tactic such as (omega), or a list of tactics.  Instead of :by,
:by-lean takes a string of Lean tactics.  Expands to nil."
  (declare (indent 2))
  nil)

(defmacro tel-type (_name _type)
  "Declare a type NAME for use in `tel-declare' and `tel-theorem'.

\(tel-type NAME (member SYMBOL...))       one of these symbols
\(tel-type NAME (struct (SLOT TYPE)...))  the structure of cl-defstruct NAME
\(tel-type NAME (or SYMBOL (SYMBOL TYPE...) ...))  a symbol, or a list that
                                          starts with one; NAME can recur

Expands to nil."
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
