;;; cantor-diagonal.el --- Cantor's diagonal argument -*- lexical-binding: t; -*-

;; Given any sequence f of Boolean sequences, the diagonal sequence
;; differs from row k at position k.  Hence no sequence lists all
;; Boolean sequences: the powerset of the naturals is uncountable.

(require 'tel)

(defun cantor-diagonal-bit (f n)
  "Return the negation of row N at column N of F."
  (declare (ftype (function ((function (natnum) (function (natnum) boolean)) natnum) boolean)))
  (not (funcall (funcall f n) n)))
(tel-declare cantor-diagonal-bit
  ((f (function (nat) (function (nat) bool))) (n nat))
  bool)

(tel-theorem cantor-diagonal ((f (function (nat) (function (nat) bool))))
  :prop (∀ ((k nat))
          (∃ ((n nat))
            (not (iff (cantor-diagonal-bit f n)
                      (funcall (funcall f k) n)))))
  :by ((intro k)
       (exists k)
       (unfold cantor-diagonal-bit)
       (grind)))

;;; cantor-diagonal.el ends here
