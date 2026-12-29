;;; if-not.el --- A rewrite rule from tuned-elisp-compile -*- lexical-binding: t; -*-

;; The compiler turns (if (not c) a b) into (if c b a).  That is correct
;; for all expressions c, a and b, whatever they do: from every starting
;; state both sides give the same value, the same state and the same
;; error, or both run forever.

(require 'tel)

(tel-theorem if-not-swap ((c expr) (a expr) (b expr))
  :prop (same-eval `(if (not ,c) ,a ,b)
                   `(if ,c ,b ,a))
  :by (same-eval))

;; The branches have to change places; this shows that the model can tell.
;; The counterexample speaks about the model itself, hence the Lean text.
(tel-theorem if-not-needs-swap ()
  :prop (not (forall ((c expr) (a expr) (b expr))
               (same-eval `(if (not ,c) ,a ,b)
                          `(if ,c ,a ,b))))
  :by-lean "intro h
            have := h (.const .nil) (.const (.int 1)) (.const (.int 2))
              (fun _ _ _ _ _ => False) ⟨fun _ => none, []⟩ (.value (.int 1)) ⟨fun _ => none, []⟩
            simp [Tel.Lisp.eval_cond, Tel.Lisp.eval_not, Tel.Lisp.eval_const,
                  Tel.Lisp.Value.not, Tel.Lisp.Value.t] at this")

;;; if-not.el ends here
