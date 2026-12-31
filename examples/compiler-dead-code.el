;;; compiler-dead-code.el --- Dead branches and simplified control flow -*- lexical-binding: t; -*-

;; Classic compiler optimizations remove unreachable branches and simplify
;; conditions.  Here they are proved as program equivalences: both sides
;; have the same outcome and the same final state from every starting
;; state, for every choice of the other functions.

(require 'tel)

(tel-theorem if-true-elim ((a expr) (b expr))
  :prop (same-eval `(if t ,a ,b) a)
  :by (same-eval))

(tel-theorem if-false-elim ((a expr) (b expr))
  :prop (same-eval `(if nil ,a ,b) b)
  :by (same-eval))

(tel-theorem double-not-elim ((c expr) (a expr) (b expr))
  :prop (same-eval `(if (not (not ,c)) ,a ,b)
                   `(if ,c ,a ,b))
  :by (same-eval))

(tel-theorem while-nil-elim ((body expr))
  :prop (same-eval `(while nil ,body) 'nil)
  :by-lean "intro F s r s'
            have hc : ∀ s, Tel.Lisp.Eval F (.const .nil) s (.value .nil) s :=
              fun s => .const
            constructor
            · intro h
              cases h with
              | whileDone hn =>
                simp [Tel.Lisp.eval_const] at hn
                obtain ⟨rfl, rfl⟩ := hn
                exact .const
              | whileStep hn hv _ _ =>
                simp [Tel.Lisp.eval_const] at hn
                exact False.elim (absurd hn.1 hv)
              | whileTest hn =>
                simp [Tel.Lisp.eval_const] at hn
              | whileBody hn hv _ =>
                simp [Tel.Lisp.eval_const] at hn
                exact False.elim (absurd hn.1 hv)
            · intro h
              cases h with
              | const => exact .whileDone .const")

;;; compiler-dead-code.el ends here
