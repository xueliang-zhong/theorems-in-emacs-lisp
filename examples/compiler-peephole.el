;;; compiler-peephole.el --- Peephole rewrites for sequential code -*- lexical-binding: t; -*-

;; Peephole optimizations rewrite a small window of code without looking
;; at the rest of the program.  These rules drop a discarded constant
;; from a progn and merge two identical branches of an if.

(require 'tel)

(tel-theorem progn-drop-constant ((a expr))
  :prop (same-eval `(progn 1 ,a) a)
  :by-lean "intro F s r s'
            constructor
            · intro h
              cases h with
              | progn h1 ha =>
                simp [Tel.Lisp.eval_const] at h1
                obtain ⟨rfl, rfl⟩ := h1
                exact ha
              | prognSignal h1 =>
                simp [Tel.Lisp.eval_const] at h1
            · intro h
              exact .progn .const h")

(tel-theorem progn-drop-nil ((a expr))
  :prop (same-eval `(progn nil ,a) a)
  :by-lean "intro F s r s'
            constructor
            · intro h
              cases h with
              | progn h1 ha =>
                simp [Tel.Lisp.eval_const] at h1
                obtain ⟨rfl, rfl⟩ := h1
                exact ha
              | prognSignal h1 =>
                simp [Tel.Lisp.eval_const] at h1
            · intro h
              exact .progn .const h")

(tel-theorem if-same-branch ((c expr) (a expr))
  :prop (same-eval `(if ,c ,a ,a) `(progn ,c ,a))
  :by-lean "intro F s r s'
            constructor
            · intro h
              cases h with
              | condThen hc hv ha => exact .progn hc ha
              | condElse hc ha => exact .progn hc ha
              | condSignal hc => exact .prognSignal hc
            · intro h
              cases h with
              | progn hc ha =>
                rename_i v s1
                by_cases hv : v = .nil
                · subst v
                  exact .condElse hc ha
                · exact .condThen hc hv ha
              | prognSignal hc => exact .condSignal hc")

;;; compiler-peephole.el ends here
