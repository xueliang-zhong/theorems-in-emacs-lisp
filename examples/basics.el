;;; basics.el --- Small theorems -*- lexical-binding: t; -*-

(require 'tel)

(tel-theorem add-swap ((a nat) (b nat))
  :prop (= (+ a b) (+ b a))
  :by (omega))

(tel-theorem append-length ((xs (list int)) (ys (list int)))
  :prop (= (length (append xs ys)) (+ (length xs) (length ys)))
  :by (simp))

(tel-theorem pred-succ ((n nat))
  :prop (implies (> n 0) :then (= (+ (- n 1) 1) n))
  :by ((intro h)
       (omega)))

;; Any Lean proof can be given as text.
(tel-theorem double-negation ((p prop))
  :prop (implies (not (not p)) :then p)
  :by-lean "intro h
            exact Classical.byContradiction h")

;;; basics.el ends here
