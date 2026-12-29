;;; tel-program-test.el --- Level 2, programs as data -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-program-translation ()
  (pcase-dolist
      (`(,form ,lean)
       '(("(if ,c 1 -2 x)" "(.cond c (.const (.int 1)) (.progn (.const (.int (-2))) (.var \"x\")))")
         ("(if x nil)" "(.cond (.var \"x\") (.const .nil) (.const .nil))")
         ("(setq x (f \"a\\\"\" t))" "(.setq \"x\" (.call \"f\" [(.const (.str \"a\\\"\")), (.const (.sym \"t\"))]))")
         ("(let ((x 1)) (while x (g)))" "(.let \"x\" (.const (.int 1)) (.while (.var \"x\") (.call \"g\" [])))")
         ("(condition-case nil ,c (error '(a)))" "(.protect c (.const (.cons (.sym \"a\") .nil)))")))
    (should (equal (tel-test-statement "((c expr))" (format "(same-eval `%s c)" form))
                   (format "Tel.Lisp.SameEval %s c" lean)))))

(ert-deftest tel-program-rejections ()
  (dolist (form '("(when a b)" "(catch 'a b)" "(let* ((x 1)) x)" "(setq x 1 y 2)" "(cond (t 1))"
                  "(and a b)" "[1 2]" "(f . x)" "(lambda (x) x)" ",n" "(condition-case e a (error b))"))
    (should-error (tel-test-statement "((n nat) (c expr))" (format "(same-eval `%s c)" form)))))

(ert-deftest tel-program-example ()
  (let ((r (tel-check-file (expand-file-name "examples/if-not.el" tel-root))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

;;; tel-program-test.el ends here
