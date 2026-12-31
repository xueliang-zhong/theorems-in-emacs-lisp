;;; compiler-stack-machine.el --- Correctness of a stack-machine compiler -*- lexical-binding: t; -*-

;; A classic code-generation exercise: compile an arithmetic expression
;; tree to postfix instructions for a stack machine, then prove that the
;; generated code computes the same value as direct evaluation.
;;
;; A code sequence is either HALT, or an instruction followed by more
;; code: PUSH n, IADD, or IMUL.  A stack is EMPTY or has a TOP value over
;; another stack.  compile-exp carries a continuation REST, so that running
;; the code for a subtree continues with whatever instructions follow it.

(require 'tel)

(tel-type aexpr (or (lit int) (add aexpr aexpr) (mul aexpr aexpr)))
(tel-type code (or halt (push int code) (iadd code) (imul code)))
(tel-type stack (or empty (top int stack)))

(defun expr-eval (e)
  "Return the value of the arithmetic expression E."
  (pcase e
    (`(lit ,n) n)
    (`(add ,a ,b) (+ (expr-eval a) (expr-eval b)))
    (`(mul ,a ,b) (* (expr-eval a) (expr-eval b)))))
(tel-declare expr-eval ((e aexpr)) :returns int)

(defun compile-exp (e rest)
  "Return postfix code for E followed by the code REST."
  (pcase e
    (`(lit ,n) (list 'push n rest))
    (`(add ,a ,b) (compile-exp a (compile-exp b (list 'iadd rest))))
    (`(mul ,a ,b) (compile-exp a (compile-exp b (list 'imul rest))))))
(tel-declare compile-exp ((e aexpr) (rest code)) :returns code)

(defun run-code (code st)
  "Run CODE on stack ST and return the final stack."
  (pcase code
    ('halt st)
    (`(push ,n ,rest) (run-code rest (list 'top n st)))
    (`(iadd ,rest)
     (pcase st
       (`(top ,b (top ,a ,more)) (run-code rest (list 'top (+ a b) more)))
       (_ st)))
    (`(imul ,rest)
     (pcase st
       (`(top ,b (top ,a ,more)) (run-code rest (list 'top (* a b) more)))
       (_ st)))
    (_ st)))
(tel-declare run-code ((code code) (st stack)) :returns stack)

(tel-theorem compile-exp-correct
    ((e aexpr) (rest code) (st stack))
  :prop (equal (run-code (compile-exp e rest) st)
               (run-code rest (list 'top (expr-eval e) st)))
  :by (induction e :generalizing (rest st)
        ((lit n)
         (simp compile-exp run-code expr-eval))
        ((add a b iha ihb)
         (simp compile-exp)
         (rw (iha (compile-exp b (list 'iadd rest)) st))
         (rw (ihb (list 'iadd rest) (list 'top (expr-eval a) st)))
         (simp run-code)
         (rw expr-eval))
        ((mul a b iha ihb)
         (simp compile-exp)
         (rw (iha (compile-exp b (list 'imul rest)) st))
         (rw (ihb (list 'imul rest) (list 'top (expr-eval a) st)))
         (simp run-code)
         (rw expr-eval))))

(tel-theorem compile-exp-correct-from-empty ((e aexpr))
  :prop (equal (run-code (compile-exp e 'halt) 'empty)
               (list 'top (expr-eval e) 'empty))
  :by ((have all :from (compile-exp-correct e 'halt 'empty))
       (simp run-code :at all)
       (exact all)))

(tel-theorem compile-exp-example ()
  :prop (equal (run-code (compile-exp '(add (lit 1) (mul (lit 2) (lit 3))) 'halt)
                         'empty)
               (list 'top 7 'empty))
  :by (decide))

;;; compiler-stack-machine.el ends here
