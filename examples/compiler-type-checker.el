;;; compiler-type-checker.el --- A tiny type checker and its soundness -*- lexical-binding: t; -*-

;; A classic compiler front-end problem: infer the type of an expression
;; and prove the checker sound.  Expressions have integer and boolean
;; literals, addition, comparison and conditional.  infer returns tint,
;; tbool or nil when the expression is ill typed.  infer-sound says that
;; whenever inference succeeds, evaluating the expression produces a
;; value of the inferred type.

(require 'tel)

(tel-type ty (member tint tbool))
(tel-type value (or (vint int) (vbool bool)))
(tel-type texpr
  (or (lit int) (truth bool) (add texpr texpr)
      (lt texpr texpr) (if texpr texpr texpr)))

(defun infer (e)
  "Return the type of E, or nil if E is ill typed."
  (pcase e
    (`(lit ,_) 'tint)
    (`(truth ,_) 'tbool)
    (`(add ,a ,b)
     (if (and (equal (infer a) 'tint)
              (equal (infer b) 'tint))
         'tint
       nil))
    (`(lt ,a ,b)
     (if (and (equal (infer a) 'tint)
              (equal (infer b) 'tint))
         'tbool
       nil))
    (`(if ,c ,a ,b)
     (let ((tc (infer c)) (ta (infer a)) (tb (infer b)))
       (if (and (equal tc 'tbool) (equal ta tb))
           ta
         nil)))
    (_ nil)))
(tel-declare infer ((e texpr)) :returns (or null ty))

(defun eval-expr (e)
  "Return the value of E.  The fallbacks are never reached on well-typed expressions."
  (pcase e
    (`(lit ,n) (list 'vint n))
    (`(truth ,b) (list 'vbool b))
    (`(add ,a ,b)
     (pcase (eval-expr a)
       (`(vint ,x)
        (pcase (eval-expr b)
          (`(vint ,y) (list 'vint (+ x y)))
          (_ (list 'vint 0))))
       (_ (list 'vint 0))))
    (`(lt ,a ,b)
     (pcase (eval-expr a)
       (`(vint ,x)
        (pcase (eval-expr b)
          (`(vint ,y) (list 'vbool (< x y)))
          (_ (list 'vbool nil))))
       (_ (list 'vbool nil))))
    (`(if ,c ,a ,b)
     (pcase (eval-expr c)
       (`(vbool ,p) (if p (eval-expr a) (eval-expr b)))
       (_ (list 'vint 0))))
    (_ (list 'vint 0))))
(tel-declare eval-expr ((e texpr)) :returns value)

(defun value-type (v)
  "Return the type of the runtime value V."
  (pcase v
    (`(vint ,_) 'tint)
    (`(vbool ,_) 'tbool)
    (_ 'tint)))
(tel-declare value-type ((v value)) :returns ty)

(tel-theorem infer-sound ((e texpr))
  :prop (implies (not (equal (infer e) nil))
                 :then (equal (value-type (eval-expr e)) (infer e)))
  :by (induction e
        ((lit n)
         (intro h)
         (simp infer eval-expr value-type))
        ((truth b)
         (intro h)
         (simp infer eval-expr value-type))
        ((add a b iha ihb)
         (intro h)
         (simp infer :at h)
         (grind infer eval-expr value-type))
        ((lt a b iha ihb)
         (intro h)
         (simp infer :at h)
         (grind infer eval-expr value-type))
        ((if c a b ihc iha ihb)
         (intro h)
         (simp infer :at h)
         (have hc (equal (infer c) 'tbool) :by (grind))
         (have hab (equal (infer a) (infer b)) :by (grind))
         (have hna (not (equal (infer a) nil)) :by (grind))
         (have nc (not (equal (infer c) nil)) :by (grind))
         (have ec :from (ihc nc))
         (have vtc (equal (value-type (eval-expr c)) 'tbool) :by (grind))
         (cases (eval-expr c) :as ev
           ((vint n)
            (rw ev :at vtc)
            (simp value-type :at vtc))
           ((vbool p)
            (grind infer eval-expr value-type))))))

(tel-theorem infer-rejects-mixed-if ()
  :prop (equal (infer '(if (truth t) (lit 1) (truth nil))) nil)
  :by (decide))

(tel-theorem infer-accepts-example ()
  :prop (and (equal (infer '(add (lit 1) (lit 2))) 'tint)
             (equal (infer '(if (lt (lit 1) (lit 2))
                                (lit 3)
                                (add (lit 4) (lit 5))))
                    'tint))
  :by (decide))

;;; compiler-type-checker.el ends here
