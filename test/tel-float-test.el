;;; tel-float-test.el --- Floating-point values and math functions -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-floats "
\(defun ar (x y)
  (list (+ x y) (- x y) (* x y) (/ x y) (- x) (+ x 1) (- y 1)
        (abs x) (max x y) (min x y)))
\(tel-declare ar ((x float) (y float)) :returns (list float))
\(defun mixed (x n i)
  (list (= x n) (/= x n) (< i x) (>= x i) (zerop x)))
\(tel-declare mixed ((x float) (n nat) (i int)) :returns (list bool))
\(defun mixed-arith (x n i)
  (list (+ x n) (* i x) (/ n 2.0) (expt x i)))
\(tel-declare mixed-arith ((x float) (n nat) (i int)) :returns (list float))
\(defun math (x y)
  (list (sin x) (cos x) (tan x) (asin x) (acos x) (atan x) (atan x y)
        (sqrt x) (exp x) (log x) (log x y) (ffloor x) (fceiling x) (float y)))
\(tel-declare math ((x float) (y float)) :returns (list float))
\(defun pow (x y) (expt x y))
\(tel-declare pow ((x float) (y float)) :returns float)
\(defun np (x) (isnan (sqrt x)))
\(tel-declare np ((x float)) :returns bool)"

  "Functions on floats, including trig and mixed arithmetic.")

(ert-deftest tel-floats-agree-with-emacs ()
  (let ((p (tel-test-read tel-test-floats)))
    (should (equal (tel-program-errors p) nil))
    (let ((results (tel-diff-test-program p 80 "seed")))
      (should (= (length results) 6))
      (pcase-dolist (`(,item ,tested ,mismatches) results)
        (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
        (should (> tested 3))))))

(ert-deftest tel-float-theorems ()
  (let ((r (tel-check-program (tel-test-read "
\(defun quad (x) (+ (* x x) 1.0))
\(tel-declare quad ((x float)) :returns float)
\(defun angle (x) (sin x))
\(tel-declare angle ((x float)) :returns float)
\(tel-theorem arithmetic () :prop (= (quad 3.0) 10.0) :by (decide))
\(tel-theorem converted () :prop (= (quad (float 3)) 10.0) :by (decide))
\(tel-theorem comparisons () :prop (and (< 1.0 2.0) (not (< 2.0 2.0))
                                      (= 0.0 -0.0) (not (/= 0.0 -0.0))
                                      (/= 1.0 2.0))
 :by (decide))
\(tel-theorem pi-approx () :prop (and (< 3.14159 float-pi) (< float-pi 3.1416))
 :by (decide))
\(tel-theorem trig-is-a-function ((x float))
 :prop (equal (angle x) (sin x)) :by (rfl))
\(tel-theorem trig-reflexive ((x float))
 :prop (equal (cos x) (cos x)) :by (rfl))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-float-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (x) (sin x)) (tel-declare f ((x string)) :returns float)" "not a number")
         ("(defun f (x) (number-to-string x)) (tel-declare f ((x float)) :returns string)"
          "number-to-string takes an integer")
         ("(defun f (x) (max x 2)) (tel-declare f ((x float)) :returns float)"
          "max and min need all float arguments")
         ("(defun f (x) (% x 2.0)) (tel-declare f ((x float)) :returns float)"
          "not supported on floats")
         ("(defun f () (list 1 2.0)) (tel-declare f () :returns (list float))" "float is needed")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors)))))))

;;; tel-float-test.el ends here
