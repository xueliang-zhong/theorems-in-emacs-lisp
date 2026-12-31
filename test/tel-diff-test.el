;;; tel-diff-test.el --- Differential testing -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-operators "
\(defun ar (a b) (+ (* a b) (- a b) (max a b 3) (min a -2) (1+ a) (1- b) (abs a) (- a)))
\(tel-declare ar ((a int) (b int)) :returns int)
\(defun di (a b) (list (/ a b) (% a b) (mod a b) (/ a -3) (mod a -3) (% b 5)))
\(tel-declare di ((a int) (b int)) :returns (list int) :requires (/= b 0))
\(defun dn (a b) (list (/ a b) (% a b) (mod a b)))
\(tel-declare dn ((a nat) (b nat)) :returns (list nat) :requires (> b 0))
\(defun cmp (a b) (list (< a b) (<= a b) (> a b) (>= a b) (= a b) (/= a b) (eql a b)
                       (zerop a) (natnump b) (< a b 5) (not (< a b))))
\(tel-declare cmp ((a int) (b int)) :returns (list bool))
\(defun lo (p q) (list (and p q) (or p q) (not p) (eq p q) (and) (or) (if p q nil)))
\(tel-declare lo ((p bool) (q bool)) :returns (list bool))
\(defun li (xs ys n)
  (list (append xs ys nil) (reverse xs) (cdr ys) (nthcdr n xs) (take n ys) (cons n xs)
        (list (length xs) (if xs (car xs) 0) (if (< n (length ys)) (nth n ys) 1))
        (when (member n xs) '(1)) (unless (consp ys) (list n))))
\(tel-declare li ((xs (list nat)) (ys (list nat)) (n nat)) :returns (list (list nat)))
\(defun sc (x y) (let ((x y) (y x)) (let* ((x (+ x 1)) (y (- x y))) (cond ((> x 3) y) ((< y 0) x)
   (t (progn 7))))))
\(tel-declare sc ((x int) (y int)) :returns int)
\(defun co (x y) (and (or x (> y 2)) t))
\(tel-declare co ((x (list bool)) (y nat)) :returns bool)"
  "Functions that use every operator the translator knows.")

(ert-deftest tel-diff-operators-agree ()
  "Each supported operator means the same in Emacs and in Lean."
  (let ((p (tel-test-read tel-test-operators)))
    (should (equal (tel-program-errors p) nil))
    (let ((results (tel-diff-test-program p 60 "seed")))
      (should (= (length results) 8))
      (pcase-dolist (`(,item ,tested ,mismatches) results)
        (should (equal (list (tel-item-name item) mismatches)
                       (list (tel-item-name item) nil)))
        (should (> tested 3))))))

(ert-deftest tel-diff-finds-differences ()
  "A definition that does not match the Elisp code is reported."
  (let* ((p (tel-test-read "(defun f (a) (/ a 2)) (tel-declare f ((a int)) :returns int)"))
         (item (car (tel-program-items p))))
    ;; Lean's own division on Int rounds differently for negative numbers.
    (setf (tel-item-head item) "def f (a : Int) : Int :=\n  a / 2")
    (pcase-let ((`((,_ ,_ ,mismatches)) (tel-diff-test-program p 60 "seed")))
      (should mismatches)
      (should (cl-every (lambda (m) (< (caar m) 0)) mismatches)))))

(ert-deftest tel-diff-does-not-touch-emacs ()
  (let ((p (tel-test-read "(defun string-trim (n) (+ n 1)) (tel-declare string-trim ((n nat)) :returns nat)")))
    (tel--closures (tel--declared p))
    (should (equal (string-trim " a ") "a"))))

(ert-deftest tel-diff-precondition-excludes-small-inputs ()
  (let ((p (tel-test-read "(defun f (n) (- n 7)) (tel-declare f ((n nat)) :returns nat :requires (> n 7))")))
    (pcase-let ((`((,_ ,tested ,mismatches)) (tel-diff-test-program p 50 "seed")))
      (should (> tested 3))
      (should-not mismatches))))

;;; tel-diff-test.el ends here
