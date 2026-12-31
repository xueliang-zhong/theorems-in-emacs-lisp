;;; tel-mutual-test.el --- Mutually recursive functions -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-mutual "
\(defun ev (n) (if (= n 0) t (od (- n 1))))
\(tel-declare ev ((n nat)) :returns bool :termination-by n)
\(defun od (n) (if (= n 0) nil (ev (- n 1))))
\(tel-declare od ((n nat)) :returns bool :termination-by n)
\(tel-type entry (or (tag nat) (section string (list entry))))
\(defun flat (e) (pcase e (`(tag ,n) (list n)) (`(section ,_ ,es) (flats es))))
\(defun flats (es) (pcase es ('nil nil) (`(,e . ,rest) (append (flat e) (flats rest)))))
\(tel-declare flat ((e entry)) :returns (list nat))
\(tel-declare flats ((es (list entry))) :returns (list nat))
\(defun tags (e) (pcase e (`(tag ,_) 1) (`(section ,_ ,es) (tags* es))))
\(defun tags* (es) (pcase es (`(,e . ,rest) (+ (tags e) (tags* rest))) (_ 0)))
\(tel-declare tags ((e entry)) :returns nat)
\(tel-declare tags* ((es (list entry))) :returns nat)
\(defun ends (xs) (pcase xs (`(,a) (list a)) (`(,a . ,rest) (cons a (last rest))) (_ '(0))))
\(tel-declare ends ((xs (list nat))) :returns (list nat))"
  "Functions that call each other, and a type with lists of itself.")

(ert-deftest tel-mutual-agrees-with-emacs ()
  (let ((p (tel-test-read tel-test-mutual)))
    (should (equal (tel-program-errors p) nil))
    (let ((results (tel-diff-test-program p 60 "seed")))
      (should (= (length results) 7))
      (pcase-dolist (`(,item ,tested ,mismatches) results)
        (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
        (should (> tested 8))))))

(ert-deftest tel-mutual-theorems ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-mutual "
\(tel-theorem parity ()
  :prop (and (forall ((n nat)) (iff (ev n) (= (% n 2) 0))) (forall ((n nat)) (iff (od n) (= (% n 2) 1))))
  :by ((mutual-induction ev) (all-goals (grind ev od))))
\(tel-theorem even-double ((n nat)) :prop (ev (* 2 n)) :by ((have p :from parity) (grind)))
\(tel-theorem count ()
  :prop (and (forall ((e entry)) (= (length (flat e)) (tags e)))
             (forall ((es (list entry))) (= (length (flats es)) (tags* es))))
  :by ((mutual-induction flat) (all-goals (grind flat flats tags tags*))))"))))) 
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-mutual-text ()
  (let ((text (car (tel-generate (tel-test-read tel-test-mutual)))))
    (should (string-search "mutual\ndef ev (n : Nat) : Bool :=" text))
    (should (= 3 (cl-count "mutual" (split-string text "\n") :test #'equal)))))

(ert-deftest tel-mutual-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (n) (if (= n 0) 0 (g (- n 1)))) (defun g (n) (if (= n 0) 0 (f (- n 1))))
(tel-declare f ((n nat)) :returns nat :termination-by n) (tel-declare g ((n nat)) :returns nat)"
          "g needs :termination-by, since f has it")
         ("(defun f (n) (g n)) (defun g (n) n) (tel-declare f ((n nat)) :returns nat) (tel-declare g ((n nat)) :returns nat)"
          "g needs a tel-declare before this use")
         ("(defun f (n) n) (tel-declare f ((n nat)) :returns nat) (tel-theorem a () :prop t :by (mutual-induction f))"
          "is not one of several")
         ("(tel-type e (or a (b (list e)))) (defun f (x y) (equal x y)) (tel-declare f ((x e) (y e)) :returns bool)"
          "contains lists of itself")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors))))))
  (pcase-dolist
      (`(,theorem ,message)
       '(("(tel-theorem a ((n nat)) :prop (ev n) :by (mutual-induction ev))" "for ev, od, in this order")
         ("(tel-theorem a () :prop (and (forall ((n int)) t) (forall ((n nat)) t)) :by (mutual-induction ev))"
          "the part for ev must be")
         ("(tel-theorem a ((n nat)) :prop (ev n) :by (fun-induction (ev n)))" "use (mutual-induction ev)")))
    (should (string-match-p (regexp-quote message)
                            (nth 2 (car (tel-test-errors (concat tel-test-mutual theorem))))))))

;;; tel-mutual-test.el ends here
