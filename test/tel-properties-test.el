;;; tel-properties-test.el --- Properties of lists -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-sorting "
\(defun insert (x xs)
  (cond ((null xs) (list x)) ((<= x (car xs)) (cons x xs)) (t (cons (car xs) (insert x (cdr xs))))))
\(tel-declare insert ((x int) (xs (list int))) :returns (list int)
  :requires (tel-sorted-p #'<= xs) :termination-by (length xs))
\(defun lowest (xs) (car xs))
\(tel-declare lowest ((xs (list int))) :returns int :requires (and xs (tel-sorted-p #'<= xs)))
"
  "Functions that need a sorted list.")

(ert-deftest tel-properties-statements ()
  (pcase-dolist
      (`(,form ,lean)
       '(("(tel-nodup-p xs)" "xs.Nodup")
         ("(tel-sorted-p #'<= xs)" "xs.Pairwise (fun x y => x ≤ y)")
         ("(tel-sorted-p (lambda (a b) (< (* 2 a) b)) xs)" "xs.Pairwise (fun a b => 2 * a < b)")
         ("(not (tel-permutation-p xs (reverse ys)))" "¬ xs.Perm (ys.reverse)")
         ("(implies (tel-prefix-p xs ys) (tel-suffix-p nil ys))"
          "xs <+: ys → ([] : List Nat) <:+ ys")
         ("(tel-subsequence-p '(1) xs)" "([1] : List Nat).Sublist xs")))
    (should (equal (string-replace "(ys.reverse)" "ys.reverse"
                                   (tel-test-statement "((xs (list nat)) (ys (list nat)))" form))
                   (string-replace "(ys.reverse)" "ys.reverse" lean)))))

(ert-deftest tel-properties-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (xs) (tel-nodup-p xs)) (tel-declare f ((xs (list nat))) :returns bool)"
          "in a statement")
         ("(tel-theorem a ((n nat)) :prop (tel-nodup-p n))" "not a list")
         ("(tel-theorem a ((xs (list nat))) :prop (tel-sorted-p xs))" "wrong number")
         ("(tel-theorem a ((xs (list nat))) :prop (tel-nodup-p xs) :by (simp tel-prefix-p))"
          "simp cannot use tel-prefix-p; try grind")
         ("(tel-theorem a ((xs (list nat))) :prop (tel-nodup-p xs) :by (exact tel-nodup-p))"
          "not a declared function")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors))))))
  ;; A function of the file has the name to itself.
  (should-not (tel-test-errors "(defun tel-sorted-p (xs) (null xs)) (tel-declare tel-sorted-p ((xs (list nat))) :returns bool)
\(tel-theorem a () :prop (tel-sorted-p nil) :by (simp tel-sorted-p))")))

(ert-deftest tel-properties-in-emacs ()
  "The TEL property predicates are real Emacs Lisp functions."
  (should (equal
           (list (tel-nodup-p '(1 2 3)) (tel-nodup-p '(1 2 1))
                 (tel-sorted-p #'<= '(1 2 2)) (tel-sorted-p #'< '(1 2 2))
                 (tel-permutation-p '(1 2 1) '(2 1 1))
                 (tel-permutation-p '(1 2 2) '(2 1 1))
                 (tel-prefix-p '(1) '(1 2)) (tel-prefix-p '(1 2) '(1))
                 (tel-suffix-p '(2) '(1 2)) (tel-suffix-p '(1) '(1 2))
                 (tel-subsequence-p '(1 3) '(1 2 3))
                 (tel-subsequence-p '(3 1) '(1 2 3)))
           '(t nil t nil t nil t nil t nil t nil))))

(ert-deftest tel-properties-requires ()
  (let ((p (tel-test-read tel-test-sorting)))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 40 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 10)))))

(ert-deftest tel-properties-theorems ()
  "Sorting is correct, without a word of Lean."
  (let ((r (tel-check-program (tel-test-read (concat "
\(defun insert (x xs)
  (cond ((null xs) (list x)) ((<= x (car xs)) (cons x xs)) (t (cons (car xs) (insert x (cdr xs))))))
\(tel-declare insert ((x int) (xs (list int))) :returns (list int) :termination-by (length xs))
\(defun isort (xs) (if xs (insert (car xs) (isort (cdr xs))) nil))
\(tel-declare isort ((xs (list int))) :returns (list int) :termination-by (length xs))
\(tel-theorem insert-perm ((x int) (xs (list int))) :prop (tel-permutation-p (insert x xs) (cons x xs))
  :by (induction xs (nil (grind insert tel-permutation-p)) ((cons y ys ih) (grind insert tel-permutation-p))))
\(tel-theorem isort-perm ((xs (list int))) :prop (tel-permutation-p (isort xs) xs)
  :by (induction xs (nil (grind isort tel-permutation-p)) ((cons x xs ih) (grind isort insert-perm tel-permutation-p))))
\(tel-theorem insert-sorted ((x int) (xs (list int)))
  :prop (implies (tel-sorted-p #'<= xs) (tel-sorted-p #'<= (insert x xs)))
  :by (induction xs (nil (grind insert tel-sorted-p)) ((cons y ys ih) (grind insert insert-perm tel-sorted-p tel-permutation-p))))
\(tel-theorem isort-sorted ((xs (list int))) :prop (tel-sorted-p #'<= (isort xs))
  :by (induction xs (nil (grind isort tel-sorted-p)) ((cons x xs ih) (grind isort insert-sorted))))
\(tel-theorem same-elements ((xs (list int)) (ys (list int)))
  :prop (implies (tel-permutation-p xs ys) (tel-nodup-p xs) (and (tel-nodup-p ys) (= (length xs) (length ys))))
  :by (grind tel-permutation-p))
\(tel-theorem filtering ((p (function (nat) bool)) (xs (list nat)))
  :prop (implies (tel-nodup-p xs) (tel-sorted-p #'< xs)
                 (and (tel-nodup-p (seq-filter p xs)) (tel-sorted-p #'< (seq-filter p xs)) (tel-subsequence-p (seq-filter p xs) xs)))
  :by (grind tel-nodup-p tel-sorted-p tel-subsequence-p))
\(tel-theorem parts ((xs (list nat)) (ys (list nat)) (n nat))
  :prop (and (tel-prefix-p xs (append xs ys)) (tel-prefix-p (take n xs) xs) (tel-suffix-p (nthcdr n xs) xs) (tel-suffix-p ys (append xs ys)))
  :by (grind tel-prefix-p tel-suffix-p))
\(tel-theorem prefix-rest ((xs (list nat)) (ys (list nat)))
  :prop (implies (tel-prefix-p xs ys) (exists ((r (list nat))) (equal ys (append xs r))))
  :by (grind tel-prefix-p))
\(tel-theorem by-simp ((x nat) (xs (list nat)))
  :prop (implies (tel-nodup-p (cons x xs)) (not (member x xs))) :by ((intro h) (simp tel-nodup-p :at h) (grind)))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))


(ert-deftest tel-variant-selector-simplification ()
  "A pcase selector gets a simp lemma for constructor applications."
  (let* ((program
          (tel-test-read "
(tel-type box (or (box nat nat)))
(defun box-fst (b) (pcase b (`(box ,a ,_) a)))
(tel-declare box-fst ((b box)) :returns nat)
(tel-theorem box-fst-constructor ((a nat) (b nat))
  :prop (= (box-fst (list 'box a b)) a)
  :by (simp))"))
         (item (cl-find-if (lambda (i) (eq (tel-item-name i) 'box-fst))
                           (tel-program-items program))))
    (should-not (tel-program-errors program))
    (should (string-match-p "@\\[simp\\] theorem" (tel-item-head item)))
    (let ((r (tel-check-program program)))
      (should (equal (plist-get r :exit) 0))
      (should (equal (plist-get r :diagnostics) nil))
      (should (cl-every (lambda (entry) (equal (cdr entry) "proved"))
                        (tel-test-status r))))))


(ert-deftest tel-variant-selector-multiple-constructors ()
  "A pcase selector with several constructors gets simp lemmas for each."
  (let* ((program
          (tel-test-read "
(tel-type ty (member tint tbool))
(tel-type val (or (vint int) (vbool bool)))
(defun val-kind (v)
  (pcase v
    (\`(vint ,_) 'tint)
    (\`(vbool ,_) 'tbool)))
(tel-declare val-kind ((v val)) :returns ty)
(tel-theorem val-kind-cons ((n int) (b bool))
  :prop (and (equal (val-kind (list 'vint n)) 'tint)
             (equal (val-kind (list 'vbool b)) 'tbool))
  :by (simp))"))
         (item (cl-find-if (lambda (i) (and (eq (tel-item-kind i) 'declare)
                                             (eq (tel-item-name i) 'val-kind)))
                           (tel-program-items program))))
    (should-not (tel-program-errors program))
    (should (string-match-p "val_kind" (tel-item-head item)))
    (should (string-match-p "tel-simp:val_kind:vbool" (tel-item-head item)))
    (let ((r (tel-check-program program)))
      (should (equal (plist-get r :exit) 0))
      (should (equal (plist-get r :diagnostics) nil)))))

;;; tel-properties-test.el ends here
