;;; tel-properties-test.el --- Properties of lists -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-sorting "
\(defun insert (x xs)
  (cond ((null xs) (list x)) ((<= x (car xs)) (cons x xs)) (t (cons (car xs) (insert x (cdr xs))))))
\(tel-declare insert ((x int) (xs (list int))) :returns (list int)
  :requires (sorted-p #'<= xs) :termination-by (length xs))
\(defun lowest (xs) (car xs))
\(tel-declare lowest ((xs (list int))) :returns int :requires (and xs (sorted-p #'<= xs)))
"
  "Functions that need a sorted list.")

(ert-deftest tel-properties-statements ()
  (pcase-dolist
      (`(,form ,lean)
       '(("(distinct-p xs)" "xs.Nodup")
         ("(sorted-p #'<= xs)" "xs.Pairwise (fun x y => x ≤ y)")
         ("(sorted-p (lambda (a b) (< (* 2 a) b)) xs)" "xs.Pairwise (fun a b => 2 * a < b)")
         ("(not (permutation-p xs (reverse ys)))" "¬ xs.Perm (ys.reverse)")
         ("(implies (prefix-p xs ys) (suffix-p nil ys))"
          "xs <+: ys → ([] : List Nat) <:+ ys")
         ("(subsequence-p '(1) xs)" "([1] : List Nat).Sublist xs")))
    (should (equal (string-replace "(ys.reverse)" "ys.reverse"
                                   (tel-test-statement "((xs (list nat)) (ys (list nat)))" form))
                   (string-replace "(ys.reverse)" "ys.reverse" lean)))))

(ert-deftest tel-properties-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (xs) (distinct-p xs)) (tel-declare f ((xs (list nat))) :returns bool)"
          "in a statement")
         ("(tel-theorem a ((n nat)) :prop (distinct-p n))" "not a list")
         ("(tel-theorem a ((xs (list nat))) :prop (sorted-p xs))" "wrong number")
         ("(tel-theorem a ((xs (list nat))) :prop (distinct-p xs) :by (simp prefix-p))"
          "simp cannot use prefix-p; try grind")
         ("(tel-theorem a ((xs (list nat))) :prop (distinct-p xs) :by (exact distinct-p))"
          "not a declared function")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors))))))
  ;; A function of the file has the name to itself.
  (should-not (tel-test-errors "(defun sorted-p (xs) (null xs)) (tel-declare sorted-p ((xs (list nat))) :returns bool)
\(tel-theorem a () :prop (sorted-p nil) :by (simp sorted-p))")))

(ert-deftest tel-properties-in-emacs ()
  "The definitions used to test :requires mean what they say."
  (let ((f (eval `(cl-labels ,tel--property-functions
                    (lambda ()
                      (list (distinct-p '(1 2 3)) (distinct-p '(1 2 1)) (sorted-p #'<= '(1 2 2)) (sorted-p #'< '(1 2 2))
                            (permutation-p '(1 2 1) '(2 1 1)) (permutation-p '(1 2 2) '(2 1 1))
                            (prefix-p '(1) '(1 2)) (prefix-p '(1 2) '(1)) (suffix-p '(2) '(1 2)) (suffix-p '(1) '(1 2))
                            (subsequence-p '(1 3) '(1 2 3)) (subsequence-p '(3 1) '(1 2 3)))))
                 t)))
    (should (equal (funcall f) '(t nil t nil t nil t nil t nil t nil)))))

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
\(tel-theorem insert-perm ((x int) (xs (list int))) :prop (permutation-p (insert x xs) (cons x xs))
  :by (induction xs (nil (grind insert permutation-p)) ((cons y ys ih) (grind insert permutation-p))))
\(tel-theorem isort-perm ((xs (list int))) :prop (permutation-p (isort xs) xs)
  :by (induction xs (nil (grind isort permutation-p)) ((cons x xs ih) (grind isort insert-perm permutation-p))))
\(tel-theorem insert-sorted ((x int) (xs (list int)))
  :prop (implies (sorted-p #'<= xs) (sorted-p #'<= (insert x xs)))
  :by (induction xs (nil (grind insert sorted-p)) ((cons y ys ih) (grind insert insert-perm sorted-p permutation-p))))
\(tel-theorem isort-sorted ((xs (list int))) :prop (sorted-p #'<= (isort xs))
  :by (induction xs (nil (grind isort sorted-p)) ((cons x xs ih) (grind isort insert-sorted))))
\(tel-theorem same-elements ((xs (list int)) (ys (list int)))
  :prop (implies (permutation-p xs ys) (distinct-p xs) (and (distinct-p ys) (= (length xs) (length ys))))
  :by (grind permutation-p))
\(tel-theorem filtering ((p (function (nat) bool)) (xs (list nat)))
  :prop (implies (distinct-p xs) (sorted-p #'< xs)
                 (and (distinct-p (seq-filter p xs)) (sorted-p #'< (seq-filter p xs)) (subsequence-p (seq-filter p xs) xs)))
  :by (grind distinct-p sorted-p subsequence-p))
\(tel-theorem parts ((xs (list nat)) (ys (list nat)) (n nat))
  :prop (and (prefix-p xs (append xs ys)) (prefix-p (take n xs) xs) (suffix-p (nthcdr n xs) xs) (suffix-p ys (append xs ys)))
  :by (grind prefix-p suffix-p))
\(tel-theorem prefix-rest ((xs (list nat)) (ys (list nat)))
  :prop (implies (prefix-p xs ys) (exists ((r (list nat))) (equal ys (append xs r))))
  :by (grind prefix-p))
\(tel-theorem by-simp ((x nat) (xs (list nat)))
  :prop (implies (distinct-p (cons x xs)) (not (member x xs))) :by ((intro h) (simp distinct-p :at h) (grind)))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

;;; tel-properties-test.el ends here
