;;; tel-using-test.el --- Facts for side conditions and termination -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-using "
\(defun least-factor-from (d n) (cond ((>= d n) n) ((= (% n d) 0) d) (t (least-factor-from (+ d 1) n))))
\(tel-declare least-factor-from ((d nat) (n nat)) :returns nat :requires (> d 0) :termination-by (max 0 (- n d)))
\(tel-theorem at-least ((d nat) (n nat)) :prop (implies (<= 2 d) (<= 2 n) (<= 2 (least-factor-from d n)))
  :by ((fun-induction (least-factor-from d n)) (all-goals (grind))))
\(defun count-factors (n) (if (<= n 1) 0 (+ 1 (count-factors (/ n (least-factor-from 2 n))))))
\(tel-declare count-factors ((n nat)) :returns nat :termination-by n :using ((at-least 2 n)))
\(defun lam (n) (if (= (% (count-factors n) 2) 0) 1 -1))
\(tel-declare lam ((n nat)) :returns int)"
  "A recursion that is safe because of a theorem.")

(ert-deftest tel-using-check ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-using "
\(tel-theorem twelve () :prop (and (= (count-factors 12) 3) (= (lam 12) -1)) :by (decide))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-using-without ()
  "Without the fact, the division and the recursion are not known to be safe."
  (let* ((r (tel-check-program (tel-test-read (string-replace " :using ((at-least 2 n))" "" tel-test-using))))
         (messages (mapcar (lambda (d) (plist-get d :message)) (plist-get r :diagnostics))))
    (should (equal (plist-get r :exit) 1))
    (should (cl-some (lambda (m) (string-search "failed to prove termination" m)) messages))))

(ert-deftest tel-using-diff-test ()
  "Evaluation in Lean is not stopped by the theorem behind the recursion."
  (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program (tel-test-read tel-test-using) 40 "seed"))
    (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
    (should (> tested 10))))

(ert-deftest tel-using-rejections ()
  (should (string-match-p ":using needs a list of facts"
                          (nth 2 (car (tel-test-errors "(defun f (n) n) (tel-declare f ((n nat)) :returns nat :using nil)"))))))

;;; tel-using-test.el ends here
