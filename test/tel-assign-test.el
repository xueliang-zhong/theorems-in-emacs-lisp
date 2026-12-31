;;; tel-assign-test.el --- setq, push, dolist and while -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-assign "
\(defun chain (from steps)
  \"Return the texts reached from FROM by STEPS, a list of (INPUT . OUTPUT).\"
  (let (found)
    (dolist (step steps (nreverse found))
      (when (equal (car step) from)
        (setq from (cdr step))
        (push from found)))))
\(tel-declare chain ((from string) (steps (list (cons string string)))) :returns (list string)
  :locals ((found (list string))))
\(defun group-end (depth tokens)
  \"Return how many of TOKENS end with the brace closing the group, or nil.\"
  (let ((count 0) found)
    (while (and tokens (not found))
      (let ((token (pop tokens)))
        (cl-incf count)
        (cond ((equal token \"{\") (setq depth (1+ depth)))
              ((and (equal token \"}\") (= depth 1)) (setq found count))
              ((equal token \"}\") (setq depth (max 0 (1- depth)))))))
    found))
\(tel-declare group-end ((depth int) (tokens (list string))) :returns (or null nat)
  :locals ((found (or null nat)))
  :loops ((while :termination-by (length tokens))))
\(defun squares (n)
  \"Return the squares below N, the largest first.\"
  (let (out)
    (dotimes (i n)
      (push (* i i) out))
    out))
\(tel-declare squares ((n nat)) :returns (list nat) :locals ((out (list nat))))
\(defun enter (column stack facts)
  \"Return (STACK . FACTS) after a line at COLUMN.\"
  (while (and stack (< column (car (car stack))))
    (setq facts (seq-take facts (cdr (car stack)))
          stack (cdr stack)))
  (if (or (null stack) (< (caar stack) column))
      (cons (cons (cons column (length facts)) stack) facts)
    (cons stack facts)))
\(tel-declare enter ((column nat) (stack (list (cons nat nat))) (facts (list string)))
  :returns (cons (list (cons nat nat)) (list string))
  :loops ((while :termination-by (length stack))))"
  "Functions that keep their state in variables, from tuned-emacs.")

(ert-deftest tel-assign-agree-with-emacs ()
  "Emacs runs the defuns as written; Lean their loops as functions."
  (let ((p (tel-test-read tel-test-assign)))
    (should (equal (tel-program-errors p) nil))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 60 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 5)))))

(ert-deftest tel-assign-text ()
  (let ((text (car (tel-generate (tel-test-read tel-test-assign)))))
    ;; dolist goes over the list by its cases, so Lean sees it end.
    (should (string-search "def «chain/dolist-step» (steps : List (String × String)) \
(rest : List (String × String)) («from» : String) (found : List String) : List String :=
  match rest with | [] => found.reverse" text))
    ;; A loop variable can stand for an argument that the function sets.
    (should (string-search "def «enter/while» (column : Nat) (stack : List (Nat × Nat)) \
(facts : List String)" text))
    (should (string-search "«squares/dotimes-i» n count (i + 1) out_1" text))))

(ert-deftest tel-assign-theorems ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-assign "
\(tel-theorem chain-loop ((steps (list (cons string string))) (rest (list (cons string string)))
                         (from string) (found (list string)))
  :prop (<= (length (chain/dolist-step steps rest from found)) (+ (length rest) (length found)))
  :by ((fun-induction (chain/dolist-step steps rest from found)) (all-goals (grind))))
\(tel-theorem chain-short ((from string) (steps (list (cons string string))))
  :prop (<= (length (chain from steps)) (length steps))
  :by ((simp chain) (grind chain-loop)))
\(tel-theorem group-end-loop ((depth int) (tokens (list string)) (count nat) (found (or null nat)))
  :prop (<= (or (group-end/while depth tokens count found) 0)
            (max (or found 0) (+ count (length tokens))))
  :by ((fun-induction (group-end/while depth tokens count found)) (all-goals (grind))))
\(tel-theorem enter-keeps-a-prefix ((column nat) (stack (list (cons nat nat))) (facts (list string)))
  :prop (tel-prefix-p (cdr (enter column stack facts)) facts)
  :by ((simp enter) (fun-induction (enter/while column stack facts)) (all-goals (grind tel-prefix-p))))
\(tel-theorem three () :prop (equal (squares 3) '(4 1 0)) :by (decide))")))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-assign-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defvar g 0) (defun f (n) (setq g n) n) (tel-declare f ((n nat)) :returns nat)"
          "g is not a local variable or an argument here")
         ("(defun f (xs) (nreverse xs)) (tel-declare f ((xs (list nat))) :returns (list nat))"
          "not a list that only this function holds")
         ("(defun f (xs) (let (a) (dolist (x xs) (push x a)) (let ((b (nreverse a))) (list b (length a)))))
\(tel-declare f ((xs (list nat))) :returns (list (list nat)) :locals ((a (list nat))))"
          "a is read after nreverse")
         ("(defun f (xs) (let (a) (dolist (x xs) (push x a)) a)) (tel-declare f ((xs (list nat))) :returns (list nat))"
          "give the type of a in :locals")
         ("(defun f (xs n) (let ((a 0)) (when (> n 1) (setq a 1)) (dolist (x xs) (setq a (+ a x))) a))
\(tel-declare f ((xs (list nat)) (n nat)) :returns nat)"
          "a loop after an if or a pcase that sets variables")
         ("(defun f (n) (let ((a 0)) (error \"no\") (setq a n) a)) (tel-declare f ((n nat)) :returns nat)"
          "is not used; only statements")
         ("(defun f (n) (let ((a 0)) (setq a n) a)) (tel-declare f ((n nat)) :returns nat :loops ((while :termination-by n)))"
          "while is not a loop of f")
         ("(defun f (xs) (let ((a 0)) (mapc (lambda (x) (setq a x)) xs) a)) (tel-declare f ((xs (list nat))) :returns nat)"
          "a lambda cannot set a, which is bound outside it")))
    (let ((errors (tel-test-errors text)))
      (should errors)
      (should (string-match-p (regexp-quote message) (nth 2 (car errors)))))))

;;; tel-assign-test.el ends here
