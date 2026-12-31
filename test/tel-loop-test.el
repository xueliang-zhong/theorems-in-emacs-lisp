;;; tel-loop-test.el --- named-let loops -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-diff)

(defconst tel-test-loops "
\(defun least-factor (n)
  \"Return the least divisor of N from 2 on, or N.\"
  (named-let next ((d 2))
    (cond ((>= d n) n) ((> (* d d) n) n) ((= (% n d) 0) d) (t (next (+ d 1))))))
\(tel-declare least-factor ((n nat)) :returns nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))
\(defun sum-to (n)
  (named-let add ((i 0) (acc 0))
    (if (> i n) acc (add (+ i 1) (+ acc i)))))
\(tel-declare sum-to ((n nat)) :returns nat
  :loops ((add ((i nat) (acc nat)) nat :termination-by (max 0 (- (+ n 1) i)))))"
  "Functions that loop with named-let.")

(ert-deftest tel-loop-text ()
  (let ((text (car (tel-generate (tel-test-read tel-test-loops)))))
    (should (string-search "def «least-factor/next» (n : Nat) (d : Nat) : Nat :=" text))
    (should (string-search "«least-factor/next» n (d + 1)" text))
    (should (string-search "def least_factor (n : Nat) : Nat :=\n  «least-factor/next» n 2" text))))

(ert-deftest tel-loop-agrees-with-emacs ()
  "The loop is run as named-let in Emacs, and as a function in Lean."
  (let ((p (tel-test-read tel-test-loops)))
    (should (equal (tel-program-errors p) nil))
    (pcase-dolist (`(,item ,tested ,mismatches) (tel-diff-test-program p 50 "seed"))
      (should (equal (list (tel-item-name item) mismatches) (list (tel-item-name item) nil)))
      (should (> tested 5)))
    ;; The definition tested in Emacs is the one written, with named-let.
    (should (tel--mentions-p (tel-item-definition
                              (cl-find 'least-factor (tel-program-items p) :key #'tel-item-name))
                             '(named-let)))))

(ert-deftest tel-loop-theorems ()
  (let ((r (tel-check-program (tel-test-read (concat tel-test-loops "
\(tel-theorem factor-of-twelve () :prop (= (least-factor 12) 2) :by (decide))
\(tel-theorem loop-divides ((n nat) (d nat))
  :prop (implies (<= 2 d) (<= 2 n) (divides (least-factor/next n d) n))
  :by (fun-induction (least-factor/next n d)
        ((d a) (grind divides)) ((d a b) (grind divides)) ((d a b c) (grind %)) ((d a b c ih) (grind))))
\(tel-theorem gauss ((n nat) (i nat) (acc nat))
  :prop (implies (<= i (+ n 1)) (= (+ (* 2 (sum-to/add n i acc)) (* i i)) (+ (* 2 acc) (* n (+ n 1)) i)))
  :by (fun-induction (sum-to/add n i acc) ((i acc a) (grind)) ((i acc a ih) (grind))))
\(tel-theorem sum-to-closed ((n nat)) :prop (= (* 2 (sum-to n)) (* n (+ n 1)))
  :by ((have g :from (gauss n 0 0)) (unfold sum-to) (grind)))"))))) 
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-loop-deep-in-emacs ()
  "A loop in tail position does not use up Lisp's depth."
  (let ((f (eval '(lambda (n) (named-let next ((d 2))
                                (cond ((>= d n) n) ((> (* d d) n) n) ((= (% n d) 0) d)
                                      (t (next (+ d 1))))))
                 t)))
    (should (= (funcall f 1000003) 1000003))))

(ert-deftest tel-loop-rejections ()
  (pcase-dolist
      (`(,text ,message)
       '(("(defun f (n) (named-let l ((i 0)) i)) (tel-declare f ((n nat)) :returns nat)" "named-let is not supported")
         ("(defun f (n) n) (tel-declare f ((n nat)) :returns nat :loops ((l ((i nat)) nat)))" "f has no named-let l")
         ("(defun f (n) (named-let l ((i 0)) i)) (tel-declare f ((n nat)) :returns nat :loops ((l ((j nat)) nat)))"
          "the variables of named-let l differ")
         ("(defun f (n) (named-let l ((i 0)) (l (+ i 1)))) (tel-declare f ((n nat)) :returns nat :loops ((l ((i nat)) nat)))"
          "")
         ("(defun f (n) (named-let l ((i 0)) i)) (tel-declare f ((n nat)) :returns nat :loops (l))" ":loops needs")))
    (let* ((p (tel-test-read text))
           (errors (tel-program-errors p))
           (r (and (null errors) (string-empty-p message) (tel-check-program p))))
      (if (string-empty-p message)
          ;; A loop that never stops is caught by Lean.
          (should (equal (plist-get r :exit) 1))
        (should errors)
        (should (string-match-p (regexp-quote message) (cdar errors)))))))

(ert-deftest tel-loop-type-parameters ()
  "A loop has the type parameters of its function."
  (let ((r (tel-check-program (tel-test-read "(defun firsts (xs n)
  (named-let take-some ((k n) (rest xs)) (if (or (= k 0) (null rest)) nil (cons (car rest) (take-some (- k 1) (cdr rest))))))
\(tel-declare firsts ((xs (list a)) (n nat)) :returns (list a) :types (a)
  :loops ((take-some ((k nat) (rest (list a))) (list a) :termination-by k)))
\(tel-theorem short ((xs (list a)) (n nat)) :types (a) :prop (<= (length (firsts xs n)) n)
  :by ((unfold firsts) (fun-induction (firsts/take-some xs n n xs)) (all-goals (grind))))"))))
    (should (equal (plist-get r :diagnostics) nil))))

;;; tel-loop-test.el ends here

(ert-deftest tel-loop-generated-functions-are-unfoldable ()
  "Generated loop functions are ordinary declared functions: `unfold` and
`rw` reach their equations without French quotes or hand-written `.eq_def`."
  (let ((p (tel-test-read
            (concat
             "(defun count-up (n)\n"
             "  (let ((i 0)) (while (< i n) (setq i (1+ i))) i))\n"
             "(tel-declare count-up ((n nat)) :returns nat\n"
             "  :loops ((while :termination-by (max 0 (- n i)))))\n"
             "(tel-theorem step ((n nat))\n"
             "  :prop (= (count-up/while n 0) (if (< 0 n) (count-up/while n 1) 0))\n"
             "  :by (rw (count-up/while n 0)))\n"
             "(tel-theorem unfold-once ((n nat))\n"
             "  :prop (= (count-up/while n 0) (count-up/while n 0))\n"
             "  :by ((unfold count-up/while)))\n"))))
    (should (equal (tel-program-errors p) nil))
    (let ((proofs (mapcar (lambda (item)
                            (mapcar (lambda (l) (string-trim (car l)))
                                    (tel-item-proof item)))
                          (cl-remove-if-not (lambda (i) (eq (tel-item-kind i) 'theorem))
                                            (tel-program-items p)))))
      (should (member (list "rw [«count-up/while».eq_def n (0 : Nat)]") proofs))
      (should (member (list "unfold «count-up/while»" "try dsimp only") proofs)))))

(ert-deftest tel-loop-induction-keeps-initial-arguments ()
  "`loop-induction` proves an invariant by function induction on fresh
variables and then applies it to the concrete initial arguments, so literals
such as 0 are not generalized into the goal."
  (let ((r (tel-check-program
            (tel-test-read "
\(defun count (n)
  (let ((i 0))
    (while (< i n) (setq i (1+ i)))
    i))
\(tel-declare count ((n nat)) :returns nat
  :loops ((while :termination-by (max 0 (- n i)))))
\(tel-theorem count-correct ((n nat)) :prop (= (count n) n)
  :by ((unfold count)
       (loop-induction (count/while n 0)
         :invariant (lambda (n i) (implies (<= i n) (= (count/while n i) n)))
         ((i a x ih) (intro h) (apply ih) (omega))
         ((i a) (intro h) (omega)))
       (omega)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))

(ert-deftest tel-loop-fun-induction-args-option ()
  "`:args` adds the arguments omitted after the function name."
  (let* ((p (tel-test-read
             (concat
              "(defun sum-to (n) (named-let add ((i 0) (acc 0)) "
              "(if (> i n) acc (add (+ i 1) (+ acc i)))))\n"
              "(tel-declare sum-to ((n nat)) :returns nat :loops ((add ((i nat) (acc nat)) nat "
              ":termination-by (max 0 (- (+ n 1) i)))))\n"
              "(tel-theorem th ((n nat) (i nat) (acc nat)) "
              ":prop (= (sum-to/add n i acc) (sum-to/add n i acc)) "
              ":by (fun-induction (sum-to/add n) :args (i acc) "
              "((i acc a) (rfl)) ((i acc a ih) (rfl))))\n")))
         (item (car (last (tel-program-items p)))))
    (should (equal (tel-program-errors p) nil))
    (should (equal (mapcar (lambda (l) (string-trim (car l))) (tel-item-proof item))
                   '("fun_induction «sum-to/add» n i acc with"
                     "| case1 i_1 acc_1 a =>" "rfl"
                     "| case2 i_1 acc_1 a ih =>" "rfl")))))

(ert-deftest tel-loop-dolist-generated-functions-are-unfoldable ()
  "A generated `dolist` step function is also an ordinary declared function."
  (let ((r (tel-check-program
            (tel-test-read "
\(defun chain (from steps)
  (let (found)
    (dolist (step steps (nreverse found))
      (when (equal (car step) from)
        (setq from (cdr step))
        (push from found)))))
\(tel-declare chain ((from string) (steps (list (cons string string)))) :returns (list string)
  :locals ((found (list string))))
\(tel-theorem chain-step ((from string) (step (cons string string))
                         (rest (list (cons string string))))
  :prop (equal (chain/dolist-step rest rest from nil)
               (chain/dolist-step rest rest from nil))
  :by ((rw (chain/dolist-step rest rest from nil))))
\(tel-theorem chain-unfold ((from string) (steps (list (cons string string))))
  :prop (equal (chain/dolist-step steps steps from nil)
               (chain/dolist-step steps steps from nil))
  :by ((unfold chain/dolist-step)))"))))
    (should (equal (plist-get r :diagnostics) nil))
    (should (equal (plist-get r :exit) 0))))
