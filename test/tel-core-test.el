;;; tel-core-test.el --- The core layer -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-core)

(defconst tel-test-imp-self
  '(core-theorem imp-self
     :levels ()
     :type  (pi p (sort 0) (pi h (var 0) (var 1)))
     :value (lam p (sort 0) (lam h (var 0) (var 0))))
  "The example from the design document.")

(defun tel-test-core-copy (decl)
  "Return DECL after printing and reading it."
  (tel-core-read (tel-core-to-string decl)))

(ert-deftest tel-core-kernel ()
  (should (equal (tel-core-kernel-check
                  `(,tel-test-imp-self
                    ;; Not a proof of its statement.
                    (core-theorem bad :levels () :type (const False)
                                  :value (const True.intro))
                    ;; Names that Lisp could misread, and a level parameter.
                    (core-axiom ,(intern "%{31}.%2.a%{2E}b.%{6E}il") :levels (u ,(intern "%{6D}ax"))
                                :type (sort (max u (succ ,(intern "%{6D}ax")))))
                    (core-inductive :levels (u) :params 1 :types
                      ((Tree (pi a (sort (succ u)) (sort (succ u)))
                             (Tree.node (pi a (sort (succ u))
                                            (pi x (app (const List u) (app (const Tree u) (var 0)))
                                                (app (const Tree u) (var 1))))))))
                    (core-axiom uses-rec :levels ()
                                :type (app (app (app (const Eq 1) (const Nat)) (lit 3))
                                           (lit 3)))))
                 '("ok"
                   "kernel: (kernel) declaration type mismatch, 'bad' has type   True but it is expected to have type   False"
                   "ok" "ok" "ok"))))

(ert-deftest tel-core-malformed ()
  (dolist (term '((var 0) (lam x (sort 0) (var 1)) (app (sort 0)) (const) (sort u) (sort (succ))
                  (lit -1) (foo) nil 5 (let x (sort 0) (var 0) (sort 0)) (lam nil (sort 0) (var 0))))
    (should-error (tel-core-check `(core-axiom a :levels () :type ,term))
                  :type 'tel-core-malformed))
  (should-error (tel-core-check '(core-frob a)) :type 'tel-core-malformed)
  (should-error (tel-core-check '(core-def a :levels () :type (sort 0) :value (sort 0)))
                :type 'tel-core-malformed))

(ert-deftest tel-core-sharing ()
  "A term with 2^200 nodes stays small."
  (let ((term '(const x)))
    (dotimes (_ 200) (setq term (list 'app term term)))
    (let* ((decl `(core-axiom a :levels () :type ,term))
           (text (tel-core-to-string (tel-core-check decl)))
           (copy (nth 5 (tel-test-core-copy decl))))
      (should (< (length text) 10000))
      (should (eq (nth 1 copy) (nth 2 copy)))
      (should (equal text (tel-core-to-string (tel-test-core-copy decl)))))))

(ert-deftest tel-core-depth ()
  "Depth is not limited by the Lisp stack."
  (let ((term '(sort 0)))
    (dotimes (_ 100000) (setq term (list 'lam 'x '(sort 0) term)))
    (let ((copy (nth 5 (tel-test-core-copy
                        (tel-core-check `(core-axiom a :levels () :type ,term)))))
          (depth 0))
      (while (eq (car copy) 'lam) (setq copy (nth 3 copy)) (cl-incf depth))
      (should (= depth 100000)))))

(defun tel-test-categories (report)
  "Return the distinct failure categories in REPORT."
  (delete-dups (mapcar (lambda (f) (plist-get f :category)) (plist-get report :failures))))

(ert-deftest tel-core-round-trip-isolated ()
  (let ((r (tel-core-round-trip "isolated" "Init.Prelude" "Init")))
    (should (> (plist-get r :total) 100))
    (should (equal (plist-get r :pass) (plist-get r :total)))))

(ert-deftest tel-core-round-trip-rebuild ()
  (let ((r (tel-core-round-trip "rebuild" "Init.Core" "Init")))
    (should (> (plist-get r :total) 500))
    (should (equal (plist-get r :failures) nil))
    (should (equal (plist-get r :broken) nil))))

(ert-deftest tel-core-round-trip-failures ()
  "Changed, lost and self-referring theorems do not pass."
  (cl-flet ((try (filter)
              (tel-core-round-trip "isolated" "Init.Prelude" "Init" 0 1 filter)))
    (let ((r (try "sed -E 's/:type (.*) :value/:type (pi x (sort 0) \\1) :value/'")))
      (should (equal (plist-get r :pass) 0))
      (should (equal (tel-test-categories r) '("statement"))))
    (let ((r (try "sed 1d")))
      (should (equal (- (plist-get r :total) (plist-get r :pass)) 1))
      (should (equal (tel-test-categories r) '("missing"))))
    ;; Without level parameters, NAME itself is a proof of NAME's statement.
    (let ((r (try "sed -E 's/^(.core-theorem )([^ ]+)( :levels \\(\\).*) :value .*/\\1\\2\\3 :value (const \\2))/'")))
      (should (< 0 (plist-get r :pass) (plist-get r :total)))
      (should (equal (tel-test-categories r) '("self-reference"))))))

;;; tel-core-test.el ends here
