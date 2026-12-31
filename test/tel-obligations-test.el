;;; tel-obligations-test.el --- Listing proof obligations -*- lexical-binding: t; -*-

(require 'tel-test-util)

(defun tel-test-obligations-cli (text &rest args)
  "Run bin/tel with ARGS and a file that holds TEXT."
  (let ((file (make-temp-file "tel" nil ".el" text)))
    (unwind-protect
        (with-temp-buffer
          (let ((exit (apply #'call-process (expand-file-name "bin/tel" tel-root)
                             nil t nil (append args (list file)))))
            (cons exit (string-replace file "FILE" (buffer-string)))))
      (delete-file file))))

(defconst tel-test-obligations "
(defun countdown (n)
  (if (= n 0) 0 (countdown (- n 1))))
(tel-declare countdown ((n nat)) :returns nat :termination-by n)
(tel-theorem countdown-zero () :prop (= (countdown 0) 0))
(tel-theorem countdown-id ((n nat)) :prop (= n n) :by-lean \"trivial\")
"
  "A file with every kind of obligation.")

(ert-deftest tel-obligations-kinds-and-fields ()
  (let* ((program (tel-test-read tel-test-obligations))
         (obligations (tel-obligations program))
         (by-kind (lambda (kind)
                    (cl-remove-if-not
                     (lambda (o) (equal (plist-get o :kind) kind))
                     obligations))))
    (should (equal (mapcar (lambda (o) (plist-get o :kind)) obligations)
                   '("termination" "side-condition" "theorem" "theorem")))
    (let ((termination (car (funcall by-kind "termination")))
          (side (car (funcall by-kind "side-condition")))
          (missing (nth 0 (funcall by-kind "theorem")))
          (given (nth 1 (funcall by-kind "theorem"))))
      (should (equal (plist-get termination :name) "countdown"))
      (should (equal (plist-get termination :origin) "implicit-declaration"))
      (should (equal (plist-get termination :support) "auto"))
      (should (equal (plist-get termination :statement) "termination_by n"))
      (should (equal (plist-get side :name) "countdown"))
      (should (equal (plist-get side :origin) "implicit-declaration"))
      (should (equal (plist-get side :support) "auto"))
      (should (equal (plist-get side :index) 1))
      (should (string-match-p "not negative" (plist-get side :message)))
      (should (string-match-p "1 ≤ n" (plist-get side :statement)))
      (should (equal (plist-get missing :origin) "theorem"))
      (should (equal (plist-get missing :status) "proof-missing"))
      (should (equal (plist-get missing :message) "proof missing (add :by)"))
      (should (string-match-p "(tel-theorem countdown-zero" (plist-get missing :statement)))
      (should (equal (plist-get given :status) "proof-given")))))

(ert-deftest tel-obligations-using-support ()
  (let* ((text "
(tel-theorem helper ((n nat)) :prop (= n n) :by-lean \"trivial\")
(tel-theorem other ((n nat)) :prop (= n n) :by-lean \"trivial\")
(defun f (n) (if (= n 0) 0 (f (- n 1))))
(tel-declare f ((n nat)) :returns nat :termination-by n
  :using ((helper n) (other n) (lean \"Nat.add_comm\")))
")
         (program (tel-test-read text))
         (obligations (cl-remove-if-not
                       (lambda (o) (equal (plist-get o :name) "f"))
                       (tel-obligations program))))
    (should (= (length obligations) 2))
    (dolist (o obligations)
      (should (equal (plist-get o :origin) "implicit-declaration"))
      (should (equal (plist-get o :support) "using"))
      (should (equal (append (plist-get o :theorems) nil) '("helper" "other")))
      (should (equal (append (plist-get o :other-facts) nil)
                     '("(lean \"Nat.add_comm\")"))))))

(ert-deftest tel-obligations-unannotated-functions ()
  (let* ((program (tel-test-read "(defun plain (x) (- x 1))
(defun declared (x) x)
(tel-declare declared ((x nat)) :returns nat)"))
         (obligations (tel-obligations program))
         (unannotated (cl-remove-if-not
                       (lambda (o) (equal (plist-get o :origin) "unannotated-function"))
                       obligations)))
    (should (= (length unannotated) 1))
    (should (equal (plist-get (car unannotated) :name) "plain"))
    (should (equal (plist-get (car unannotated) :kind) "function"))
    (should (equal (plist-get (car unannotated) :status) "no-tel-declare"))
    (should (string-match-p "(defun plain (x))"
                            (plist-get (car unannotated) :statement)))))

(ert-deftest tel-obligations-untranslatable ()
  (let* ((result (tel-obligations-result
                  (tel-test-read "(tel-theorem a () :prop (f))")))
         (d (car (plist-get result :diagnostics))))
    (should (equal (plist-get result :exit) 2))
    (should (equal (plist-get result :obligations) []))
    (should (equal (list (plist-get d :line) (plist-get d :column)) '(1 25)))))

(ert-deftest tel-obligations-cli ()
  (let ((r (tel-test-obligations-cli "(defun f (n) (- n 1))
(tel-declare f ((n nat)) :returns nat)
(tel-theorem t () :prop t)" "obligations")))
    (should (equal (car r) 0))
    (should (string-match-p
             "FILE:1:14: obligation: f: implicit side condition 1 (not a tel-theorem; handled by automatic tactic): .*not negative"
             (cdr r)))
    (should (string-match-p
             "FILE:3:1: obligation: t: explicit theorem: proof missing (add :by)" (cdr r)))
    (should (string-match-p
             "FILE: 2 proof obligations: 1 explicit theorems (1 missing proof), 0 theorem-internal side conditions, 1 implicit declaration obligations (1 side conditions, 0 terminations; 1 automatic tactic, 0 via :using), 0 unannotated functions"
             (cdr r))))
  (let* ((r (tel-test-obligations-cli "(tel-theorem t () :prop t)" "obligations" "--json"))
         (json (json-parse-string (cdr r) :object-type 'alist))
         (file (aref (alist-get 'files json) 0))
         (obligations (alist-get 'obligations file)))
    (should (equal (car r) 0))
    (should (= (length obligations) 1))
    (should (equal (alist-get 'kind (aref obligations 0)) "theorem"))
    (should (equal (alist-get 'origin (aref obligations 0)) "theorem"))
    (should (equal (alist-get 'status (aref obligations 0)) "proof-missing")))
  (let ((r (tel-test-obligations-cli "(tel-theorem a () :prop (f))" "obligations")))
    (should (equal (car r) 2))
    (should (string-match-p "FILE:1:25: error: f is not supported" (cdr r))))
  (let ((r (tel-test-obligations-cli "(defun plain (x) x)" "obligations")))
    (should (equal (car r) 0))
    (should (string-match-p
             "FILE:1:1: obligation: plain: unannotated function: no tel-declare: not translated or covered by any tel-theorem"
             (cdr r)))
    (should (string-match-p
             "FILE: 1 proof obligations: 0 explicit theorems (0 missing proof), 0 theorem-internal side conditions, 0 implicit declaration obligations (0 side conditions, 0 terminations; 0 automatic tactic, 0 via :using), 1 unannotated functions"
             (cdr r))))
  (let ((r (tel-test-obligations-cli
            "(tel-theorem helper ((n nat)) :prop (= n n) :by-lean \"trivial\")
(defun f (n) (if (= n 0) 0 (f (- n 1))))
(tel-declare f ((n nat)) :returns nat :termination-by n :using ((helper n)))"
            "obligations")))
    (should (equal (car r) 0))
    (should (string-match-p
             "obligation: f: implicit termination (not a tel-theorem; supported by :using theorem helper):"
             (cdr r)))
    (should (string-match-p
             "obligation: f: implicit side condition 1 (not a tel-theorem; supported by :using theorem helper):"
             (cdr r)))))

;;; tel-obligations-test.el ends here
