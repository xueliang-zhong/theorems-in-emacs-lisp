;;; tel-bench-test.el --- The benchmark driver -*- lexical-binding: t; -*-

(require 'tel-test-util)
(require 'tel-bench)

(ert-deftest tel-bench-shards-cover-everything ()
  "Splitting the work changes neither the total nor the result."
  (let ((one (tel-bench-run "Init.Prelude" "Init" "A" 1 1))
        (three (tel-bench-run "Init.Prelude" "Init" "A" 3 1)))
    (should (> (plist-get one :total) 100))
    (dolist (key '(:total :pass :failures :broken))
      (should (equal (plist-get one key) (plist-get three key))))
    (should (< 0 (plist-get (tel-bench-run "Init.Prelude" "Init" "A" 2 10) :total)
               (/ (plist-get one :total) 5)))))

(ert-deftest tel-bench-report-text ()
  (let ((text (tel-bench-report
               '(:library "Mathlib" :modules "Mathlib" :commit "abc" :lean "4" :mode "B"
                 :sample 1 :pass 99999 :total 100000 :other 7 :seconds 3
                 :failures ((:name "a" :category "kernel" :detail "x|y\nz"))
                 :broken nil))))
    (should (string-search "99999 of 100000 theorems (99.999%)" text))
    (should (string-search "| kernel | 1 | `a`: x y z |" text))
    (should (string-search "7, 0 of them wrong" text)))
  ;; Almost everything is not everything.
  (should (string-search "(99.999%)"
                         (tel-bench-report '(:pass 999999 :total 1000000 :sample 1 :seconds 1)))))

;;; tel-bench-test.el ends here
