;;; tel-kernel-test.el --- The kernel has the last word -*- lexical-binding: t; -*-

(require 'tel-test-util)

(ert-deftest tel-check-kernel-replay ()
  "A term that never went through the kernel is rejected."
  (let ((r (tel-check-program (tel-test-read "\
\(tel-lean \"import Lean.Elab.Tactic.Basic
open Lean Elab Tactic in
elab \\\"cheat\\\" : tactic => closeMainGoal `cheat (mkConst ``trivial)
set_option debug.skipKernelTC true\")
\(tel-theorem a () :prop t :by-lean \"trivial\")
\(tel-theorem b () :prop (= 1 2) :by-lean \"cheat\")"))))
    (should (equal (plist-get r :exit) 1))
    (should-not (rassoc "proved" (tel-test-status r)))
    (should (string-match-p "the kernel rejects"
                            (plist-get (car (plist-get r :diagnostics)) :message)))))

;;; tel-kernel-test.el ends here
