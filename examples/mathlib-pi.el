;;; mathlib-pi.el --- Pi in Mathlib: real analysis, bounds, irrationality -*- lexical-binding: t; -*-

;; This file requires Mathlib built for lean/lean-toolchain.  Use
;;   lake env /path/to/bin/tel check examples/mathlib-pi.el
;; from a Lake project that provides Mathlib, or put Mathlib's oleans on
;; LEAN_PATH.  Without Mathlib this file translates but cannot be checked.

;; TEL itself has no real numbers or analysis, but its bridge to Lean
;; libraries lets a TEL file import Mathlib, name a Mathlib type and refer
;; to Mathlib constants and theorems.  This file uses that bridge to work
;; with Mathlib's actual real number `Real.pi : ℝ`, not a rational
;; approximation.  The three imports are TEL declarations, not raw Lean
;; escapes:
;;
;;   tel-import     -- import Mathlib modules at the top of the Lean file
;;   tel-type       -- introduce the real number type `real` = ℝ into TEL
;;   tel-external   -- bind Real.pi and Real.arctan as Lean-only constants
;;
;; The theorems proved below are ordinary Lean theorems about `Real.pi`:
;;
;;   * `pi-bounds-7-digits`:  3.1415926 < π < 3.1415927
;;   * `archimedes-bounds`:   223/71 < π < 22/7
;;   * `pi-irrational`:       π is irrational
;;   * `machin-formula`:      4 arctan(1/5) - arctan(1/239) = π / 4
;;
;; The proofs use Mathlib's real-analysis library: pi_gt_d20, pi_lt_d20,
;; pi_gt_d6, pi_lt_d6, irrational_pi (Cartwright's integral proof), and
;; four_mul_arctan_inv_5_sub_arctan_inv_239.  No analytic fact is left in a
;; comment; the statements are about the same `Real.pi` defined in Mathlib.
;;
;; To check this file, build Mathlib for the toolchain in lean/lean-toolchain
;; and run TEL with that project's environment, for example:
;;
;;   lake env /path/to/theorems-in-emacs-lisp/bin/tel check examples/quasi-pi.el
;;
;; Mathlib is not vendored in this repository; the test runs the full check
;; when Mathlib's oleans are on LEAN_PATH and otherwise checks translation.

(require 'tel)

(tel-import Mathlib.Analysis.Real.Pi.Bounds)
(tel-import Mathlib.Analysis.Real.Pi.Irrational)
(tel-import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan)

(tel-type real (lean "ℝ"))
(tel-external real-pi () :returns real :lean "Real.pi")
(tel-external real-arctan ((x real)) :returns real :lean "Real.arctan")

;; A direct TEL use of the external constant: its translation is Real.pi.
(tel-theorem pi-call-reflexive ()
  :prop (equal (real-pi) (real-pi))
  :by (rfl))

;; 3.1415926 < pi < 3.1415927, using Mathlib's 20-digit bounds.
(tel-theorem pi-bounds-7-digits ()
  :prop (lean "fun x : ℝ => 31415926 / 10000000 < x ∧ x < 31415927 / 10000000"
              (real-pi))
  :by (lean "constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]"))

;; Archimedes' estimate, now as a theorem about the actual Real.pi:
;; 223/71 < pi < 22/7.
(tel-theorem archimedes-bounds ()
  :prop (lean "fun x : ℝ => 223 / 71 < x ∧ x < 22 / 7" (real-pi))
  :by (lean "constructor <;> norm_num <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]"))

;; Pi is irrational (Cartwright's proof, from Mathlib's Real.pi).
(tel-theorem pi-irrational ()
  :prop (lean "Irrational" (real-pi))
  :by (lean "exact irrational_pi"))

;; Machin's formula used by the earlier rational certificate, now provable
;; from Mathlib's arctangent addition formula.
(tel-theorem machin-formula ()
  :prop (lean "fun x : ℝ => 4 * Real.arctan (5⁻¹) - Real.arctan (239⁻¹) = x / 4"
              (real-pi))
  :by (lean "exact Real.four_mul_arctan_inv_5_sub_arctan_inv_239"))

;;; mathlib-pi.el ends here
