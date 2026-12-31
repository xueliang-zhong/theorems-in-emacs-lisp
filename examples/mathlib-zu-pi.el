;;; mathlib-zu-pi.el --- Zu Chongzhi's 355/113 as a best approximation to Real.pi -*- lexical-binding: t; -*-

;; This file requires Mathlib built for lean/lean-toolchain.  It proves about
;; Mathlib's actual real number `Real.pi` that:
;;
;;   * 355/113 approximates pi within 1/3000000;
;;   * 355/113 is the unique best rational approximation to pi among all
;;     fractions with denominator at most 113: for all integers p, q with
;;     1 <= q <= 113, if p/q != 355/113 then
;;         |pi - 355/113| < |pi - p/q|.
;;
;; The proof uses only Mathlib's 20-digit bounds on pi and integer Farey
;; arithmetic between 333/106 and 355/113:
;;
;;     355 * 106 - 333 * 113 = 1,
;;
;; so any fraction strictly between those two Farey neighbors has
;; denominator at least 106 + 113 = 219 > 113.  The finite Farey certificate
;; is also proved without Mathlib in examples/zu-chongzhi-pi.el.
;;
;; Run with:
;;   lake env /path/to/theorems-in-emacs-lisp/bin/tel check examples/mathlib-zu-pi.el

(require 'tel)

(tel-import Mathlib.Analysis.Real.Pi.Bounds)

(tel-type real (lean "ℝ"))
(tel-external real-pi () :returns real :lean "Real.pi")

(tel-theorem zu-pi-error ()
  :prop (lean "fun x : ℝ => |x - 355 / 113| < 1 / 3000000" (real-pi))
  :by-lean "change |Real.pi - 355 / 113| < 1 / 3000000
  have hpi_hi : Real.pi < (355 : ℝ) / 113 := by
    norm_num
    linarith [Real.pi_lt_d20]
  have hpi_lo : (355 : ℝ) / 113 - 1 / 3000000 < Real.pi := by
    norm_num
    linarith [Real.pi_gt_d20]
  rw [abs_of_neg (sub_neg.mpr hpi_hi)]
  linarith")

(tel-theorem zu-pi-best-approximation ()
  :prop (lean
         "∀ p q : ℤ, 1 ≤ q → q ≤ 113 → (p : ℝ) / q ≠ 355 / 113 →
            |Real.pi - 355 / 113| < |Real.pi - (p : ℝ) / q|")
  :by-lean "intro p q hq1 hq113 hne
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < q)
  have hlo_pi : (333 : ℝ) / 106 < Real.pi := by
    norm_num
    linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (355 : ℝ) / 113 := by
    norm_num
    linarith [Real.pi_lt_d20]
  have hgap : (355 : ℝ) / 113 - Real.pi < Real.pi - (333 : ℝ) / 106 := by
    norm_num
    linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  by_cases hhi : (355 : ℝ) / 113 ≤ (p : ℝ) / (q : ℝ)
  · have hhi' : (355 : ℝ) / 113 < (p : ℝ) / (q : ℝ) :=
      lt_of_le_of_ne hhi (Ne.symm hne)
    rw [abs_of_neg (sub_neg.mpr hpi_hi),
        abs_of_neg (sub_neg.mpr (lt_trans hpi_hi hhi'))]
    linarith
  · have hhi_lt : (p : ℝ) / (q : ℝ) < (355 : ℝ) / 113 := lt_of_not_ge hhi
    by_cases hlo : (333 : ℝ) / 106 < (p : ℝ) / (q : ℝ)
    · exfalso
      have h1_real : (333 : ℝ) * (q : ℝ) < (p : ℝ) * 106 := by
        have := mul_lt_mul_of_pos_left hlo
          (mul_pos (by norm_num : (0 : ℝ) < 106) hqpos)
        field_simp at this
        linarith
      have h2_real : (p : ℝ) * 113 < (355 : ℝ) * (q : ℝ) := by
        have := mul_lt_mul_of_pos_left hhi_lt
          (mul_pos (by norm_num : (0 : ℝ) < 113) hqpos)
        field_simp at this
        linarith
      let a : ℤ := 106 * p - 333 * q
      let b : ℤ := 355 * q - 113 * p
      have ha_real : (0 : ℝ) < (a : ℝ) := by
        dsimp [a]; push_cast; linarith
      have hb_real : (0 : ℝ) < (b : ℝ) := by
        dsimp [b]; push_cast; linarith
      have ha : 0 < a := by exact_mod_cast ha_real
      have hb : 0 < b := by exact_mod_cast hb_real
      have hqeq : q = 113 * a + 106 * b := by dsimp [a, b]; ring
      omega
    · have hlo_le : (p : ℝ) / (q : ℝ) ≤ (333 : ℝ) / 106 := le_of_not_gt hlo
      rw [abs_of_neg (sub_neg.mpr hpi_hi),
          abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt hlo_le hlo_pi)))]
      linarith")

;;; mathlib-zu-pi.el ends here
