/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
Facts about products, quotients and divisibility, for `grind`.

`grind` does linear arithmetic, and it uses a theorem when a term of the
goal matches the theorem's pattern.  A bound on a product such as
`2 ≤ p → 2 * k ≤ p * k` is not linear, and its `2` does not occur in
`p * k`, so these theorems have patterns of two parts: a fact already known
and a term of the goal.
-/

namespace Tel.Arith

theorem mul_le_mul_of_le_left {c a : Nat} (b : Nat) (h : c ≤ a) : c * b ≤ a * b :=
  Nat.mul_le_mul_right b h
grind_pattern mul_le_mul_of_le_left => c ≤ a, a * b

theorem mul_le_mul_of_le_right {c b : Nat} (a : Nat) (h : c ≤ b) : a * c ≤ a * b :=
  Nat.mul_le_mul_left a h
grind_pattern mul_le_mul_of_le_right => c ≤ b, a * b

theorem mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb
grind_pattern mul_pos => a * b

theorem mul_div_left {a b : Nat} (h : 0 < a) : a * b / a = b := Nat.mul_div_cancel_left b h
grind_pattern mul_div_left => a * b / a

theorem mul_div_right {a b : Nat} (h : 0 < b) : a * b / b = a := Nat.mul_div_cancel a h
grind_pattern mul_div_right => a * b / b

theorem div_lt {a b : Nat} (ha : 0 < a) (hb : 1 < b) : a / b < a := Nat.div_lt_self ha hb
grind_pattern div_lt => a / b

theorem div_le (a b : Nat) : a / b ≤ a := Nat.div_le_self a b
grind_pattern div_le => a / b

theorem div_mul_le (a b : Nat) : a / b * b ≤ a := Nat.div_mul_le_self a b
grind_pattern div_mul_le => a / b * b

theorem div_lt_of_lt_mul {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)
grind_pattern div_lt_of_lt_mul => a < b * c, a / c

/-- `(nth i xs)` with `i` in range is an element of `xs`. -/
theorem getD_mem {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  simp [List.getD, List.getElem?_eq_getElem h]
grind_pattern getD_mem => l.getD i d, i < l.length

theorem dvd_trans {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := Nat.dvd_trans h k
grind_pattern dvd_trans => a ∣ b, b ∣ c

/-- Only where something already divides `a`: on every product the
theorem would bury `grind` in facts nobody needs. -/
theorem dvd_mul_left {x : Nat} (a b : Nat) (_ : x ∣ a) : a ∣ b * a := Nat.dvd_mul_left a b
grind_pattern dvd_mul_left => x ∣ a, b * a

theorem dvd_mul_right {x : Nat} (a b : Nat) (_ : x ∣ a) : a ∣ a * b := Nat.dvd_mul_right a b
grind_pattern dvd_mul_right => x ∣ a, a * b

theorem le_of_dvd {a b : Nat} (h : 0 < b) (k : a ∣ b) : a ≤ b := Nat.le_of_dvd h k
grind_pattern le_of_dvd => a ∣ b

theorem dvd_iff_mod (a b : Nat) : a ∣ b ↔ b % a = 0 := Nat.dvd_iff_mod_eq_zero

/-- Euclid's lemma, for a factor that shares nothing with the other one. -/
theorem euclid {q p k : Nat} (h : Nat.gcd q p = 1) (hd : q ∣ p * k) : q ∣ k :=
  Nat.Coprime.dvd_of_dvd_mul_left h hd
grind_pattern euclid => Nat.gcd q p, q ∣ p * k

theorem gcd_facts (a b : Nat) :
    Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b ∧ (0 < b → 0 < Nat.gcd a b) ∧ (0 < a → Nat.gcd a b ≤ a) :=
  ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, Nat.gcd_pos_of_pos_right a, Nat.gcd_le_left b⟩
grind_pattern gcd_facts => Nat.gcd a b

theorem dvd_gcd {k a b : Nat} (h : k ∣ a) (j : k ∣ b) : k ∣ Nat.gcd a b := Nat.dvd_gcd h j
grind_pattern dvd_gcd => k ∣ a, k ∣ b, Nat.gcd a b


/-! Elisp's `mod` on integers is `Int.fmod`: the result has the sign of the
divisor.  `grind` rewrites it to `%` and a correction, so the bounds are
stated for `%`; for a positive divisor the two are the same. -/

theorem emod_bounds (a : Int) {b : Int} (h : 0 < b) : 0 ≤ a % b ∧ a % b < b :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a h⟩
grind_pattern emod_bounds => a % b

theorem fmod_emod (a : Int) {b : Int} (h : 0 ≤ b) : a.fmod b = a % b := Int.fmod_eq_emod_of_nonneg a h

end Tel.Arith
