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

/-! Products on `Int` have the same order facts, with an extra nonnegativity
condition on the multiplier.  Without these, `grind` knows no bounds for
signed products at all, since the Nat facts above do not apply. -/

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
grind_pattern int_mul_nonneg => a * b

theorem int_mul_nonneg_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b :=
  Int.mul_nonneg_of_nonpos_of_nonpos ha hb
grind_pattern int_mul_nonneg_of_nonpos => a * b

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
grind_pattern int_mul_pos => a * b

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : a ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · have h' : 0 ≤ a := by omega
    exact Int.mul_nonneg h' h'
grind_pattern int_sq_nonneg => a * a

theorem int_mul_le_mul_of_le_left {c a : Int} (b : Int) (hb : 0 ≤ b) (h : c ≤ a) :
    c * b ≤ a * b :=
  Int.mul_le_mul_of_nonneg_right h hb
grind_pattern int_mul_le_mul_of_le_left => c ≤ a, a * b

theorem int_mul_le_mul_of_le_right {c b : Int} (a : Int) (ha : 0 ≤ a) (h : c ≤ b) :
    a * c ≤ a * b :=
  Int.mul_le_mul_of_nonneg_left h ha
grind_pattern int_mul_le_mul_of_le_right => c ≤ b, a * b

/-- Standard bridges between `Nat` and `Int`, and integer absolute value
facts, so examples need not repeat elementary coercions and bounds. -/

theorem int_natCast_nonneg (n : Nat) : 0 ≤ (n : Int) := Int.natCast_nonneg n

theorem int_natCast_one : ((1 : Nat) : Int) = 1 := rfl

theorem int_natCast_le {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) := by
  exact_mod_cast h

theorem int_le_nat_mul {m : Nat} {x : Int} (hm : 1 ≤ m) (hx : 0 ≤ x) :
    x ≤ (m : Int) * x := by
  have hm' : (1 : Int) ≤ (m : Int) := by exact_mod_cast hm
  have h := Int.mul_le_mul_of_nonneg_right hm' hx
  simpa using h

theorem int_sq_le_sq {a T : Int} (h1 : -T ≤ a) (h2 : a ≤ T) : a * a ≤ T * T := by
  have p1 : 0 ≤ T - a := by omega
  have p2 : 0 ≤ T + a := by omega
  have h : 0 ≤ (T - a) * (T + a) := Int.mul_nonneg p1 p2
  have e : T * T - a * a = (T - a) * (T + a) := by grind
  omega

theorem int_natAbs_nonneg (a : Int) : 0 ≤ (a.natAbs : Int) :=
  Int.natCast_nonneg a.natAbs

theorem int_natAbs_of_nonneg {a : Int} (h : 0 ≤ a) : (a.natAbs : Int) = a :=
  Int.natAbs_of_nonneg h

theorem int_natAbs_of_nonpos {a : Int} (h : a ≤ 0) : (a.natAbs : Int) = -a := by
  have h' : 0 ≤ -a := by omega
  simpa [Int.natAbs_neg] using Int.natAbs_of_nonneg (a := -a) h'

grind_pattern int_le_nat_mul => (m : Int) * x
grind_pattern int_natAbs_nonneg => (a.natAbs : Int)
grind_pattern int_natAbs_of_nonneg => (a.natAbs : Int)
grind_pattern int_natAbs_of_nonpos => (a.natAbs : Int)
grind_pattern int_sq_le_sq => -T ≤ a, a ≤ T, a * a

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

theorem min_le_left (a b : Nat) : Nat.min a b ≤ a := Nat.min_le_left a b
grind_pattern min_le_left => Nat.min a b

theorem min_le_right (a b : Nat) : Nat.min a b ≤ b := Nat.min_le_right a b
grind_pattern min_le_right => Nat.min a b

theorem le_min {a b c : Nat} : a ≤ Nat.min b c ↔ a ≤ b ∧ a ≤ c := Nat.le_min
grind_pattern le_min => a ≤ Nat.min b c

theorem min_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := Nat.min_eq_left h
theorem min_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := Nat.min_eq_right h

theorem le_max_left (a b : Nat) : a ≤ Nat.max a b := Nat.le_max_left a b
grind_pattern le_max_left => Nat.max a b

theorem le_max_right (a b : Nat) : b ≤ Nat.max a b := Nat.le_max_right a b
grind_pattern le_max_right => Nat.max a b

theorem max_le {a b c : Nat} : Nat.max a b ≤ c ↔ a ≤ c ∧ b ≤ c := Nat.max_le
grind_pattern max_le => Nat.max a b ≤ c

theorem sub_le (n m : Nat) : n - m ≤ n := Nat.sub_le n m
grind_pattern sub_le => n - m

theorem sub_add_cancel {n m : Nat} (h : m ≤ n) : n - m + m = n := Nat.sub_add_cancel h
grind_pattern sub_add_cancel => n - m

theorem le_sub_iff_add_le {k m n : Nat} (h : k ≤ m) : n ≤ m - k ↔ n + k ≤ m :=
  Nat.le_sub_iff_add_le h

theorem sub_eq_zero_of_le {n m : Nat} (h : n ≤ m) : n - m = 0 := Nat.sub_eq_zero_of_le h

theorem mul_add (n m k : Nat) : n * (m + k) = n * m + n * k := Nat.mul_add n m k

theorem add_mul (n m k : Nat) : (n + m) * k = n * k + m * k := Nat.add_mul n m k

theorem mul_sub_left_distrib (n m k : Nat) : n * (m - k) = n * m - n * k :=
  Nat.mul_sub_left_distrib n m k

theorem le_div_iff_mul_le {k x y : Nat} (hk : 0 < k) : x ≤ y / k ↔ x * k ≤ y :=
  Nat.le_div_iff_mul_le hk
grind_pattern le_div_iff_mul_le => y / k, x * k

theorem div_le_of_le_mul {m n k : Nat} (h : m ≤ k * n) : m / k ≤ n :=
  Nat.div_le_of_le_mul h
grind_pattern div_le_of_le_mul => m / k, k * n

theorem div_le_of_le_mul_comm {m n k : Nat} (h : m ≤ n * k) : m / k ≤ n :=
  Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using h)
grind_pattern div_le_of_le_mul_comm => m / k, n * k

end Tel.Arith
