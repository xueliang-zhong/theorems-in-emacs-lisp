/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tel.Regex

/-!
`string-match` and what it leaves behind, as Elisp has them.

Match data is a list with an entry for each group, the whole match first:
its start and end, or `none` for a group that took no part.  It is empty
when nothing matched, as `nil` is in Elisp.  Matching uses
the standard syntax table.  `fold` is `case-fold-search`.
-/

namespace Tel.Match

open Tel.Regex

/-- The codes of the characters of `s`. -/
def codes (s : String) : Array Nat := (s.toList.map Char.toNat).toArray

/-- The groups of a match found with `caps`, from group 1 on. -/
def groups (caps : Caps) : List (Option (Nat × Nat)) :=
  ((List.range (caps.size / 2)).drop 1).map fun n =>
    let a := caps.getD (2 * n) 0
    if a = 0 then none else some (a - 1, caps.getD (2 * n + 1) 0 - 1)

/-- A match found from `start` on: where it begins, ends, and its groups. -/
abbrev Hit (src : Src) (r : Re) (start : Nat) :=
  { m : Nat × Nat × Caps // start ≤ m.1 ∧ m.1 ≤ src.size ∧ Match src r m.1 #[] m.2.1 m.2.2 }

/-- `Regex.forward`, which also tells that the match begins in the text. -/
def search (src : Src) (r : Re) (lead : Option Nat) (start : Nat) :
    (n i : Nat) → start ≤ i → Option (Hit src r start)
  | 0, _, _ => none
  | n + 1, i, h =>
    if (match lead with | some x => src.at_ i != x || i ≥ src.size | none => false) then
      search src r lead start n (i + 1) (by omega)
    else if hs : i ≤ src.size then
      match run src r i #[] (fun j c m => some ⟨(i, j, c), h, hs, m⟩) with
      | some m => some m
      | none => search src r lead start n (i + 1) (by omega)
    else none

/-- `(string-match re s start)`: the match data of the first match of `re` in `s`
from `start` on, or `[]`.  A regexp that does not parse matches nothing;
tel only lets through those that Emacs reads. -/
def data (re : String) (fold : Bool) (s : String) (start : Nat) : List (Option (Nat × Nat)) :=
  match parse (codes re) fold with
  | .error _ => []
  | .ok r =>
    let src : Src := { pre := codes s }
    match search src r r.lead start (src.pre.size + 1 - start) start (Nat.le_refl _) with
    | some m => some (m.1.1, m.1.2.1) :: groups m.1.2.2
    | none => []

/-- Where the match begins: what `string-match` returns. -/
def start (d : List (Option (Nat × Nat))) : Option Nat := (d.headD none).map (·.1)

/-- `(match-beginning n)`, or with `last`, `(match-end n)`. -/
def bound (d : List (Option (Nat × Nat))) (n : Nat) (last : Bool) : Option Nat :=
  (d.getD n none).map fun p => if last then p.2 else p.1

/-- `(match-string n s)`. -/
def group (d : List (Option (Nat × Nat))) (n : Nat) (s : String) : Option String :=
  (d.getD n none).map fun p => String.ofList ((s.toList.take p.2).drop p.1)

/-- `(string-match-p re s start)`. -/
def position (re : String) (fold : Bool) (s : String) (start : Nat) : Option Nat :=
  Tel.Match.start (data re fold s start)

theorem group_length {d n s t} (h : group d n s = some t) : t.length ≤ s.length := by
  unfold group at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, _, rfl⟩ := h
  simp only [← String.length_toList, String.toList_ofList, List.length_drop, List.length_take]
  omega

/-! ## Where matches lie

A match and its groups lie within the text, so `match-end` can be the start
of the next search. -/

theorem set_le {c : Caps} {B k v : Nat} (hc : ∀ x, c.getD x 0 ≤ B) (hv : v ≤ B) :
    ∀ x, (c.setIfInBounds k v).getD x 0 ≤ B := by
  intro x
  have := hc x
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at *
  split
  · split <;> simp_all
  · exact this

theorem pad_le {c : Caps} {B m : Nat} (hc : ∀ x, c.getD x 0 ≤ B) :
    ∀ x, (c ++ Array.replicate m 0).getD x 0 ≤ B := by
  intro x
  have := hc x
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append] at *
  split
  · simp_all
  · simp [Array.getElem?_replicate]; split <;> simp

theorem put_le {c : Caps} {B n i j : Nat} (hc : ∀ x, c.getD x 0 ≤ B) (hi : i + 1 ≤ B) (hj : j + 1 ≤ B) :
    ∀ x, (c.put n i j).getD x 0 ≤ B := by
  unfold Caps.put
  apply set_le _ hj
  apply set_le _ hi
  split
  · exact pad_le hc
  · exact hc

theorem size_le (s : String) : ({ pre := codes s } : Src).size ≤ s.length := by
  simp [Src.size, codes, String.length_toList]
  omega

theorem again_le {src : Src} {f : Bool} : ∀ {a i : Nat} (n : Nat),
    i ≤ src.size → again src f a i n = true → i + n ≤ src.size
  | _, _, 0, hi, _ => by omega
  | a, i, n + 1, _, h => by
    simp only [again, Bool.and_eq_true, decide_eq_true_eq] at h
    have := again_le (a := a + 1) (i := i + 1) n (by omega) h.2
    omega

theorem match_le {src : Src} {r : Re} {i : Nat} {c : Caps} {j : Nat} {c' : Caps}
    (m : Match src r i c j c') : i ≤ src.size → (∀ x, c.getD x 0 ≤ src.size + 1) →
      i ≤ j ∧ j ≤ src.size ∧ ∀ x, c'.getD x 0 ≤ src.size + 1 := by
  induction m with
  | eps => exact fun hi hc => ⟨Nat.le_refl _, hi, hc⟩
  | chr h _ => exact fun _ hc => ⟨by omega, by omega, hc⟩
  | set h _ => exact fun _ hc => ⟨by omega, by omega, hc⟩
  | assert _ => exact fun hi hc => ⟨Nat.le_refl _, hi, hc⟩
  | seq _ _ ih1 ih2 =>
    intro hi hc
    have ⟨a1, a2, a3⟩ := ih1 hi hc
    have ⟨b1, b2, b3⟩ := ih2 a2 a3
    exact ⟨by omega, b2, b3⟩
  | altL _ ih => exact ih
  | altR _ ih => exact ih
  | star0 => exact fun hi hc => ⟨Nat.le_refl _, hi, hc⟩
  | starS _ _ ih1 ih2 =>
    intro hi hc
    have ⟨a1, a2, a3⟩ := ih1 hi hc
    have ⟨b1, b2, b3⟩ := ih2 a2 a3
    exact ⟨by omega, b2, b3⟩
  | group _ ih =>
    intro hi hc
    have ⟨a1, a2, a3⟩ := ih hi hc
    exact ⟨a1, a2, put_le a3 (by omega) (by omega)⟩
  | back _ _ h =>
    intro hi hc
    exact ⟨by omega, again_le _ hi h, hc⟩

theorem groups_le {c : Caps} {B : Nat} (hc : ∀ x, c.getD x 0 ≤ B + 1) :
    ∀ n p, (groups c).getD n none = some p → p.1 ≤ B ∧ p.2 ≤ B := by
  intro n p h
  simp only [groups, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop] at h
  cases hk : (List.range (c.size / 2))[1 + n]? with
  | none => simp [hk] at h
  | some m =>
    simp only [hk, Option.map_some, Option.getD_some] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      have := hc (2 * m)
      have := hc (2 * m + 1)
      simp only
      omega

theorem data_le {re : String} {fold : Bool} {s : String} {start : Nat} :
    ∀ n p, (data re fold s start).getD n none = some p → p.1 ≤ s.length ∧ p.2 ≤ s.length := by
  intro n p h
  have hs := size_le s
  unfold data at h
  cases hp : parse (codes re) fold with
  | error e => simp [hp] at h
  | ok r =>
    simp only [hp] at h
    split at h
    · rename_i m _
      obtain ⟨⟨i, j, c⟩, _, h2, hm⟩ := m
      have ⟨a1, a2, a3⟩ := match_le hm h2 (by intro x; simp)
      dsimp only at a1 a2 a3 h2
      cases n with
      | zero =>
        simp only [List.getD_cons_zero, Option.some.injEq] at h
        subst h; simp only; omega
      | succ n =>
        simp only [List.getD_cons_succ] at h
        have := groups_le a3 n p h
        omega
    · simp at h

/-- What `match-beginning` and `match-end` give lies within the text. -/
theorem bound_le (re : String) (fold : Bool) (s : String) (start n : Nat) (last : Bool) :
    (bound (data re fold s start) n last).getD 0 ≤ s.length := by
  unfold bound
  cases h : (data re fold s start).getD n none with
  | none => simp
  | some p =>
    have := data_le n p h
    simp only [Option.map_some, Option.getD_some]
    split <;> omega
grind_pattern bound_le => bound (data re fold s start) n last

/-- After a match, the whole match has its bounds. -/
theorem bound_zero {d : List (Option (Nat × Nat))} (h : start d ≠ none) (last : Bool) :
    bound d 0 last ≠ none := by
  unfold start at h
  unfold bound
  cases d with
  | nil => simp at h
  | cons x _ => cases x <;> simp_all
grind_pattern bound_zero => start d, bound d 0 last

/-! ## Progress

A regexp that cannot match the empty string ends each match after where the
search began, so a loop that searches again from `match-end` goes forward. -/

/-- The fewest characters that a match of `r` takes. -/
def minLen : Re → Nat
  | .chr _ | .set _ => 1
  | .seq a b => minLen a + minLen b
  | .alt a b => min (minLen a) (minLen b)
  | .group _ a => minLen a
  | _ => 0

theorem match_minLen {src : Src} {r : Re} {i : Nat} {c : Caps} {j : Nat} {c' : Caps}
    (m : Match src r i c j c') : i + minLen r ≤ j := by
  induction m with
  | seq _ _ ih1 ih2 => simp only [minLen]; omega
  | altL _ ih => simp only [minLen]; omega
  | altR _ ih => simp only [minLen]; omega
  | group _ ih => simpa only [minLen] using ih
  | chr _ _ => simp only [minLen]; omega
  | set _ _ => simp only [minLen]; omega
  | starS _ _ ih1 _ => simp only [minLen] at *; omega
  | _ => simp only [minLen]; omega

/-- The fewest characters that a match of the regexp `re` takes. -/
def leastLength (re : String) (fold : Bool) : Nat :=
  match parse (codes re) fold with
  | .ok r => minLen r
  | .error _ => 0

theorem progress {re : String} {fold : Bool} (h : 0 < leastLength re fold) (s : String)
    (start : Nat) :
    Tel.Match.start (data re fold s start) ≠ none →
      start < (bound (data re fold s start) 0 true).getD 0 := by
  intro hs
  unfold leastLength at h
  unfold Tel.Match.start bound data at *
  cases hp : parse (codes re) fold with
  | error e => simp [hp] at h
  | ok r =>
    simp only [hp] at h hs ⊢
    revert hs
    generalize search _ r r.lead start _ start _ = found
    intro hs
    cases found with
    | none => simp at hs
    | some m =>
      obtain ⟨⟨i, j, c⟩, h1, _, hm⟩ := m
      have := match_minLen hm
      dsimp only at h1 this
      simp only [List.getD_cons_zero, List.headD_cons, Option.map_some, Option.getD_some, ite_true]
      omega

end Tel.Match
