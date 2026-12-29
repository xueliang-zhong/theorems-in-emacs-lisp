/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
Level 2: a small model of Emacs Lisp evaluation, for theorems about programs
rather than about the functions they compute.

`Eval F e s r s'` says that `e`, started in state `s`, finishes with outcome
`r` in state `s'`. An expression that does not terminate has no outcome.
`F` describes every function except `not`; theorems hold for each choice of
`F`, so nothing is assumed about what a call does.

Left out: `catch`, macros, closures, and the difference between dynamic and
lexical binding (`let` saves and restores the one variable cell).
-/

namespace Tel.Lisp

inductive Value where
  | nil
  | int (n : Int)
  | sym (name : String)
  | str (text : String)
  | cons (car cdr : Value)
  deriving DecidableEq, Repr

def Value.t : Value := .sym "t"

/-- The state: variables, and whatever else calls can observe or change. -/
structure State where
  vars : String → Option Value
  world : List Value

def State.set (s : State) (x : String) (v : Option Value) : State :=
  { s with vars := fun y => if y = x then v else s.vars y }

inductive Outcome where
  | value (v : Value)
  | signal (symbol data : Value)

inductive Expr where
  | const (v : Value)
  | var (x : String)
  | setq (x : String) (e : Expr)
  | cond (c a b : Expr)
  | progn (a b : Expr)
  | while (c body : Expr)
  | let (x : String) (e body : Expr)
  /-- `(condition-case nil body (error handler))` -/
  | protect (body handler : Expr)
  | call (f : String) (args : List Expr)

/-- What a function may do: arguments, state before, outcome, state after. -/
abbrev Functions := String → List Value → State → Outcome → State → Prop

def Value.not (v : Value) : Value := if v = .nil then .t else .nil

/-- `not` has its usual meaning; other functions are given by `F`. -/
def Apply (F : Functions) (f : String) (args : List Value) (s : State) (r : Outcome)
    (s' : State) : Prop :=
  if f = "not" then
    match args with
    | [v] => r = .value v.not ∧ s' = s
    | _ => (∃ data, r = .signal (.sym "wrong-number-of-arguments") data) ∧ s' = s
  else F f args s r s'

mutual
inductive Eval (F : Functions) : Expr → State → Outcome → State → Prop where
  | const : Eval F (.const v) s (.value v) s
  | var : s.vars x = some v → Eval F (.var x) s (.value v) s
  | varVoid : s.vars x = none →
      Eval F (.var x) s (.signal (.sym "void-variable") (.cons (.sym x) .nil)) s
  | setq : Eval F e s (.value v) s₁ → Eval F (.setq x e) s (.value v) (s₁.set x (some v))
  | setqSignal : Eval F e s (.signal y d) s₁ → Eval F (.setq x e) s (.signal y d) s₁
  | condThen : Eval F c s (.value v) s₁ → v ≠ .nil → Eval F a s₁ r s₂ →
      Eval F (.cond c a b) s r s₂
  | condElse : Eval F c s (.value .nil) s₁ → Eval F b s₁ r s₂ → Eval F (.cond c a b) s r s₂
  | condSignal : Eval F c s (.signal y d) s₁ → Eval F (.cond c a b) s (.signal y d) s₁
  | progn : Eval F a s (.value v) s₁ → Eval F b s₁ r s₂ → Eval F (.progn a b) s r s₂
  | prognSignal : Eval F a s (.signal y d) s₁ → Eval F (.progn a b) s (.signal y d) s₁
  | whileDone : Eval F c s (.value .nil) s₁ → Eval F (.while c body) s (.value .nil) s₁
  | whileStep : Eval F c s (.value v) s₁ → v ≠ .nil → Eval F body s₁ (.value w) s₂ →
      Eval F (.while c body) s₂ r s₃ → Eval F (.while c body) s r s₃
  | whileTest : Eval F c s (.signal y d) s₁ → Eval F (.while c body) s (.signal y d) s₁
  | whileBody : Eval F c s (.value v) s₁ → v ≠ .nil → Eval F body s₁ (.signal y d) s₂ →
      Eval F (.while c body) s (.signal y d) s₂
  | let : Eval F e s (.value v) s₁ → Eval F body (s₁.set x (some v)) r s₂ →
      Eval F (.let x e body) s r (s₂.set x (s₁.vars x))
  | letSignal : Eval F e s (.signal y d) s₁ → Eval F (.let x e body) s (.signal y d) s₁
  | protect : Eval F body s (.value v) s₁ → Eval F (.protect body handler) s (.value v) s₁
  | protectSignal : Eval F body s (.signal y d) s₁ → Eval F handler s₁ r s₂ →
      Eval F (.protect body handler) s r s₂
  | call : EvalArgs F args s (.inl vs) s₁ → Apply F f vs s₁ r s₂ →
      Eval F (.call f args) s r s₂
  | callSignal : EvalArgs F args s (.inr (y, d)) s₁ →
      Eval F (.call f args) s (.signal y d) s₁

/-- Arguments are evaluated from left to right, up to the first signal. -/
inductive EvalArgs (F : Functions) :
    List Expr → State → List Value ⊕ (Value × Value) → State → Prop where
  | nil : EvalArgs F [] s (.inl []) s
  | cons : Eval F e s (.value v) s₁ → EvalArgs F es s₁ (.inl vs) s₂ →
      EvalArgs F (e :: es) s (.inl (v :: vs)) s₂
  | head : Eval F e s (.signal y d) s₁ → EvalArgs F (e :: es) s (.inr (y, d)) s₁
  | tail : Eval F e s (.value v) s₁ → EvalArgs F es s₁ (.inr p) s₂ →
      EvalArgs F (e :: es) s (.inr p) s₂
end

/-- Both expressions have the same outcomes and final states, from every
state and whatever the functions do. In particular one terminates if and only
if the other does. -/
def SameEval (x y : Expr) : Prop :=
  ∀ (F : Functions) (s : State) (r : Outcome) (s' : State), Eval F x s r s' ↔ Eval F y s r s'

theorem SameEval.refl (x : Expr) : SameEval x x := fun _ _ _ _ => Iff.rfl
theorem SameEval.symm (h : SameEval x y) : SameEval y x := fun F s r s' => (h F s r s').symm
theorem SameEval.trans (h : SameEval x y) (h' : SameEval y z) : SameEval x z :=
  fun F s r s' => (h F s r s').trans (h' F s r s')

theorem eval_const : Eval F (.const v) s r s' ↔ r = .value v ∧ s' = s :=
  ⟨fun | .const => ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ .const⟩

/-- How a conditional can finish. -/
theorem eval_cond : Eval F (.cond c a b) s r s' ↔
    (∃ v s₁, Eval F c s (.value v) s₁ ∧ v ≠ .nil ∧ Eval F a s₁ r s') ∨
    (∃ s₁, Eval F c s (.value .nil) s₁ ∧ Eval F b s₁ r s') ∨
    (∃ y d, Eval F c s (.signal y d) s' ∧ r = .signal y d) := by
  constructor
  · intro h
    cases h with
    | condThen hc hv ha => exact .inl ⟨_, _, hc, hv, ha⟩
    | condElse hc hb => exact .inr (.inl ⟨_, hc, hb⟩)
    | condSignal hc => exact .inr (.inr ⟨_, _, hc, rfl⟩)
  · rintro (⟨v, s₁, hc, hv, ha⟩ | ⟨s₁, hc, hb⟩ | ⟨y, d, hc, rfl⟩)
    · exact .condThen hc hv ha
    · exact .condElse hc hb
    · exact .condSignal hc

/-- How a call of `not` can finish. -/
theorem eval_not : Eval F (.call "not" [c]) s r s' ↔
    (∃ v, Eval F c s (.value v) s' ∧ r = .value v.not) ∨
    (∃ y d, Eval F c s (.signal y d) s' ∧ r = .signal y d) := by
  constructor
  · intro h
    cases h with
    | call hargs happly =>
      cases hargs with
      | cons hc hnil =>
        cases hnil
        simp only [Apply, ite_true] at happly
        obtain ⟨rfl, rfl⟩ := happly
        exact .inl ⟨_, hc, rfl⟩
    | callSignal hargs =>
      cases hargs with
      | head hc => exact .inr ⟨_, _, hc, rfl⟩
      | tail _ hnil => cases hnil
  · rintro (⟨v, hc, rfl⟩ | ⟨y, d, hc, rfl⟩)
    · exact .call (.cons hc .nil) (by simp [Apply])
    · exact .callSignal (.head hc)

theorem Value.not_eq_nil {v : Value} : v.not = .nil ↔ v ≠ .nil := by
  unfold Value.not Value.t; split <;> simp_all

/-- Prove that two programs with `if` and `not` behave alike, by looking at every
way in which each of them can finish. -/
macro "same_eval" : tactic => `(tactic| (
  intro F s r s'
  simp only [eval_cond, eval_not, eval_const]
  grind [Value.not_eq_nil, Value.not]))

end Tel.Lisp
