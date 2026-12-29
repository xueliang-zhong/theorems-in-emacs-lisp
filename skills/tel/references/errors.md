# Messages of tel check

Search this page for a few words of what you see. The message comes first in
the output, after `FILE:LINE:COLUMN: error: NAME:`. The most common come first.

## Before Lean runs (exit 2)

These are about the translation. Nothing was proved or refused yet.

| Seen | Cause | Write |
|---|---|---|
| `match-string needs a string-match before it in this function` | No search before it, or something in between may change the match data: `split-string`, `string-trim`, a function of the file that searches, a loop or a `lambda` that searches. | Read the match data right after the search, or keep what it found in a variable. |
| `match-string must be given the variable that string-match searched` | The match data is about another string. | The same variable. |
| `cannot show that the string-match before ... found something` | After a failed search Emacs keeps the old match data. | Read it only where the search is known to have found something, as in `(when (string-match ...) ...)`. |
| `a regexp must be a literal string here` | The regexp is computed. | A literal, or leave this part out. |
| `split-string takes only a literal separator` | The separator is a regexp, or holds `[ ] * + ? . ^ $ \\`. | Not yet supported; leave this part out of what tel checks. |
| `format takes only %s, %d and %%` | A width, a flag, or another directive. | `concat` and `number-to-string`, or leave it out. |
| `cannot show that the string to replace in ... is not empty` | `string-replace` signals an error for an empty string to replace. | A test that it is not empty, or a `:requires`. |
| `give the type of X in :locals` | A loop carries the local X, whose type tel cannot tell from how it starts. | `:locals ((X TYPE))` in the `tel-declare`. |
| `X is not a local variable or an argument here` | `setq` or `push` of a global variable. | Keep the state in a local, or move the pure part into a function of its own. |
| `the value of F is not used; only statements such as setq may stand here` | A form before the last one, or in a loop body, that is not a statement; it could signal an error that Lean would not see. | Drop it if it does nothing, or use its value. |
| `nreverse of X, which is not a list that only this function holds` | X is an argument, or is stored or passed on. | `reverse`. |
| `X is read after nreverse took it apart` | Emacs's X is broken after `nreverse`. | Read the result, not X, or use `reverse`. |
| `a loop after an if or a pcase that sets variables is not supported` | Each branch would need its own copy of the loop. | Move the loop into a function of its own. |
| `cannot show that (- n 1) is not negative` | `-` on `nat` stops at 0 in Lean but not in Elisp, and tel could not show that `1 <= n` where the form is. | A test that makes it true, such as `(if (= n 0) ... (- n 1))`, or `(max 0 (- n 1))` if stopping at 0 is what you mean. In a statement, put the premise before the term: `(implies (> n 0) (= (- n 1) ...))`. |
| `cannot show that the divisor in (% n d) is not zero` | Elisp signals an error on division by zero. | A `:requires (> d 0)`, a test, or a premise before the term. If an earlier theorem gives it, `:using ((my-lemma n))`. |
| `cannot show that the list in (car xs) is not empty` | `(car nil)` is `nil` in Elisp, and a number can't be. | Test first, `(if xs (car xs) 0)`; or use `(or (car xs) 0)`, or a result type `(or null nat)`. |
| `cannot tell the type of ...` | A literal or `nil` that could have several types, such as `'()` or `(list)`. | Give it a place with a known type, or in a theorem write `(the (list nat) nil)`. |
| `nil is ambiguous here: false or the empty list?` | The same, for `nil`. | The same. |
| `X has type nat, but bool is needed` | A number used as a truth value, or the like. | Compare it: `(> x 0)`. |
| `X is never nil, so it always counts as true` | A number or string as a condition. | The same. |
| `= compares numbers; use equal for other values` | `=` on lists, strings or symbols. | `equal`; `eq` only for symbols. |
| `F needs a tel-declare before this use` | A call of a function that has no `tel-declare`, or one that comes later in the file. | Declare it, above the caller. |
| `F is not supported` | A function that tel has no translation for. | Write it yourself in the file and declare it, or see the list in `README.md`. |
| `no defun of F in this file` | `tel-declare` names a function that the file does not define. | The name, or the `defun`. |
| `the arguments differ from the defun` | The names in `tel-declare` and in the `defun` are not the same, in order. | The same names. `&optional` and `&rest` are not supported. |
| `the body of F must be a single expression` | Several forms in the body, after the docstring. | A `progn` is not enough either: write one expression. |
| `F is not a tel form; expected ...` | A misspelt form, such as `tel-theorm`. | The name. `tel-deftheorem` is now `tel-theorem`. |
| `the statement is missing: add :prop` | `tel-theorem` without `:prop`. | `:prop P`. |
| `:by takes tactic forms; Lean text goes in :by-lean` | `:by "omega"`. | `:by (omega)`. |
| `X is not a known tactic` | A Lean tactic name, such as `(linarith)`. | A tactic from the skill's table, or `(lean "...")`. |
| `X is not a declared function, an earlier theorem or a hypothesis` | A name in a proof that tel does not know: a typo, a theorem further down, or a Lean name. | The Lisp name, a theorem above this one, or `(lean "Nat.add_comm")` for a Lean name. |
| `facts take no square brackets` | `(simp [f])`. | `(simp f)`. |
| `simp cannot use X; try grind` | A fact name such as `*` that only `grind` uses. | `(grind *)`. |
| `X is a variable, not a fact` | A variable among the facts of `simp` or `grind`. | Leave it out, or give a hypothesis about it. |
| `wrong number of arguments` | A call or a fact with too few or too many arguments. A loop `F/L` takes F's arguments first. | The arguments, in order. |
| `F/L` unknown, or `F has no named-let L` | A loop not declared in `:loops`, or not found in the body. | `:loops ((L ((VAR TYPE)...) TYPE ...))`, with the variables of the `named-let`, in order. |
| `G needs :termination-by, since F has it` | Mutually recursive functions with a measure on only some of them. | A measure on each. |
| `the file redefines the built-in X` | The file defines a function that tel translates itself, such as `take`. | Another name. |

## When Lean runs (exit 1)

The theorem is refused or incomplete; the others are checked as usual.

| Seen | Cause | Write |
|---|---|---|
| `incomplete: no :by proof` | There is no proof yet. | A proof, or leave it as a list of what is left. |
| `incomplete: the proof depends on sorry` | A `(hole)`, or a theorem that it uses is incomplete or refused. | Look for the first one that is not proved: the others follow from it. |
| `the goal here:` (a note) | A `(hole)`: the goal at that point, with its names. | Replace the hole with a tactic for that goal. |
| `` `grind` failed`` with a long list of hypotheses | `grind` got lost, often in facts that too many lemmas implied. | Give it fewer facts, or cut the step in two with `have`. Read the goal: real values in it mean a fact is missing. |
| `omega could not prove the goal` with a counterexample | The goal is not linear, or a fact is missing. | `omega` sees `(f x)` and `(* a b)` as unknowns: give their facts with `have`, or use `(grind *)`. |
| `unsolved goals` | The tactics ran out before the goal did. | Add a tactic; `(hole)` shows what is left. |
| `No goals to be solved` | A tactic after the goal was closed. | Remove it. |
| `failed to prove termination` | tel could not show that a recursive call is smaller. | A `:termination-by` that decreases, or `:using` the fact that shows it. |
| `simp can unfold the recursive F without end` | `(simp F)` on a recursive function. | `(simp (F x))` for the call to unfold, `(rw (F x))`, or `grind`. |
| `Too many variable names provided at alternative` | A case of `induction` or `fun-induction` names more than it has. | Fewer names; `(hole)` in the case shows what it has. |
| `Did not find an occurrence of the pattern` | `rw` with a fact whose left side is not in the goal. | Unfold first, or rewrite the other way, `(<- h)`. |
| `uses axioms that are not allowed` | A proof that rests on an axiom other than Lean's standard ones, such as `native_decide`. | Another proof; `(decide)` checks with the kernel. |
| `a proof changes the meaning of X` | Lean text in a proof that redefines what the statement uses. | Remove it. |
| `cannot show that ... satisfies the :requires of F` | A call does not meet F's precondition. | A premise or a test before the call. |

## The tool (exit 3)

| Seen | Cause | Write |
|---|---|---|
| `cannot find lean` | The Lean toolchain is not installed. | Install `elan`; tel selects the version in `lean/lean-toolchain`. |
| `lake build ... failed` | tel's own Lean library did not build. | Run `cd lean && lake build`, and read its error. |
