---
name: tel
description: Write, check and fix tel theorems, which prove things about Emacs Lisp functions with Lean 4. Use for tel-declare, tel-theorem, tel-type, tel-relation and tel-lean forms in .el files, and for the output of bin/tel.
license: Apache-2.0
---

# tel

tel puts Lean 4 theorems next to Emacs Lisp functions, in the same file and in
Lisp syntax. `tel check` translates the forms to Lean, runs Lean, and maps
every error back to a line of the `.el` file. The forms expand to `nil`, so
the code runs as it is. Proofs are Lisp lists of tactics, not Lean text:
read the tables below before writing one, since Lean habits give wrong text.
Paths are relative to the root of the tel repository.

## The loop

```
bin/tel check FILE.el           # 0: all proved, 1: failed or incomplete, 2: not translatable, 3: tool error
bin/tel check --json FILE.el    # the same, as data
bin/tel obligations FILE.el     # list theorems, side conditions and termination obligations
bin/tel obligations --json FILE.el   # the same list, as data
bin/tel emit FILE.el            # the Lean that tel makes, to see what a form means
bin/tel diff-test FILE.el       # run each declared function in Emacs and in Lean, and compare
bin/tel mutate FILE.el          # change the code a little; list what no theorem notices
bin/tel check --statements-from REV FILE.el   # list statements changed since a Git revision
bin/tel check --lean-escapes FILE.el          # list raw Lean escape uses and counts
```

`tel obligations` does not run Lean. It reads the translation IR and highlights
explicit theorems (marking a missing `:by`), side conditions inside theorem
statements, implicit side or termination obligations from declarations that no
`tel-theorem` states, and top-level defuns that have no `tel-declare` yet, with
source locations. For each side or termination condition it also says whether
the automatic tactic handles it or which `:using` theorems and facts support
it, as a checklist for writing proofs.

1. Write the `defun`, then its `tel-declare`. Check: an error here is about the
   translation, such as a type that tel cannot tell, or a side condition.
2. Write the `tel-theorem` with `:prop` and no `:by`. Check: it is reported as
   incomplete, which shows that the statement translates.
3. Write the proof. Where you are unsure, put `(hole)`: the check prints the
   goal at that point, with the names that it may use.
4. Read the first line of an error: it is at the Elisp form that caused it.
5. Finish when `bin/tel check` exits with 0. Run `bin/tel diff-test` too: a
   proof is about the Lean translation, and the test shows that it behaves
   like the Elisp.
6. Run `bin/tel mutate FILE.el`. A change that every theorem survives is a
   behaviour that no theorem states: add one, or say why the change leaves the
   function as it was.

Never get a pass by weakening a statement, adding a `:requires`, or replacing
a proof by `:by-lean` with `sorry`. A theorem without `:by` is honest: it is
reported as incomplete. If a claim cannot be proved, say which goal is open.

## A worked file

```elisp
;;; worked.el --- tel in one file -*- lexical-binding: t; -*-

(require 'tel)

;; A type: a symbol, or a list that starts with one.
(tel-type shape (or (circle nat) (rect nat nat)))

(defun shape-area (s)
  "Return the area of S, with pi taken as 3."
  (pcase s
    (`(circle ,r) (* 3 r r))
    (`(rect ,w ,h) (* w h))))
(tel-declare shape-area ((s shape)) :returns nat)

;; A loop, which Emacs runs without going deeper.
(defun total-area (shapes)
  "Return the sum of the areas of SHAPES."
  (named-let add ((rest shapes) (acc 0))
    (if (null rest) acc (add (cdr rest) (+ acc (shape-area (car rest)))))))
(tel-declare total-area ((shapes (list shape))) :returns nat
  :loops ((add ((rest (list shape)) (acc nat)) nat :termination-by (length rest))))

;; A precondition, which every caller has to meet.
(defun mean-area (shapes)
  "Return the mean area of SHAPES, which must not be empty."
  (/ (total-area shapes) (length shapes)))
(tel-declare mean-area ((shapes (list shape))) :returns nat :requires (consp shapes))

(tel-theorem area-of-a-square ((w nat))
  :prop (= (shape-area (list 'rect w w)) (* w w))
  :by (simp shape-area))

(tel-theorem add-is-a-sum ((shapes (list shape)) (rest (list shape)) (acc nat))
  :prop (= (total-area/add shapes rest acc) (+ acc (apply #'+ (mapcar #'shape-area rest))))
  :by ((fun-induction (total-area/add shapes rest acc)) (all-goals (grind))))

(tel-theorem total-of-two ((a shape) (b shape))
  :prop (= (total-area (list a b)) (+ (shape-area a) (shape-area b)))
  :by ((unfold total-area) (simp add-is-a-sum)))

(tel-theorem mean-at-most-total ((shapes (list shape)))
  :prop (implies (consp shapes) (<= (mean-area shapes) (total-area shapes)))
  :by ((intro h) (unfold mean-area) (grind /)))

;;; worked.el ends here
```

## The forms

| Form | What it is |
|---|---|
| `(tel-declare F ((ARG TYPE)...) :returns TYPE OPTION...)` | The types of the `defun` of F, so that theorems can mention it; if F has an inline Emacs `(declare (ftype ...))`, it is checked against this declaration |
| `(tel-theorem NAME ((ARG TYPE)...) :prop P :by PROOF)` | A theorem; without `:by` it is incomplete |
| `(tel-type NAME (member A B))` | One of these symbols |
| `(tel-type NAME (struct (SLOT TYPE)...))` | The `cl-defstruct` NAME of the same file |
| `(tel-type NAME (or A (B TYPE...)))` | A symbol, or a list that starts with one; can contain NAME |
| `(tel-type NAME (or A ... :other))` | As above, and any other symbol too |
| `(tel-type NAME (lean "TYPE"))` | A type from an imported Lean library, such as `ℝ` |
| `(tel-import MODULE...)` | Import Lean modules, such as `(tel-import Mathlib)` |
| `(tel-external NAME ((ARG TYPE)...) :returns TYPE :lean "TERM")` | A Lean-only function, such as `Real.sin`; skipped by `tel diff-test` |
| `(tel-relation NAME ((ARG TYPE)...) (RULE ((VAR TYPE)...) PREMISE... (NAME ...))...)` | What its rules give, like an inductive predicate |
| `(tel-lean "...")` | Lean text, as a last resort |

Options of `tel-declare`:

| Option | For |
|---|---|
| `:returns TYPE` | The return type of the function |
| `:requires P` | A precondition; every call has to meet it |
| `:termination-by TERM` | A recursive function: a `nat` that each call makes smaller |
| `:using (FACT...)` | Earlier theorems that side conditions and termination need |
| `:loops ((L ((VAR TYPE)...) TYPE OPTION...))` | A `named-let` L in the body; it becomes `F/L` |
| `:locals ((VAR TYPE)...)` | Types of local variables that `setq`, `push` or a loop changes and that start as `nil` |
| `:loops ((while OPTION...))` | `:termination-by` and `:requires` of a `while`, which becomes `F/while` |
| `:types (A...)` | Type parameters |

A loop `F/L` takes F's arguments first, then L's variables: in the file above,
`(total-area/add shapes rest acc)`. Use `named-let` for any loop that may run
long: Emacs runs it without going deeper, but recursion stops at
`max-lisp-eval-depth`, which tel does not model.

## Types, and what Elisp means

| Type | Values | Note |
|---|---|---|
| `nat`, `int` | integers, unbounded | `(- a b)` on `nat` needs `b <= a`, or write `(max 0 (- a b))` |
| `float` | IEEE 754 binary64 floats (Lean `Float`) | float literals and `float-pi`; `sin cos tan asin acos atan sqrt exp log ffloor fceiling float isnan`; not mathematical reals, and opaque functions like `sin` do not reduce under `decide` |
| `rat` | exact rationals (Lean `Rat`) | `(rat n d)`, `rat-add sub mul div neg inv abs pow`, `rat-num den`, and `rat-lt le gt ge eq ne`; no `+ - * /` overloading because Emacs has no rational values, and not real analysis |
| `bool` | `t`, `nil` | |
| `string` | strings | characters are `nat`, as in Elisp; `split-string` only with a literal separator, `format` only with `%s`, `%d`, `%%`; text properties are left out; regexps are literal strings, and `match-string` must follow a `string-match` of the same variable |
| `(list T)`, `(cons A B)` | lists, pairs | `nil` is the empty list |
| `(or null T)` | a T or `nil` | T must not have `nil` itself; using it as a T needs a reason; for a variant T, `pcase` with a `'nil` clause first makes later variables T |
| `(function (A...) R)` | functions | called with `funcall`; in a theorem R can be `prop` |
| `prop`, `expr` | | in theorems only |

Where Elisp would signal an error, tel asks for a side condition and tries to
prove it: a divisor that is not zero, `(car xs)` of a list that is not empty,
an index in range, a `:requires`. If it cannot, the error says which one, at
its form; add what makes it true, often a test in the code or a `:requires`.
`(/ -7 2)` is -3, as in Elisp. `(car (last xs))`, `(or (car xs) 0)` and
`(if xs ...)` mean what they mean in Lisp.

## Proofs

`:by` takes one tactic, `(omega)`, or a list, `((intro h) (omega))`; several
tactics may also follow `:by` directly, `:by (intro h) (omega)`. Names are
Lisp names; a name that is not known is an error at its position, before Lean
runs.

| Tactic | Meaning |
|---|---|
| `(intro h ...)` | Name hypotheses; a variable of the statement keeps its type |
| `(induction x CASE...)`, `(cases x CASE...)` | A case is `(nil T...)` or `((cons x xs ih) T...)`, by constructor |
| `(fun-induction (f x) [CASE...])` | Follow the recursion of `f`; a case names what Lean gives it, in order |
| `(mutual-induction f)` | For functions that call each other |
| `(by-cases h P (t T...) (nil T...))` | Whether P holds |
| `(if-true h)`, `(if-false h)` | Rewrite an `if` with its condition or negation |
| `(inject h [with e ...])`, `(change PROP)` | As in Lean |
| `(have h P :by PROOF)`, `(have h :from FACT)` | An intermediate fact |
| `(have (h (x T)...) P :by PROOF)` | A local theorem with parameters; the proof starts with `x` already in scope |
| `(let ((x TERM)...) TACTIC...)`, `(abbrev x TERM)` | Pure proof-local value abbreviations, translated to Lean `let` |
| `(loop-induction (f a ...) :invariant (lambda (p ...) P) CASE...)` | Prove `P` by `fun-induction` and apply it at the actual arguments `a`, keeping literals like `0` and `nil` |
| `(obtain (x (h k)) :from FACT)` | Take a fact apart; the older `(obtain PATTERN FACT)` also works |
| `(split (h T...) ...)`, `(unfold f :at h)`, `(generalize TERM x :as e)` | |
| `(simp FACT...)`, `(simp-only FACT... :at h)`, `(rw FACT... :at h)`, `(simpa ... :using FACT)`, `(simp-all)` | Rewrite; `(<- FACT)` goes backwards |
| `(norm FACT...)`, `(no-unfold NAME...)`, `(rw FACT... :after TACTIC...)` | Normalize with only these facts, simplify without unfolding names, or run tactics before rewriting |
| `(literal-length "abc")` | `String.length "abc"` as a term; the equation `String.length "abc" = 3` as a fact |
| `(grind FACT...)`, `(omega)`, `(decide)` | Automation; `decide` computes, also recursive functions |
| `(exact FACT)`, `(apply FACT)`, `(exists TERM)`, `(constructor)`, `(left)` | |
| `(goal T...)`, `(all-goals T...)` | One goal, or each |
| `(hole)` | Show the goal here; the theorem stays incomplete |

`(implies P... Q)` and `(implies P... :then Q)` are both accepted; a rule
of a relation ends with the conclusion. With two premises or more, marking
it with `:then` is recommended: `(implies P1 P2 :then Q)`.

A fact is a theorem or hypothesis, `(my-lemma n h)`, a call `(f nil)`, which
stands for the definition of `f` there, or one of these names:

| Name | Brings |
|---|---|
| a declared function, `my-sum` | its definition |
| `tel-nodup-p`, `tel-sorted-p`, `tel-permutation-p`, `tel-prefix-p`, `tel-suffix-p`, `tel-subsequence-p` | what is known of these list properties |
| `divides`, `cl-gcd` | divisibility, Euclid's lemma, gcd |
| `*`, `/`, `%`, `mod` | bounds on products, quotients, remainders; `mod` of an int is in [0, n) for n > 0 |

Which tactic: `(omega)` for linear arithmetic, also with Lisp's `/` and `%`;
`(grind ...)` for most of the rest, given the facts it needs; `(simp f)` to
unfold a function that is not recursive; `(rw (f x))` to unfold one call of a
recursive one. Give `grind` only the facts that a step needs: too many, and it
gets lost in what they imply, which looks like a failure with a long list of
hypotheses.

## Habits to drop

| Lean | tel |
|---|---|
| `theorem t (n : Nat) : P := by omega` | `(tel-theorem t ((n nat)) :prop P :by (omega))` |
| `simp [f, g]`, `rw [← h] at k` | `(simp f g)`, `(rw (<- h) :at k)`; no brackets |
| `intro n h; omega` | `((intro n h) (omega))`, one tactic per list |
| `x = y`, `x ≠ y` on lists | `(equal x y)`; `=` is for numbers |
| `p ∧ q`, `p → q`, `∀ x, p`, `∃ x, p` | `(and p q)`, `(implies p q)` or `(implies p :then q)`, `(forall ((x nat)) p)` or `(∀ ((x nat)) p)`, `(exists ((x nat)) p)` or `(∃ ((x nat)) p)` |
| `a ∣ b`, `Nat.gcd a b` | `(divides a b)`, `(cl-gcd a b)` |
| `my_sum.eq_def`, `my_sum` | `(my-sum x)`, `my-sum`: Lisp names |
| `sorry` | leave out `:by`, or `(hole)` |

| Elisp | tel |
|---|---|
| a function with side effects, buffers, `setq` of globals | not translated: state the pure part in a function of its own |
| `setq`, `push`, `dolist`, `dotimes`, `while` on local variables | fine: `F/dolist-VAR`, `F/dotimes-VAR`, `F/while`; types in `:locals` |
| `cl-loop` | `dolist`, `named-let` declared in `:loops`, or recursion |
| `(cl-gcd ...)` in code | needs `(require 'cl-lib)` in the file, which tel does not check |

## What a pass means

- Lean's kernel checked every proof, again in a fresh environment, and the
  axioms are Lean's standard three. `sorry` and `native_decide` are refused.
- The statement is the one in the file, translated by tel. Read it in the
  output of `bin/tel emit` if a translation surprises you.
- The theorem is about the Lean translation of the function. That it means
  the Elisp is evidence from `bin/tel diff-test`, not a proof.
- Nothing is said about inputs on which Emacs runs out of depth.

## Where to read more

| For | Read |
|---|---|
| An error you do not understand | [references/errors.md](references/errors.md) |
| Every form and tactic | `README.md` |
| Examples that check | `examples/`: `sum.el`, `if-not.el`, `liouville.el` |
| What a form becomes in Lean | `bin/tel emit FILE.el` |
