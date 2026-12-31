# Theorems in Emacs Lisp

Write Lean 4 proofs in Emacs Lisp, right next to your code, and check them
with one command. The tool is `tel`, and TEL is the project's abbreviation.

## Requirements

- Emacs 29.1 or later
- The Lean toolchain pinned in [lean/lean-toolchain](lean/lean-toolchain),
  most easily through [elan](https://github.com/leanprover/elan)

## Use

```elisp
(require 'tel)

(tel-theorem pred-succ ((n nat))
  :prop (implies (> n 0) (= (+ (- n 1) 1) n))
  :by ((intro h)
       (omega)))
```

    bin/tel check FILE.el          # prove everything, or say what is missing
    bin/tel check --json FILE.el   # the same for programs
    bin/tel obligations FILE.el    # list every proof obligation, without Lean
    bin/tel emit FILE.el           # show the generated Lean
    bin/tel diff-test FILE.el      # compare Emacs and Lean on random inputs
    bin/tel mutate FILE.el         # break the code on purpose; list what no theorem notices

    bin/tel check --statements-from REV FILE.el
    bin/tel check --lean-escapes FILE.el   # count raw Lean uses per file

The last form also lists every statement that differs from the Git revision
REV, so that a person can see when a theorem was changed instead of proved.

`bin/tel obligations` reads the translation IR without running Lean. It
pretty-prints every explicit theorem (saying whether `:by` is present), every
side condition that tel emits for a theorem statement, every implicit side
condition or termination condition from a `tel-declare` that no `tel-theorem`
states, and every top-level `defun` that has no `tel-declare` yet, each with
its source location. Each side or termination condition says whether it is
handled by the automatic tactic or supported by `:using` theorems or other
facts; `--json` gives the same list as data, which is useful when handing the
open obligations to another person or agent.

`tel-declare` gives a `defun` its types, so that theorems can mention it; see
[examples/sum.el](examples/sum.el). Where the translation is only faithful
under a condition, `tel` proves the condition or reports an error: `(- n 1)` on
`nat` must not go below zero, a divisor must not be zero, and `(car xs)` needs a
non-empty list. A precondition goes in `:requires`, and callers must meet it.

### Emacs 30 function types (optional)

TEL's own files and examples use only `tel-declare`.  If a `defun` also
carries Emacs 30's native `(declare (ftype ...))`, `bin/tel check`
compares it with the `tel-declare` of the same function and reports an
error if their argument or return types disagree.  Compatible
refinements are allowed: a narrower input range such as `(integer 1 *)`
for `nat`, a stronger return type such as `(member -1 1)` for `int`,
Emacs's coarse `list` for `(list nat)`, or `symbol` for a variant whose
cases are symbols and `:other`.  `ftype` is optional; `tel-declare` is
the declaration used by proofs and mutation testing.

### Types

| Type | Values |
|---|---|
| `nat`, `int`, `bool`, `string`, `float`, `rat` | Integers, `t` and `nil`, strings of Unicode characters, IEEE 754 binary64 floats (Lean `Float`), exact rational numbers (Lean `Rat`) |
| `(list T)`, `(cons A B)` | Proper lists, pairs |
| `(or null T)` | A T or `nil` |
| `(function (A ...) R)` | A function, called with `funcall`; in a theorem R can be `prop` |
| A name from `:types (a ...)` | Any type without `nil` |
| A name from `tel-type` | See below |

```elisp
(tel-type event (member enable disable tick))      ; one of these symbols

(cl-defstruct spinner mode (count 0))
(tel-type spinner (struct (mode bool) (count nat))) ; a structure of the file

(tel-type tree (or leaf (node tree nat tree)))     ; leaf, or (node L N R)
(tel-type real (lean "ℝ"))                         ; an imported Lean type

(defun size (tr)
  (pcase tr
    ('leaf 0)
    (`(node ,l ,_ ,r) (+ 1 (size l) (size r)))))
```

The last kind is a symbol or a list that starts with one. It is taken apart with
`pcase` and built with a backquote or `list`, and it can contain itself; then
`cases` and `induction` go over its cases. A case `:other` stands for every
other symbol, such as names that the program does not know in advance:

```elisp
(tel-type ty (or nat null (list (or null ty)) :other))
```

`pcase` also takes apart a value of `(or null V)` for such a V. A clause for
`nil` comes first, and a variable in a later clause is then a V, not `nil`:

```elisp
(defun depth (x)
  (pcase x ('nil 0) (`(list ,e) (1+ (depth e))) (_ 1)))
(tel-declare depth ((x (or null ty))) :returns nat)
```

`nil` means what it means in Lisp: `(or x 5)`, `(if x ...)` and `(car xs)` on a
list that may be empty all work on `(or null T)`, and using such a value as a
number needs a reason why it is not `nil`. `pcase` takes constants, variables,
`or`, and backquoted conses.

Functions can be given as `#'name`, as a `lambda`, or as a variable:

```elisp
(defun keep (f xs)
  (cond ((null xs) nil)
        ((funcall f (car xs)) (cons (car xs) (keep f (cdr xs))))
        (t (keep f (cdr xs)))))

(tel-declare keep ((f (function (a) bool)) (xs (list a))) :returns (list a)
  :types (a)
  :termination-by (length xs))
```

Statements also have `implies`, `iff`, `forall`, `exists` and `divides`, and
these properties of lists, which can be used in `:requires` too:

| Property | Meaning |
|---|---|
| `(tel-nodup-p XS)` | No element occurs twice |
| `(tel-sorted-p #'<= XS)` | Each element is `<=` every later one; any relation will do |
| `(tel-permutation-p XS YS)` | The same elements, equally often |
| `(tel-prefix-p XS YS)`, `(tel-suffix-p XS YS)` | XS is how YS begins, or ends |
| `(tel-subsequence-p XS YS)` | XS is YS with some elements left out |

These are real Emacs Lisp functions in `tel.el` too, so after
`(require 'tel)` they can be called directly in Emacs; in TEL statements
they are translated to the corresponding Lean `List` properties.  The
name of a property is also a fact: `(grind tel-sorted-p tel-permutation-p)` lets a
proof use what is known about them. So do the names of operations whose facts are
not linear: `(grind divides)` knows about divisibility and Euclid's lemma,
`(grind cl-gcd)` about the greatest common divisor, `(grind *)` about bounds on
products, `(grind /)` about quotients, `(grind %)` about remainders and
`(grind mod)` about `mod` on integers, which stays between 0 and a positive
divisor; `(omega)` knows that bound too. A function of the same name in the file
takes precedence.

`implies` accepts both `(implies P... Q)` and `(implies P... :then Q)`; in
a rule of a relation, the last form is the conclusion. With two premises or
more, marking it with `:then` is recommended, so that it can be seen:
`(implies P1 P2 :then Q)`.  `∀` and `∃` are accepted as aliases for `forall`
and `exists`.

In statements and proofs, `(the T X)` says which type X has, and
`(lean "List.Disjoint" xs ys)` applies something from Lean to Lisp terms.

Known library functions:

- Lists: `cons` `list` `car` `cdr` `nth` `elt` `nthcdr` `take` `last` `butlast`
  `length` `append` `reverse` `member` `memq` `remove` `remq` `mapcar` `mapcan`
  `seq-mapcat` `seq-filter` `seq-remove` `cl-remove-if` `cl-remove-if-not`
  `seq-find` `cl-find-if` `seq-some` `cl-some` `seq-every-p` `cl-every`
  `seq-reduce` `cl-count-if` `seq-count` `seq-take` `seq-drop` `seq-take-while` `seq-drop-while` `seq-uniq`
  `seq-contains-p` `seq-empty-p` `assoc` `assq` `alist-get` `make-list`
  `number-sequence` `cl-count` (also with `:test #'equal`) `seq-position` `cl-mapcar`, and `apply` of `append`, `concat` or `+`
- Numbers: `+` `-` `*` `/` `%` `mod` `1+` `1-` `abs` `max` `min` `expt` `ash`
  `logand` `logior` `logxor` `cl-gcd`
- Floats: float literals (`1.5`, `-0.0`), `float-pi`, `float`, `isnan`,
  `sin` `cos` `tan` `asin` `acos` `atan` (one or two arguments), `sqrt`
  `exp` `log` (one or two arguments), `ffloor`, `fceiling`. Arithmetic with a
  float converts the other numeric arguments as Emacs does; `max` and `min`
  need all float arguments when a float is used. The numeric `=` on floats is
  IEEE equality (`Float.beq`), while `equal` is propositional equality.
  Floats are approximations, not mathematical reals: `max` mixing floats and
  integers, `number-to-string` on floats, and float `%`, `mod`, `ash`,
  rounding except `ffloor`/`fceiling` are not translated. The transcendental
  and rounding operations are opaque to Lean's kernel, so `decide` can prove
  arithmetic identities and bounds involving float literals and `float-pi`,
  but not identities about `sin` and its companions (they can still be
  stated, used in functions, and checked against Emacs by `tel diff-test`).
- Rationals: `rat` `rat-of-int` `rat-num` `rat-den` `rat-add` `rat-sub`
  `rat-mul` `rat-div` `rat-neg` `rat-inv` `rat-abs` `rat-pow` `rat-lt`
  `rat-le` `rat-gt` `rat-ge` `rat-eq` `rat-ne`. They are exact Lean `Rat`
  values, represented in Emacs by a small record and normalized to a
  positive denominator. `(rat NUM DEN)` constructs a rational; integer
  arguments to the arithmetic and comparison functions are converted to
  rationals, but `+ - * /` stay integer/float operations because Emacs
  has no runtime overloading for rational records. Use `equal` for equality
  of rational expressions, and the boolean functions or `rat-eq` when one
  side is an integer literal. `rat-lt` and friends can also be used directly
  as propositions in statements. Field identities can be proved by `grind`
  after unfolding declared wrappers; concrete `rat` constructors, parts and
  comparisons reduce under `decide`, and concrete field operations can be
  unfolded with `(rw (lean "Rat.add_def"))` (or `mul_def`, `sub_def`,
  `div_def`) before `decide`. The `rat` type is the rational field only;
  there is still no mathematical `real` type, and analysis/trigonometric
  identities over the reals are not formalized.
- Strings: `concat` `length` `substring` (also from the end, with a negative
  number) `aref` `string-to-list` `string-to-char`
  `make-string` `string=` `string<` `string-empty-p` `string-prefix-p`
  `string-suffix-p` `number-to-string` `mapconcat` `string-join`
  `string-search` `string-replace`, `string-trim` `string-trim-left`
  `string-trim-right` with what they take off by default, `split-string`
  without separators or with a literal one, `format` with `%s`, `%d` and
  `%%`, and `propertize`, whose text properties are left out as `equal`
  leaves them out
- Regexps: `string-match`, `string-match-p`, `match-string`,
  `match-beginning`, `match-end`; see below

If a side condition or a recursive call is safe only for a reason tel does not
know, `:using` names earlier theorems that give it:

```elisp
(defun omega* (n) (if (<= n 1) 0 (+ 1 (omega* (/ n (least-factor n))))))
(tel-declare omega* ((n nat)) :returns nat
  :termination-by n
  :using ((least-factor-at-least-two n)))
```

A loop written with `named-let` runs in Emacs without going deeper. Declare it
in `:loops`, with the types of its variables and its own `:termination-by`
and `:requires`. In theorems it is a function of the function's arguments and
the loop's variables, called `FUNCTION/LOOP`:

```elisp
(defun least-factor (n)
  (named-let next ((d 2))
    (cond ((>= d n) n) ((> (* d d) n) n) ((= (% n d) 0) d) (t (next (+ d 1))))))

(tel-declare least-factor ((n nat)) :returns nat
  :loops ((next ((d nat)) nat :requires (> d 0) :termination-by (max 0 (- n d)))))

(tel-theorem twelve () :prop (= (least-factor/next 12 2) 2) :by (decide))
```

Code that keeps its state in local variables works too: `setq`, `push`,
`pop`, `cl-incf` and `cl-decf` of locals and arguments, `dolist`, `dotimes`
and `while`. Before translation, tel writes such a body again with bindings
and recursion, so the code stays as it is. Each loop becomes a function of
its own, `F/dolist-VAR`, `F/dotimes-VAR` or `F/while`, of the arguments and
the variables that it carries. `:locals` gives the types of variables that
start as `nil`; a short `:loops` entry, `(while OPTION...)`, gives a `while`
its `:termination-by` and the `:requires` that holds on each round. A
`dolist` needs neither, since Lean sees it go down the list:

```elisp
(defun chain (from steps)
  (let (found)
    (dolist (step steps (nreverse found))
      (when (equal (car step) from)
        (setq from (cdr step))
        (push from found)))))

(tel-declare chain ((from string) (steps (list (cons string string)))) :returns (list string)
  :locals ((found (list string))))

(tel-theorem chain-short ((from string) (steps (list (cons string string))))
  :prop (<= (length (chain from steps)) (length steps))
  :by ((simp chain) (grind chain-loop)))
```

where `chain-loop` is a theorem about `chain/dolist-step` proved by
`fun-induction`. A generated loop function is an ordinary declared function:
`(rw (chain/dolist-step steps rest from found))` unfolds one call through its
equation, and `(unfold chain/dolist-step)` unfolds it in the goal; neither needs
the Lean name `«...».eq_def`. Some limits:

- `nreverse` is read as `reverse` only where the two cannot be told apart:
  on a local list that this function built with `push` and nothing else
  holds, and that is not read afterwards.
- A form whose value is dropped must be a statement, so that an `(error ...)`
  is never left out.
- A loop after an `if` or `pcase` that sets variables is refused, since each
  branch would need its own copy of the loop.
- `cl-loop`, `setcar`/`setcdr` and hash tables are not supported, nor is a
  loop inside a loop or inside a `lambda`.

A regexp is a literal string, read by a matcher in Lean that does what Emacs's
does, groups and backreferences included, with the standard syntax table and
`case-fold-search` as t unless the function binds it. `string-match` leaves
match data that `match-string`, `match-beginning` and `match-end` read; tel
keeps it as a local of its own, so it checks that a reader follows a
`string-match` of the same variable, with nothing in between that could
change it, such as `split-string`, a function of the file that searches, or
setting that variable. After a failed search Emacs keeps the old match data,
so a reader needs a reason why the search found something:

```elisp
(defun kv (line)
  (when (string-match "\\`\\([a-z]+\\)=\\(.*\\)\\'" line)
    (cons (match-string 1 line) (match-string 2 line))))
(tel-declare kv ((line string)) :returns (or null (cons (or null string) (or null string))))

(tel-theorem kv-example () :prop (equal (kv "key=42") '("key" . "42")) :by (decide))
```

Lean knows that a match lies within the text, and that a regexp that takes
at least one character ends each match after where the search began, so a
`while` that searches again from `match-end` can end by
`(max 0 (- (length text) pos))`. A theorem about a concrete text is proved by
`decide` where no loop with `:termination-by` is in the way.

Functions that call each other are found and translated together; if one has
`:termination-by`, all need it. A theorem about them states one part for
each, in the order of their declarations, and `mutual-induction` proves it:

```elisp
(tel-theorem parity ()
  :prop (and (forall ((n nat)) (iff (ev n) (= (% n 2) 0)))
             (forall ((n nat)) (iff (od n) (= (% n 2) 1))))
  :by ((mutual-induction ev) (all-goals (grind ev od))))
```

A type can contain lists of itself, such as `(tel-type entry (or (tag nat)
(section string (list entry))))`; `equal` on it can then only be used in
statements.

A relation can be defined by rules, like Lean's inductive predicates. It holds
of exactly what the rules give, so a proof can go through them:

```elisp
(tel-relation reach ((n nat))
  (start () (reach 0))
  (move ((n nat) (up bool)) (reach n) (reach (next n up))))

(tel-theorem even ((n nat))
  :prop (implies (reach n) (= (% n 2) 0))
  :by ((intro h)
       (induction h
         (start (rfl))
         ((move n up p ih) (grind next)))))
```

A rule names its variables, then its premises, then its conclusion. A rule is
also a fact: `(move 0 t start)` proves `(reach (next 0 t))`. Relations can take
functions and type parameters, and are used in statements and `:requires`.

### Proofs

`:by` takes one tactic or a list of tactics; several tactics may also follow
`:by` directly, without an extra enclosing list. The names in them are Lisp names:
declared functions, earlier theorems, and whatever the proof has introduced. A
misspelt name is reported at its position before Lean runs.

| Tactic | Meaning |
|---|---|
| `(intro h ...)` | Name hypotheses; `(intro (x nat))` names a variable, and `(intro x)` too if the statement has `(forall ((x nat)) ...)` |
| `(induction n (zero T...) ((succ m ih) T...))` | Induction; add `:generalizing (x ...)` after `n` if needed |
| `(cases x CASE...)` | Case analysis on a variable or hypothesis; `(cases h)` when no case is possible |
| `(cases (f x) :as h CASE...)` | Case analysis on a value; `h` is the equation |
| `(by-cases h PROP (t T...) (nil T...))` | Distinguish whether PROP holds |
| `(have h PROP :by PROOF)`, `(have h :from FACT)`, `(have (h (x T)...) PROP :by PROOF)` | Prove or name an intermediate fact; with parameters, a local theorem usable as `(h ...)` |
| `(obtain (x (h k)) :from FACT)` | Take a fact apart; `(x nat)` gives a name a type. The old form without `:from` is also accepted |
| `(let ((x TERM)...) TACTIC...)`, `(abbrev x TERM)` | Pure proof-local value abbreviations, translated to Lean `let` |
| `(fun-induction (f x) [:args (a ...)] CASE...)`, `(fun-cases (f x) CASE...)` | Follow the recursion or the branches of `f`; a case `((x h ih) T...)` names the arguments that change, the conditions and the induction hypotheses. `:args` adds arguments omitted after the function name |
| `(loop-induction (f a ...) :invariant (lambda (p ...) P) CASE...)` | Prove `P` for every call by `fun-induction`, without generalizing the concrete initial arguments `a`, then apply it at `a`; `P` may imply what is left to prove |
| `(mutual-induction f)` | For functions that call each other; see below |
| `(simp FACT... :at h)`, `(simp-only ... :at h)`, `(rw ... :at h)` | Rewrite; `(<- FACT)` goes from right to left |
| `(norm FACT...)`, `(no-unfold NAME...)` | Normalize with only these facts; simplify without unfolding these names |
| `(rw FACT... :after (norm ...))` | Run the `:after` tactics first, then rewrite |
| `(simpa FACT... :using FACT)`, `(simp-all FACT...)` | Simplify the goal and a fact, or everything |
| `(grind FACT...)` | General automation |
| `(omega)` | Linear arithmetic, Lisp division included |
| `(unfold f ... :at h)` | Replace functions by their definitions |
| `(unfold-calls (f x) (g y) ...)` | Unfold several named recursive calls in one step |
| `(exact FACT)`, `(apply FACT)`, `(exists TERM)` | Use a fact, give a witness |
| `(split (h T...) ...)` | Split an `if`; each case names its condition. `(split)` alone leaves the goals |
| `(if-true h)`, `(if-false h)` | Rewrite an `if` whose condition (or negation) is the fact `h` |
| `(constructor)`, `(left)`, `(right)` | Split the goal |
| `(generalize TERM x :as h)` | Call TERM `x` from now on; `h` says that they are equal |
| `(subst h)`, `(revert h)`, `(inject h)`, `(change PROP)`, `(funext x)`, `(congr)`, `(show PROP)` | As in Lean; `(inject h with e ...)` names the equations |
| `(goal T...)`, `(all-goals T...)` | Work on the first goal, or on every goal |
| `(decide)` | Compute the answer; works for recursive functions too, through the kernel |
| `(rfl)`, `(trivial)`, `(assumption)`, `(contradiction)`, `(exfalso)` | As in Lean |
| `(same-eval)` | Two programs behave alike, see below |
| `(hole)` | Show the goal at this point; the theorem stays incomplete |
| `(lean "...")` | Lean's own tactics |

A fact is a name, a theorem with arguments such as `(my-lemma n h)`,
`(apply-fact List.pairwise_cons.mp h)` (also spelled `use-lean`), `(if-pos h)`
or `(if-neg h)` for `if_pos`/`if_neg`, or `(lean "Nat.add_comm")`. A call such as `(my-total nil)` stands for the definition of
`my-total` at that call; `simp` needs this for recursive functions, which it
would otherwise unfold without end. `:by-lean "..."` gives a whole proof as Lean
text.

### Programs

Theorems can also be about programs. A backquoted form is a program in a small
model of Lisp with state, errors and loops, and `same-eval` says that two
programs always behave alike; [examples/if-not.el](examples/if-not.el) proves a
rewrite rule of a compiler this way. The model is in
[lean/Tel/Lisp.lean](lean/Tel/Lisp.lean).

### External Lean libraries and Mathlib

Imports are declarations at the TEL level, not raw Lean escapes:

```elisp
(tel-import Mathlib)

(tel-type real (lean "ℝ"))
(tel-external real-sin ((x real)) :returns real :lean "Real.sin")
```

`tel-import` accepts one or more module names; they are deduplicated and
placed at the top of the generated Lean file.  `tel-type` with `(lean
"TYPE")` gives a Lean type a TEL name usable in declarations, theorem
binders, lists and pairs.  `tel-external` binds a Lean function to a TEL
name; calls translate to applications of its `:lean` term.  Mathlib
theorems and tactics are available as facts and tactics through the usual
escapes, such as `(lean "Real.sin_zero")` and `(lean "nlinarith")` tactics.
Functions using a Lean-only type or `tel-external` are skipped by `tel
diff-test`, since Emacs has no implementation for them.

TEL itself does not vendor Mathlib.  Build Mathlib in a Lake project whose
Lean toolchain matches `lean/lean-toolchain`, then run TEL under that
project's environment:

```sh
lake env /path/to/theorems-in-emacs-lisp/bin/tel check file.el
```

or put Mathlib's `.lake/build/lib/lean` on `LEAN_PATH`.  TEL prepends its
own Lean build path to an existing `LEAN_PATH`, so both its generated
support modules and Mathlib are found; the verifier receives the same
environment.  Files without `tel-import Mathlib` remain independent of
Mathlib.  [examples/mathlib-pi.el](examples/mathlib-pi.el) uses this bridge
to prove bounds on `Real.pi` and that `Real.pi` is irrational from Mathlib;
[examples/quasi-pi.el](examples/quasi-pi.el) remains a self-contained
rational certificate that checks without Mathlib.  Zu Chongzhi's 355/113 is
treated in [examples/zu-chongzhi-pi.el](examples/zu-chongzhi-pi.el), which
proves the self-contained Farey denominator certificate, and
[examples/mathlib-zu-pi.el](examples/mathlib-zu-pi.el), which proves about
`Real.pi` that 355/113 is the best rational approximation with denominator at
most 113.

In Emacs, `M-x tel-check` does the same through `compile`. The first check
builds a small verifier with `lake`. More examples are in
[examples/](examples/); [liouville.el](examples/liouville.el) shows how far tel gets
with an open problem of number theory.

## Trusted base and limits

`bin/tel check` proves statements about the Lean definitions generated
by TEL, and Lean's kernel checks those proofs.  The translator from
Elisp to Lean is itself an Emacs Lisp program (`tel-read.el`,
`tel-translate.el`, `tel-proof.el`) and is not formally verified;
`bin/tel diff-test` gives randomized evidence that the translation
agrees with Emacs, not a proof of equivalence.  The self-formalization
in `lisp/tel-language.el` currently covers the lexical layer, not the
whole translator.

The runtime model also has explicit boundaries: TEL models unbounded
integers, IEEE binary64 floats (with transcendental operations opaque
to the kernel), pure functions without side effects, and lists with
the documented operations.  It does not model `max-lisp-eval-depth`,
signals outside proved side conditions, or arbitrary Elisp state.
Trusting a proved TEL theorem therefore means trusting the Lean kernel,
the translation code, and the modeled runtime semantics within those
limits.

## Completeness benchmark

`tel bench` sends every theorem of a Lean library through the core layer, an
s-expression form of Lean's kernel terms, and back to the kernel. See
[bench/](bench/) for how to run it, on Mathlib as well, and for the results so
far.

## tel proves itself

tel's own code holds theorems about itself, checked by tel as part of
`make test`:

| Where | What is proved |
|---|---|
| [lisp/tel-check.el](lisp/tel-check.el) | A theorem is accepted only if every axiom that it rests on is one of Lean's standard three; a proof with `sorry` is never accepted; the verifier's own word is never overruled |
| [lisp/tel-mutate.el](lisp/tel-mutate.el) | `tel mutate --max N` makes at most N changes of a function, each taken from the list of all |
| [lisp/tel-type.el](lisp/tel-type.el) | Types are values of the type `tel-ty`. Joining two types has an unknown type as its unit, gives a type back when joined with itself, keeps types known, and a join with an option type is one; `tel--known-types` is `cl-every` of `tel--known-type` |

`make self` checks them alone, and `bin/tel mutate lisp/tel-check.el` shows
that a change to the code is caught.  Every module of `lisp/` except the form
macros in `tel.el` carries `tel-theorem`s; `test/tel-self-test.el` keeps it so.

## Are the theorems strong enough?

A theorem can hold of the function as written and of many wrong ones too.
`tel mutate` changes each declared function in one small way at a time, such
as `<` for `<=`, a constant, an argument for another of its type, or the
branches of an `if`, and checks the file again. It reports each change that
every theorem survives:

    examples/sum.el:49:21: warning: my-ratio: every theorem still holds with - changed to +

Such a change is either a behaviour that no theorem pins down, or a change
that leaves the function as it was; only a person can tell which. Each change
is a whole check, so `--jobs N` runs several at once, `--max N` limits the
changes of each function, and `--only F` takes one function.

## For agents

[AGENTS.md](AGENTS.md) points agents to [skills/tel/SKILL.md](skills/tel/SKILL.md),
which explains how to write, check and fix tel, and to its
[list of messages](skills/tel/references/errors.md).

## Development

    make -j4 test
    make lint

`make -j4 test` runs the Emacs test suite and `make self`, which checks tel's
own theorems with tel.
