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

### Emacs 30 function types

The functions in `examples/` also carry Emacs 30's native `ftype`
declarations, beside their `tel-declare`s:

```elisp
(defun power-of-two (n)
  (declare (ftype (function (natnum) (integer 1 *))))
  ...)
```

Emacs uses these declarations for `C-h f` and native compilation.  They
can state ranges such as `(integer 1 *)` and `(integer 0 180)`
(`natnum` is short for `(integer 0 *)`), return
sets such as `(member -1 1)`, and non-zero arguments such as
`(and integer (not (member 0)))`.

`bin/tel check` compares an inline `ftype` with the `tel-declare` of the
same function and reports an error if their argument or return types
disagree.  Compatible refinements are allowed: a narrower input range
such as `(integer 1 *)` for `nat`, a stronger return type such as
`(member -1 1)` for `int`, Emacs's coarse `list` for `(list nat)`, or
`symbol` for a variant whose cases are symbols and `:other`.
The `ftype` checks the interface; proofs and mutation testing still use
`tel-declare` and `tel-theorem`.  Every function with a `tel-declare` in
`lisp/` also carries a matching `ftype`; `ftype` remains optional for
other functions.

### Types

| Type | Values |
|---|---|
| `nat`, `int`, `bool`, `string` | Numbers, `t` and `nil`, strings of Unicode characters |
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
(tel-declare depth ((x (or null ty))) nat)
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

(tel-declare keep ((f (function (a) bool)) (xs (list a))) (list a)
  :types (a)
  :termination-by (length xs))
```

Statements also have `implies`, `iff`, `forall`, `exists` and `divides`, and
these properties of lists, which can be used in `:requires` too:

| Property | Meaning |
|---|---|
| `(distinct-p XS)` | No element occurs twice |
| `(sorted-p #'<= XS)` | Each element is `<=` every later one; any relation will do |
| `(permutation-p XS YS)` | The same elements, equally often |
| `(prefix-p XS YS)`, `(suffix-p XS YS)` | XS is how YS begins, or ends |
| `(subsequence-p XS YS)` | XS is YS with some elements left out |

The name of a property is also a fact: `(grind sorted-p permutation-p)` lets a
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
(tel-declare omega* ((n nat)) nat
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

(tel-declare least-factor ((n nat)) nat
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

(tel-declare chain ((from string) (steps (list (cons string string)))) (list string)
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
(tel-declare kv ((line string)) (or null (cons (or null string) (or null string))))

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

`:by` takes one tactic or a list of tactics. The names in them are Lisp names:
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
| `(obtain (x (h k)) FACT)` | Take a fact apart; `(x nat)` gives a name a type |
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

In Emacs, `M-x tel-check` does the same through `compile`. The first check
builds a small verifier with `lake`. More examples are in
[examples/](examples/); [liouville.el](examples/liouville.el) shows how far tel gets
with an open problem of number theory.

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
