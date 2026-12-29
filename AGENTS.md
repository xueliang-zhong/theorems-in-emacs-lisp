# Working with this repository

tel proves things about Emacs Lisp functions with Lean 4. Its theorems are
written in Lisp, next to the code, and are neither Lean nor ordinary Elisp, so
read the skill before you write any.

| To write | Read |
|---|---|
| `tel-declare`, `tel-theorem` and other tel forms in `.el` files | [skills/tel/SKILL.md](skills/tel/SKILL.md) |
| tel itself, in `lisp/` and `lean/` | `README.md` |

Check with `bin/tel check FILE.el`; it needs Emacs and the Lean toolchain in
`lean/lean-toolchain`. Run the tests with `make -j4 test`, which takes about
two minutes, and `make lint`.
