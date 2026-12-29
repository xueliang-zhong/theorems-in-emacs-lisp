# Core round-trip benchmark

`tel bench` sends every theorem of a library from Lean through the Elisp core
layer and back to Lean's kernel. Reports are in [reports/](reports/).

    bin/tel bench --jobs 4 Init                 # mode A, each theorem alone
    bin/tel bench --mode B Init                 # mode B, rebuild from nothing
    bin/tel bench --sample 100 --jobs 4 Std     # one theorem in 100

## Mathlib

Mathlib has to be built with the Lean version in
[lean/lean-toolchain](../lean/lean-toolchain). In a Mathlib checkout at the
matching tag, with `TEL` as the path of this repository:

    lake exe cache get
    lake env $TEL/bin/tel bench mathlib --jobs 16 --report $TEL/bench/reports/mathlib-mode-a.md
    lake env $TEL/bin/tel bench mathlib --mode B --report $TEL/bench/reports/mathlib-mode-b.md

`--modules Mathlib.Logic` limits the run to part of the library. The built
library needs several gigabytes of disk space, and each job loads it, so a full
run belongs on a large machine.

## What is counted

- Every theorem in the selected modules counts, including those Lean generates.
- Unsafe and partial declarations have no logical content and are left out.
- A theorem that does not come back counts as failed.
- Binder kinds (implicit or explicit), metadata and binder names do not affect
  the comparison; the kernel ignores them too.
- Mode B also compares definitions, inductive types and recursors with the
  originals, since a statement means the same only if they do.
