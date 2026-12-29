---
"@toiroakr/chisel": minor
---

Remove the native Z3 (SMT) proof backend. `proveMachine` no longer takes `backend: "smt"` or `z3`, `chisel prove-machine` no longer takes `--backend smt` or `--z3`, and `CHISEL_Z3` and `CHISEL_Z3_CACHE` are ignored. Proofs use Manyan for small finite domains and Lean for open ones. Exact `int64` division, reading an array element by index, a `map` over an array of objects and an always-false precondition can no longer be proved over an unbounded domain; those results are `undetermined`.
