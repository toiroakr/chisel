---
"@toiroakr/chisel": minor
---

Add an opt-in native Z3 backend for symbolic induction with `proveMachine(spec, { backend: "smt" })` and `chisel prove-machine --backend smt`. Prove the supported scalar and nested-object fragment over the full signed-64-bit and safe-integer domains, including state contracts, invariant preservation and emitted commands. Configure the executable with `z3`, `--z3`, or `CHISEL_Z3`. Unsupported constructs, missing solvers, timeout, SAT and unknown return undetermined. Default Manyan/Lean selection and package dependencies are unchanged.
