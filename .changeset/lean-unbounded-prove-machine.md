---
"@toiroakr/chisel": patch
---

`proveMachine(specification, { backend: "lean" })` and `chisel prove-machine <file> --backend lean` prove a machine's invariants, transition properties and preconditions for every value of its schemas as Lean theorems (opt-in, needs a `lean`; `proved` only on Lean's standard axioms, `undetermined` naming the obligation that did not close, `broken` with the trace the bounded checker finds). No range is cut, and integers are not limited to 32 bits.
