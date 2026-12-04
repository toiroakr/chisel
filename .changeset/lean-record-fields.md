---
"@toiroakr/chisel": patch
---

The Lean backend of `proveMachine` reads a state with a record field (`stock: record(int().min(0))`): the record is the list of its entries, `hasKey` and `length` are read, and a record written out in an update or chosen between is its entries. A guarded decrement is `proved`, the unguarded one `broken` with the trace of `checkMachine`. `checkMachine` also reads a relation (`hasKey`, `startsWith`, …) written as an invariant or a transition, which it refused before.
