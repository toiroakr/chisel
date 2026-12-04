---
"@toiroakr/chisel": patch
---

The Lean backend of `proveMachine` reads a command whose `update` writes `effects` (an invariant, a transition or a `requires` is a theorem over the state after every effect succeeds, after each failing effect and, with `crashes`, after each effect) and a transition over the records of a field (`each`, as three obligations: distinct keys initially, a step keeps them, and the pairs of records with one key satisfy the condition). What it still does not read is refused naming the construct.
