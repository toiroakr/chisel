---
"@toiroakr/chisel": patch
---

`proveMachine(spec, { backend: "lean" })` now attaches `induction` to an `undetermined` result whose invariant obligation stayed open: a state that satisfies every invariant, a command, and the state it ends in that breaks the invariant, found by the bounded checker (`reached: false` when no explored run reaches the state, `"unknown"` when the search was cut off or skipped). `chisel prove-machine` prints it. The answer is never turned into `proved` or `broken` by it; the invariant may need strengthening.
