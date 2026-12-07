---
"@toiroakr/chisel": patch
---

`proveMachine` with the default tla backend no longer answers `Invalid string length` for every obligation when an invariant is not inductive. It first looks for a state that keeps the invariants and a command that breaks one, and returns it as `induction` (as the Lean backend does) with a reason naming the invariant, instead of asking the prover for an obligation that has no proof. Where the prover itself runs out, the reason now says so instead of `Invalid string length`.
