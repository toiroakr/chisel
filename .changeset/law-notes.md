---
"@toiroakr/chisel": patch
---

`invariant`, `transition` and `reach` take an optional `{ authority, limits }` (the decision that established the law, and what it does not claim). A broken law's counterexample, and a `reach` goal's entry, carry both from `checkMachine`, `simulateMachine` and `explore`; `chisel model-check` prints them under the counterexample and `--json` includes them. A law declared without them reports exactly as before.
