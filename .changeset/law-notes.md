---
"@toiroakr/chisel": patch
---

`invariant`, `transition` and `reach` take an optional `{ authority, limits }` (the decision that established the law, and what it does not claim). A broken law's counterexample carries both from `checkMachine`, `simulateMachine` and `explore`, and a `reach` goal's entry in `checkMachine`'s `reached` does too; `chisel model-check` prints them under the counterexample and `--json` includes them. A law declared without them reports exactly as before.
