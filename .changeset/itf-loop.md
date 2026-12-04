---
"@toiroakr/chisel": patch
---

`chisel model-check --out-itf` now writes the counterexample of a liveness property: `toItf` writes the lasso's loop as ITF's `loop` (the state it returns to, `counterexample.loopState`), and `fromItf` reads it back. A finite counterexample is written as before.
