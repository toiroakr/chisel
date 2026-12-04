---
"@toiroakr/chisel": patch
---

`chisel model-check --engine tla --out-itf <file>` writes the TLC counterexample as an ITF trace instead of refusing the flag. The commands of the trace are replayed through the native evaluator to get typed states (`itfTraceOfTla`, from `@toiroakr/chisel/verification`); a trace the replay does not reproduce is reported and nothing is written. The chisel engine's `--out-itf` is unchanged.
