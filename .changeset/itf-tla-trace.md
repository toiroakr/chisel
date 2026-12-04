---
"@toiroakr/chisel": patch
---

`chisel model-check --engine tla --out-itf <file>` writes the TLC counterexample as an ITF trace instead of refusing the flag. The commands of the trace are replayed through the native evaluator to get typed states (`itfTraceOfTla`, from `@toiroakr/chisel/verification`); a trace the replay does not reproduce is reported and nothing is written. Object states carry `mbt::actionTaken` / `mbt::nondetPicks`, and a trace whose commands cannot be named that way is refused. A machine with effects or an interleavings check is still refused with a message, since TLC does not name the outcome of an effect and the TLA+ report holds no trace for an interleavings check. The chisel engine's `--out-itf` is unchanged.
