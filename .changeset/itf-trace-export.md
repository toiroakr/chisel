---
"@toiroakr/chisel": patch
---

`toItf(trace, { vars?, source?, description? })` writes a `checkMachine` counterexample (or an interleaving one) as an Informal Systems Trace Format document (`#meta.format` is `ITF`, one more state than the trace has steps, integers as `{"#bigint": "…"}`), `fromItf` reads one back, and `chisel model-check --out-itf <file>` writes each counterexample of the chisel engine. A value ITF has no tag for (a decimal, a non-integer number, null, a temporal value) throws instead of being written as something close. Both are exported from `@toiroakr/chisel/verification`.
