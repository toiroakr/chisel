---
"@toiroakr/chisel": patch
---

`chisel equivalent <file> --left <export> --right <export>` compares two exported implementations case by case with `proveEquivalent` and exits 1 unless every case is proved by Lean (`--lean`, `--timeout`, `--lean-timeout`, `--candidates`, `--json`), and refuses two implementations of different behaviors; Lean stays an optional external tool. `proveEquivalent` also takes models that answer an object or an array such as `{ result, effects: [] }`, proving it part by part and refusing answers of different shapes.
