---
"@toiroakr/chisel": patch
---

`proveMachine` (both backends) now proves a machine that carries an `instant()`, `time()` or `jsDate()` field, which answered `undetermined` (`Inductive proof does not support instant schema`, `Lean has no translation of a constructed instant`). The value is one whole number held to its range, so invariants that compare two of them and `plus`/`minus` of an instant by hours to milliseconds are read; `date()`, `datetime()` (their calendar would be lost), `between` and moves with no fixed length stay `undetermined`, naming the kind. Machines proved before answer as before.
