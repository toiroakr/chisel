---
"@toiroakr/chisel": patch
---

`checkInterleavingsTla` (and `chisel model-check --engine tla` for declared interleavings) now takes a machine with an optional command field, as `checkMachineTla` does: it was `undetermined` (`TLA+ translation does not support optional command fields`) and is now `held` or `broken`. It also compares its translation of the machine's step with the TypeScript evaluation, like `checkMachineTla`: a translation that disagrees is `mismatch` (with `validation` and `mismatches` in the report), one that could not be compared is `undetermined`, and it takes the same `validationLimit` and `validate` options. Machines whose commands cannot be enumerated within `domainLimit` are checked as before, without the comparison.
