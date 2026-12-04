---
"@toiroakr/chisel": patch
---

`checkMachineTla`, `toTla` and `checkInterleavingsTla` now take a state or command whose fields are all optional. The state with no field is written as the empty function `<<>>` instead of the set `{{}}`, which TLC could not compare with a record, so such a machine is checked and no longer answers `undetermined`. A read of a field the state does not hold still answers `undetermined` with the explanation of an absent field.
