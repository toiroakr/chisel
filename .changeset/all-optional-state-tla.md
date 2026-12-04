---
"@toiroakr/chisel": patch
---

`checkMachineTla`, `toTla` and `checkInterleavingsTla` now take a state whose fields are all optional, and `checkMachineTla` and `toTla` a command whose fields are all optional (`checkInterleavingsTla` still refuses an optional command field). The state with no field is written as the empty function `<<>>` instead of the set `{{}}`, which TLC could not compare with a record, so such a machine is checked and no longer answers `undetermined`. A comparison of such an object (or of a record) with an array still answers `undetermined`, since `<<>>` is also the empty array; a read of a field the state does not hold still answers `undetermined` with the explanation of an absent field.
