---
"@toiroakr/chisel": patch
---

`replayMachine` now answers `undetermined`, with the reason `checkMachine` gives, when `initialFrom` holds more candidate starts than `domainLimit`, instead of throwing a `SpecificationError`.
