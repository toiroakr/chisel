---
"@toiroakr/chisel": patch
---

`checkMachine` no longer falls back to its general comparison for a state holding a `Rational`: about two to four times faster on a machine whose state keeps a list of amounts.
