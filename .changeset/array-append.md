---
"@toiroakr/chisel": patch
---

Add `append(list, item)` to model expressions: it answers the array with one element added at the end, so a machine whose state holds a list can record a new element. The TLA+ translation writes it as `Append`.
