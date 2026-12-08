---
"@toiroakr/chisel": patch
---

`chisel check` and `chisel diagram --kind examples` now use a bare exported `c.examples(...)` as the examples of its behavior when no specification names that behavior, instead of pairing the behavior with an empty example set.
