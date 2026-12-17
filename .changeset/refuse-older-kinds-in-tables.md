---
"@toiroakr/chisel": patch
---

`wayTable` and `diagramFlow` now refuse an implementation built by an older version (a case whose kind is `"rules"` or `"decision"`) with a `SpecificationError`, as `perform`, `check` and `generate` already do, instead of drawing it as a hand-written callback.
