---
"@toiroakr/chisel": patch
---

`wayTable`, `diagramFlow` and `verify` now refuse an implementation built by an older version (a case whose kind is `"rules"` or `"decision"`) with a `SpecificationError`, as `perform`, `check` and `generate` already do. Before, the first two drew it as a hand-written callback, and `verify` answered `undetermined` with the misleading reason "Use model() to make all constructions and decisions inspectable".
