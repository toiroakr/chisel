---
"@toiroakr/chisel": patch
---

`verify`, `explore` and `chisel equivalent` now refuse an implementation built by an older version (a case whose kind is `"rules"` or `"decision"`) with a `SpecificationError`, as every other entry that takes an implementation already does. Before, `verify` answered `undetermined` with the misleading reason "Use model() to make all constructions and decisions inspectable", `explore` reported the operation as one it could not run, and `chisel equivalent` said a case was not proved.
