---
"@toiroakr/chisel": patch
---

Add `chisel diagram --kind table` and `decisionTable` in `@toiroakr/chisel/verification`: a Markdown decision table with one row per way of each case of the input (the condition that selects it, its result, and whether an example row takes it). A case the implementation does not write, a `todo` and a case decided by code that is not a `model()` are rows of their own, so an input no rule covers shows. Update the `chisel-explain` skill to use it.
