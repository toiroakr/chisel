---
"@toiroakr/chisel": patch
---

`proveMachine` (and `chisel prove-machine`) now reads a state or command field that is an array of objects, instead of answering `undetermined` with `Inductive proof cannot quantify an array of object`. The elements are quantified over the set of their records (`Seq([n: Int, tag: {"a", "b"}])`; a sum is a union of such sets, a nested object or array is written the same way). An element object with a field that may be left out, or a field name that is not an identifier, still answers `undetermined`, now with a reason that says so.
