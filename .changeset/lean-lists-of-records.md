---
"@toiroakr/chisel": patch
---

`proveMachine` with Lean now proves machines whose state holds a list of records with text: `append`, and a `bind`, `map` or `fold` of values that hold text, are translated, and what a fold keeps of its list is proved by induction on the list. A law worked out by an expression (`matchValue`, `bind`, `fold`) is read too, and is refused only where it may throw. An invariant the translation does not read no longer leaves the other obligations open. A field that may be left out is read in an update under a choice that found it there
