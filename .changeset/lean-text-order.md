---
"@toiroakr/chisel": patch
---

The Lean backend (`proveMachine` with `backend: "lean"`, plus `proveEquivalent` and `proveProperty`) now reads `<`, `<=`, `>` and `>=` on `string` and `enum` values: chisel orders NFC code points and so does Lean's `String` order, as a recorded `lean` run over astral characters, combining marks and prefixes shows. An invariant `a < b` on two string fields is `proved`, or `broken` with a trace. The order of a `rawString` is still refused with the reason, and a `relation` property over text is still refused.
