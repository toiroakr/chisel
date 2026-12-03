---
"@toiroakr/chisel": patch
---

`proveMachine` takes a state with `c.record(...)` fields and proves a transition that pairs the entries of a record by their key (`each: "items"`). A record with no entry is written as the empty function, and `each` with `by` over a record is refused, since the translator pairs a record by key and `refusedBy` would pair by that field.
