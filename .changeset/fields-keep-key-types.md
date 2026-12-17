---
"@toiroakr/chisel": patch
---

`c.fields(keys, schema)` takes the names and one schema they share and keeps the names in the type (`Record<"A" | "B", T>`), so a state with one entry per name is read as typed terms (`state.tables.A.here`) and `c.Infer` gives the state of a trace without a hand-written interface or casts. The form that takes a shape of different schemas is unchanged.
