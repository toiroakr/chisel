---
"@toiroakr/chisel": patch
---

`checkInterleavingsTla` and `interleavingsToTla` now accept a state with fields that may be left out, instead of reporting `undetermined`. A write is read against the state the copy last saw: a field the effect changes is removed where it leaves the field out and added where it leaves it in, a field it does not change keeps the value the shared state holds now (so a field another copy added or removed in between is kept), and a declared `writes` may name a field whether or not the state holds it now, as `checkInterleavings` does. An optional field of the command is still refused, and a state schema whose fields are all optional stays `undetermined`, since TLC cannot compare the empty record with a record that has a field.
