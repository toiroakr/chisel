---
"@toiroakr/chisel": patch
---

`checkInterleavingsTla` and `interleavingsToTla` now accept a state with fields that may be left out, instead of reporting `undetermined`. A write that leaves such a field out removes it, one that leaves it in adds it to a state that does not hold it, and a declared `writes` may name it whether or not the state holds it now, as `checkInterleavings` does. An optional field of the command is still refused, and a state schema whose fields are all optional stays `undetermined`, since TLC cannot compare the empty record with a record that has a field.
