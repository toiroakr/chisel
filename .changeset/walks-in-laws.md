---
"@toiroakr/chisel": patch
---

`checkMachine` reads an invariant or a goal that walks a list (`map`, `fold`) once into a program, as it reads the update, and no longer parses a value again where its type shows the schema would answer it as it is. It also no longer answers `held` for a machine whose update binds a field of a sum's case while the state is another case: that run fails, as `runMachine` says.
