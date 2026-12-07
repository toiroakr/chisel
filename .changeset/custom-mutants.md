---
"@toiroakr/chisel": patch
---

Write the mutants of a machine by hand and accept the gaps of the automatic ones. `mutationSite(name, template, context?)` names a place in a machine (an expression, a record, a rule, in `update` or in the `where` and `derive` of `initialFrom`) without changing it, and `checkMachine(specification, { mutants: { name: { site: replacement } } })` replaces the named places and reports each mutant as killed, a gap, equivalent or undetermined, ahead of the automatic changes when `mutate` is also given. `checkMachine(specification, { mutate: true, accepted })` (`chisel model-check --mutate --accepted <file>`) records a reason for a gap that is fine as it is, keeps it reported as a gap with `accepted` set, and no longer fails the run for it.
