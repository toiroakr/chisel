---
"@toiroakr/chisel": patch
---

`chisel docs <file>` writes Markdown for each machine specification in a file: the state fields with their type and allowed values, the initial states, each command with its fields and precondition, and the invariants, transitions, goals, liveness properties, terminal condition and fairness by name with their conditions and notes. It reads only what the declarations already hold and is a CLI command, imported by no library entry.
