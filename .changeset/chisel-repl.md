---
"@toiroakr/chisel": patch
---

`chisel repl <file>` keeps the current state of a machine in a session and reads `init`, `step <command>`, `back`, `state`, `commands`, `invariants` and `reach <goal>` from standard input, printing the states `chisel run-machine` prints. It is CLI code only: the library entries and their bundles are unchanged.
