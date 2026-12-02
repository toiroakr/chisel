---
"@toiroakr/chisel": patch
---

The TLA+ module of a machine with effects now checks the whole plan of every command it takes, as TypeScript reads it: every state an effect leaves, every state it leaves on failure and every command it emits must be in the domain. Before, only the outcome TLC chose was checked, so a state the first of two effects leaves (when the second declares its own failure state) could be outside the domain without TLC noticing, while TypeScript refuses the plan. `checkMachineTla` reports it as broken.
