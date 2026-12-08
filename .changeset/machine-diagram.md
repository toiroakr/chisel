---
"@toiroakr/chisel": patch
---

Add `diagramMachine` (in `@toiroakr/chisel/verification`) and `chisel diagram`: the reachable states of a machine as a Mermaid state diagram, with the states folded by a `view` (`--view phase` on the command line), commands as arrows labelled with their preconditions, states that break a law styled apart with the shortest run to them, failed and died effects drawn as arrows, and a refusal above the node limit that names the way out.
