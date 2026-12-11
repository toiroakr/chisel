---
"@toiroakr/chisel": minor
---

`chisel diagram` (kind `state`) now writes Graphviz DOT by default. A command that leaves a box where it is is one loop arrow on that box, all of a box's such commands in one arrow with a line each, instead of a yellow note box. The Mermaid state diagram is `--format mermaid` (`format: "mermaid"` in `diagramMachine`), and the legend gains a `loop` wording key. Pass `--format mermaid` to keep the previous output.
