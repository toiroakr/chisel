---
"@toiroakr/chisel": minor
---

`chisel diagram` (kind `state`) now writes Graphviz DOT by default. A command that leaves a box where it is is one loop arrow on that box, all of a box's such commands in one arrow with a line each, instead of a yellow note box. The Mermaid state diagram is `--format mermaid` (`format: "mermaid"` in `diagramMachine`), and the legend gains a `loop` wording key. Pass `--format mermaid` to keep the previous output. A box is coloured by what the model says of it: blue where the machine starts, grey for a state it passes through, green for an end no command leaves, red for a box that breaks a law, a dashed outline for a box also reached when a write fails; the legend gains `initial` and `terminal` wording keys and a row for each colour the figure uses, and the fonts are monospaced, a list from IBM Plex Mono through JetBrains Mono, SF Mono and Menlo to the generic monospace.
