---
"@toiroakr/chisel": minor
---

Breaking: the state diagram (`chisel diagram`, kind `state`; `diagramMachine`) is now Graphviz DOT only, drawn with `dot -Tsvg`. The Mermaid output is removed together with `--format` and the `format` option (`--format` is now an unknown option that the CLI warns about and ignores), and so are the yellow note boxes and the `%% stays` lines; a command that leaves a box where it is is one loop arrow on that box, one command to a line. The comment lines the command writes after the figure (`note:`, `violated:`, a machine's heading, `guard …`) start with `//` instead of `%%`, since `%` starts no comment in DOT. The legend's `loops` wording key is replaced by `loop`, and `initial` and `terminal` keys are added.

A box is coloured by what the model says of it: blue where the machine starts, grey for a state it passes through, green for an end no command leaves, red for a box that breaks a law, and a dashed outline for a box also reached when a write fails. The legend has a row for each colour the figure uses, and the fonts are monospaced, a list from IBM Plex Mono through JetBrains Mono, SF Mono and Menlo to the generic monospace. The decision, data and trace diagrams stay Mermaid.
