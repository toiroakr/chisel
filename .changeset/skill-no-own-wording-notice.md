---
"@toiroakr/chisel": patch
---

The `chisel-explain` skill no longer tells the agent to label its plain-language sentences as its own ("in my words", "say which wording is yours"), and no longer has it translate or reword the figure: the figure and its legend are drawn as chisel prints them, in the language of the specification's own `describe` and `labels` texts (AI-translated arrow labels were found overlapping or ambiguous). A state diagram is drawn with `dot -Tsvg` (the skill explains the amber loop arrow that lists the commands leaving a box as it is), and `mmdc` is kept for the decision, data and sequence diagrams. The per-arrow summaries stay beside the figure, cover all alternatives with their count and use only the specification's terms.
