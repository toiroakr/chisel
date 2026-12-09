---
"@toiroakr/chisel": patch
---

The legend of a state diagram is now a key: one entry per mark the diagram uses (box, arrow with a command name, `command [field = value]`, `…`, `counterexample N -`, the box that lists commands that stay, dashed box, red box), each drawn as itself with its meaning beside it, and an entry for the arrow whenever the diagram has one. The commands that leave a box as it is are listed in a yellow box joined by a plain arrow instead of a `note`, whose text Mermaid 11 draws outside its box, and the arrows of a counterexample are labelled `counterexample 1 -` because a second colon made Mermaid refuse the diagram. `legendText` gains `arrow`, `cut` and `counterexample`.
