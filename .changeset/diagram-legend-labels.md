---
"@toiroakr/chisel": patch
---

`chisel diagram` (state diagrams) now draws a legend that explains only what the diagram contains (plain, dashed and red boxes, a loop arrow, and what the values in a box are), writes a box as its values alone instead of `field=value`, and uses an enum's `labels` for a value and a field's `describe` text in the legend. Pass `legend: false` to `diagramMachine` to leave the legend out.
