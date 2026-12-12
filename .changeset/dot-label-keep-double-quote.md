---
"@toiroakr/chisel": patch
---

A double quote in the DOT output of `chisel diagram` is kept as `\"` in an arrow's label, a box's label and the legend, instead of being turned into a single quote, so a label reads the same as the `// guard` line of its arrow (`$.state.phase == "issued"`, not `'issued'`).
