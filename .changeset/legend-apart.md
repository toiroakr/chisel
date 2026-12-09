---
"@toiroakr/chisel": patch
---

A state diagram's legend can be drawn as a separate image: `legend: "only"` (or `chisel diagram --legend only`) makes the text the legend alone, as a flowchart whose rows line up as samples and meanings, and `chisel diagram --legend-out <file>` writes it beside the figure; `--legend-text <json file>` words it. The skill `chisel-explain` now says how to make the output readable for the person and in their language (edit a copy, keep the raw output, compare the arrows, look at the images), and ships `mermaid.json` (also exported as `diagramStyle`) and a Japanese `legend.ja.json`.
