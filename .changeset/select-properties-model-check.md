---
"@toiroakr/chisel": patch
---

`chisel model-check` takes `--only <name>` (repeatable) and `--except <name>` (repeatable, not together with `--only`) to check just some of a machine's invariants and transitions, or all but some, with either engine. A name no selected machine declares exits 2 and lists the known names, and a machine that holds none of the `--only` names is left out of the report.
