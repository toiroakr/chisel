---
"@toiroakr/chisel": patch
---

`chisel diagram` writes a guard after a command when two arrows leave one box with the same command, naming the fields of the whole state and command (including those the view hides) that decide between them, e.g. `advance [hasScript = true]`. A guard is left off where the state does not decide between the arrows, and one longer than 120 characters is cut to its shortest case and `or N more`; the legend explains the brackets.
