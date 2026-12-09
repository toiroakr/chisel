---
"@toiroakr/chisel": patch
---

`chisel diagram --guard-limit` now cuts a long condition at its first connective: it keeps the first field of the shortest condition and writes `and …` where more fields of that condition follow, or `or …` where it is complete and other conditions of the arrow follow. The whole condition stays in the `%% guard` line, and the legend sample is `command [a = b and …]`.
