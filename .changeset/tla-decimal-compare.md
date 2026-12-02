---
"@toiroakr/chisel": patch
---

The TLA+ translation takes decimals in comparisons: a `decimal(scale)` state or command field is written as the integer count of units of its last digit, and a comparison is written in units of the finest scale on its two sides. Lean proves that this comparison agrees with the exact decimal comparison (`dec_cmp_agree`), and translation validation checks the encoding of each state.
