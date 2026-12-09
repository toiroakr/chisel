---
"@toiroakr/chisel": patch
---

`chisel diagram --guard-limit` now keeps on a cut condition the field that takes the fewest values (a plain either/or field such as a flag) before a field with many values, so sibling arrows read `[a flag = false and …]` instead of two fields that merely happen to rule the other arrow out.
