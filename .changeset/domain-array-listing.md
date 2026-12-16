---
"@toiroakr/chisel": patch
---

Listing the values of an array (`domainOf`, used by `check`, `generate`, `world` and the machine checks) no longer takes time in proportion to the cube of the longest length: an array of at most 4000 elements took 10.6 s to list and now takes a few milliseconds.
