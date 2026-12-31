---
"@toiroakr/chisel": patch
---

`checkRecovery` takes `writeErrors: { refused, lost }`, which fails each write while the process lives on, refused or applied with its answer lost, so the command's own error handling is tried too, and `groupBy: "outcome"` (or a function), which lists the first failure of each group and counts the rest.
