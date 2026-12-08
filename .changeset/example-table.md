---
"@toiroakr/chisel": patch
---

Add `chisel diagram --kind examples` and `exampleTable` in `@toiroakr/chisel/verification`: the rows of `c.examples` as a Markdown table for each case of the input, with only the fields that change from row to row as columns, a field with one value in every row written once above the table, and the rows whose answer is still a `todo` named under it. Update the `chisel-explain` skill to use it.
