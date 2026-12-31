---
"@toiroakr/chisel": patch
---

A value a builder is handed spreads the fields its schema declares: the case `c.matchValue` settled (with its discriminant), what `c.bind` binds, the element and accumulator of `c.map` and `c.fold`, and an element picked with `$at`. It used to bring nothing without a word. A value with no fixed fields (a sum, a list, a record, a value that may be left out) is refused where it is spread.
