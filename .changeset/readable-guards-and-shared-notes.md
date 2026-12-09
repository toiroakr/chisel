---
"@toiroakr/chisel": patch
---

`chisel diagram` (state kind): the guard legend no longer holds a double quote, which Mermaid could not read inside a state name, so the diagram is drawn again. A guard longer than the limit is cut to the first two fields of its shortest condition and an ellipsis instead of an `or N more` count. Boxes that leave the same commands where they are share one note headed `the same in <boxes>:`. `legendText` takes `guards` and `shared` to word the new text.
