---
"@toiroakr/chisel": patch
---

The TLA+ translation writes `-0` as `0` where it is an operand of a comparison, and a text not in NFC in its NFC form where it is not inside an array, a record, a `map` body or a `hasKey`/`includes` constant, where it used to refuse them. `-0` as a state, inside an array or a record or as such a constant, and non-NFC text in those places, are still refused, since TypeScript tells them apart there.
