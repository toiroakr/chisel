---
"@toiroakr/chisel": patch
---

The TLA+ translation writes `-0` as `0` where it is an operand of a comparison, and a text not in NFC in its NFC form outside arrays and records, where it used to refuse them; `-0` as a state or inside an array or a record, and non-NFC text inside one, are still refused, since TypeScript tells them apart there.
