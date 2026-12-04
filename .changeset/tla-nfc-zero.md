---
"@toiroakr/chisel": patch
---

The TLA+ translation writes a scalar `-0` as `0` and a scalar text not in NFC in its NFC form, where it used to refuse them; inside an array or a record they are still refused, since TypeScript tells them apart there.
