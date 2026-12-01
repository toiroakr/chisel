---
"@toiroakr/chisel": minor
---

Keep decimal.js out of the package root, so a bundle of `@toiroakr/chisel` that never uses a decimal is about 63 KB smaller (222,627 to 159,608 bytes unminified, 117,290 to 84,937 minified).

Breaking: `decimal()`, `round`, `divide`, and decoding a `decimal` field now throw `Decimals need decimal.js, which the runtime entry leaves out: import from "@toiroakr/chisel/full" or "@toiroakr/chisel/decimal"` unless one of them (or `/verification`, or the `chisel` CLI) has been loaded in the process. Production code that holds decimals through the root alone must add `import "@toiroakr/chisel/decimal"` once, a new entry that only loads decimal.js and registers it. Code that uses no decimal needs no change.
