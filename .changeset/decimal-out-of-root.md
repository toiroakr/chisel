---
"@toiroakr/chisel": minor
---

Keep decimal.js out of the package root, so a bundle of `@toiroakr/chisel` that never uses a decimal is about 63 KB smaller (222,627 to 159,608 bytes unminified, 117,290 to 84,937 minified).

Breaking: `decimal()`, `round`, `divide`, and decoding a `decimal` field now throw `Decimals need decimal.js, which the runtime entry leaves out: import from "@toiroakr/chisel/full"` unless `@toiroakr/chisel/full` (or `/verification`, or the `chisel` CLI) has been loaded in the process. Production code that holds decimals through the root alone must import `@toiroakr/chisel/full` once, for its side effect. Code that uses no decimal needs no change.
