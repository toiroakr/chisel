---
"@toiroakr/chisel": patch
---

The TLA+ translation now takes `<`, `<=`, `>` and `>=` on strings, enums and booleans: text is ordered by its place in a `Rank` table of the strings the module writes, sorted by code point as TypeScript orders them, and a boolean has no order (`<` and `>` never hold, `<=` and `>=` hold when the two are equal). Values of two kinds are still refused, and `prove-machine` still orders integers only.
