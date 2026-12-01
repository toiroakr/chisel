---
"@toiroakr/chisel": patch
---

Add `jsDate()`, a schema carrying a JavaScript `Date` that works without `Temporal` on every supported Node.js, and `rawString()`, a string schema that is neither normalized to NFC nor refused for an unpaired surrogate.

- `jsDate()` is ordered like the other time types: `min`/`max`/`gt`/`lt` and rules draw borders a millisecond apart, a guard comparing two of them is read on their difference in milliseconds, and `generate` writes `new Date("…")`. JSON carries the ISO string.
- `rawString()` returns the string it was given, so a recorded answer holding `"e\u0301"` is not read as `"\u00e9"`.
- A `Date` handed across a dependency boundary is copied instead of refused as an unsupported host object.
