---
"@toiroakr/chisel": patch
---

Add `jsDate()`, a schema carrying a JavaScript `Date` that works without `Temporal` on every supported Node.js, and `rawString()`, a string schema that is neither normalized to NFC nor refused for an unpaired surrogate.

- `jsDate()` is ordered like the other time types: `min`/`max`/`gt`/`lt` and rules draw borders a millisecond apart, a guard comparing two of them is read on their difference in milliseconds, and `generate` writes `new Date("…")`. JSON carries exactly what `toISOString()` writes and `decode` refuses any other string, which `new Date` would read in the time zone of the machine. A Date written in a rule or a model is copied and described as `toISOString()` writes it.
- `rawString()` returns the string it was given, so a recorded answer holding `"e\u0301"` is not read as `"\u00e9"`. A rule, guard, `ensures` clause, model condition or `concat` that reads one is refused where it is written, since rules and models compare text as NFC; pass it through instead. A text constant of a model is no longer normalized to NFC or refused for an unpaired surrogate.
- A `string()` answer may be composed into a `rawString` input.
- A `Date` handed across a dependency boundary is copied instead of refused as an unsupported host object, and a `Date` may be a model constant.
