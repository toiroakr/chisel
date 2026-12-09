---
"@toiroakr/chisel": patch
---

`chisel diagram --guard-limit` now writes what a cut condition hides: `and …` where more fields of the condition shown are left out, `or …` where other conditions of the arrow are, and both where both are. A condition the limit would cut but that is whole as shown gets no marker. The legend's cut row shows both forms, and the Japanese legend set in `skills/chisel-explain` says what each means.
