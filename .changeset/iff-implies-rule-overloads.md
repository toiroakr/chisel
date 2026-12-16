---
"@toiroakr/chisel": patch
---

`c.implies` and `c.iff` are typed as returning a rule when both sides are rules, as `c.and`, `c.or` and `c.not` already were, so `clause.always` takes them without a cast. A `true` or `false` on either side keeps the wider type.
