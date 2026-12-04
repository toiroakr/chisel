---
"@toiroakr/chisel": patch
---

The TLA+ translation writes `round` and `divide` into a decimal field of a scale, in every rounding mode, and `divide` of two whole numbers where the quotient is exact. A rounding is a floor division and a remainder of the sign-normalised numerator and denominator, which TLC computes as `roundedAt` does; a zero divisor, an inexact whole-number division and an intermediate past 32 bits stay `undetermined`. `quotient` on its own is still refused, with a message that says to write it as the operand of `round` or as `divide`.
