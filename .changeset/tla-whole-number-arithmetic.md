---
"@toiroakr/chisel": patch
---

The TLA+ translation takes `arithmetic` of `add`, `subtract` and `multiply` where both sides are whole numbers of the kind `number` holds (an integer field read from the state or the command, an integer constant, the length of an array, a linear term of integer fields, or arithmetic and a choice of such), written as `+`, `-` and `*`. An integer read through a `bind` local is taken under the schema it was bound under, and so is a numeric literal field. A number with a bigint, a decimal or a rational is still refused, as is every other operator, with a message that says what is translated. TLC reads 32 bits, inside the 53 bits a number holds exactly, so TLA+ answers only what TypeScript answers; an answer past 32 bits stays `undetermined`. The translation also refuses text not in NFC (TypeScript compares text as NFC, TLC as written) and negative zero (TLA+ has one zero, `deepEqual` two) wherever it writes a value.
