---
"@toiroakr/chisel": patch
---

`c.check` inside `c.pipe` reads the fields of the schema it is piped onto, without a type argument or a cast, and a rule whose type the schema's value does not fit is now a type error: one reading a field the schema does not declare always held, and one written for a narrower type than the schema answers is refused too. Nested `c.choose` calls in a model no longer need type arguments. The error for an `ensures` clause that reads only one side now says which schema that law belongs on. The root also exports the `RuleOn` and `InferShape` types, which name what `check` answers.
