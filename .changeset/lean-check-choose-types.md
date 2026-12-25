---
"@toiroakr/chisel": patch
---

`c.check` inside `c.pipe` reads the fields of the schema it is piped onto, without a type argument or a cast, and a rule written for another type is now a type error (it read nothing, so it always held). Nested `c.choose` calls in a model no longer need type arguments. The error for an `ensures` clause that reads only one side now says which schema that law belongs on. The root also exports the `RuleOn` and `InferShape` types, which name what `check` answers.
