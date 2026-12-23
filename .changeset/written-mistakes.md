---
"@toiroakr/chisel": patch
---

fix: reject invalid expressions where they are written instead of evaluating them incorrectly or failing later

- `rule.$and(field)` and `rule.$or(field)` with a `boolean` field, and `list.$all(item => item.done)`, were held as rules that never hold, so a model silently took the other branch and an invariant read `broken`. They are now read as `field == true`, as `c.and`, `c.or` and `c.choose` read a boolean field, and typed so (`Rule | Term<boolean>`). Values that are not conditions (including malformed rules) are refused at construction; the method APIs require conditions or boolean fields, while `c.and`, `c.or` and `c.not` also accept booleans and choices between conditions, and a value that is no condition throws when held instead of reading as false. In the package root a place given as a condition throws `$.ok is a place, not a condition: write eq(place, true)` instead of `Cannot convert object to primitive value`.
- `c.machine` with a state field named `kind` whose next value is a term no longer throws `A list is indexed by a term with $at(index), not with the index operator`.
- `{ ...state.inner }` in a machine update brings the fields the nested object declares, as `{ ...state }` does, and so does a command that is an object. A spread of a record, a list, a sum, an optional value or a value that is no object is refused by `c.machine` (`Machine deploy spreads state.byName, but it is a record, whose keys are not fixed: …`) where it used to bring nothing and fail later as `Command 1 next state: $.inner.x: Expected a boolean`.
- `verify`, `check`, `generate`, `test`, `evaluate`, `perform` and `performSync` handed another of Chisel's values than the one they take throw a `SpecificationError` saying so (`verify takes an implementation (what implement returns; of a specification, its implementation), not a specification`) instead of a `TypeError` from inside.
