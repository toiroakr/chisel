---
"@toiroakr/chisel": patch
---

A condition can be written where a template holds a boolean (`{ ...state, late: state.day.$gt(state.due) }`), in `c.bind`, `model` and `initialFrom.derive` as in an update, and a helper that answers `c.WrittenUpdate` can answer a `c.bind`. A spread of a place with a field of the wrong type, which `c.bind` used to accept, no longer compiles.
