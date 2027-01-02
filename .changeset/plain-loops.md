---
"@toiroakr/chisel": patch
---

`terms` reads functions that loop over a list of the state and change what they made on the way: `for … of`, `break`, `continue` and `return` in a loop, a variable given another value, `push`, a field written, deleted or counted up, `slice`, and an error thrown while a list is walked, which comes out as an assumption. The `chisel` command reads a machine written with `@toiroakr/chisel/plain` by itself: `model-check --mutate` and `--engine tla`, `tla`, `prove-machine` and `explain --mutate` take such a file as it is, and `--mutate` names each mistake by its file and line. The TLA+ translation takes a fold that carries an object or a list, and a list worked out before.
