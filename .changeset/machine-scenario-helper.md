---
"@toiroakr/chisel": patch
---

Add `scenario(machine, start).then(command).expect(name, condition).run()` to `@toiroakr/chisel/verification`: it runs a command sequence from a state and holds the state after a command to a condition, failing with a `ScenarioFailure` that names the command and the state.
