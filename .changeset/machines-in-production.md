---
"@toiroakr/chisel": minor
---

Run a machine in production with `driveMachine`, measure and prove the independent parts of a model apart, and report what to change in a model whose ways are past the limit.

- `driveMachine(machine, state, command, { perform })` follows the transition the checks explored and hands each effect to `perform`; a throw or rejection fails the effect exactly as `runMachine`'s `fails` does.
- The fields of a model's answer that read nothing another field computes are listed, counted, traced and proved part by part, so their ways add up instead of multiplying, and a way whose steps pin one value to two constants is no longer listed.
- `==`/`!=` between two finite values or two unconstrained strings, a field of a sum's case, and a quantified condition written negated are settled instead of left `undecided`.
- `toBeChangedFirst` (and `chisel check`'s `計測の前に:`) says how to split a decision whose ways are past `feasibility.ways`; `walks` and `stops` report folds whose rewrites no row tells apart and operations a run may stop at.
- Relations (`$startsWith`, `$endsWith`, `$contains`, `$hasKey`, `$includes`), `decimal()` of any scale with `round`/`divide`, `step()` for walks, and suggested rows from a called behavior's recorded rows.
- The TLA+ translation reads `null`, empty objects, any field name, an array's `$length()`, and a `matchValue` or `map` over a nested state or command field.

Breaking: `walks` and `stops` can make a specification that was `satisfied` before `not_satisfied` or `undetermined`, so `chisel check --strict` may now fail on it.
