---
"@toiroakr/chisel": patch
---

Declare the order and the conditions of a behavior's calls, and read a union's fields without a cast.

`c.behavior(name, { effects, protocol: c.protocol(rule => [rule.before("recheckExpiry", "deleteWorkspace"), rule.only("deleteWorkspace", read => c.lte(read.recheckedExpiry, read.now)), rule.atMostOnce("deleteWorkspace")]) })` says which declared call must come before another, which may be made only when the input says so, and which at most once. `performSync`, `perform` and the answered rows of `check` refuse effects that break it, `verify` proves it over every way through a model (a behavior with a protocol is `verified` only when every way is proved, and `refuted` with an input when a run breaks it), and `checkProtocol(behavior, (api, input) => …, { inputs, answers })` from `@toiroakr/chisel/full` runs code that makes its own calls through an `api` that records them, refusing a call the behavior does not declare, and reports `{ status, checked, exhaustive, failures }`.

The terms an `ensures` clause is handed now expose the fields of every case of a sum, typed by the cases that declare them, so no cast is needed to read a field one case declares. `c.given(name, inputCases, rule)`, which `ensures` takes beside `clause.when` and `clause.always`, writes a clause of some input cases, with the input typed as those cases; `clause.when` no longer types the case terms as `never`. `c.protocol` and `c.given` are functions of their own, so a bundle that writes neither is as large as before them (12,763 bytes unminified, 7,026 minified, 3,055 gzipped for the decision in `test/fixtures/lean/a.ts`).

`verify` now proves comparisons of two `jsDate` values together (`lte(a, b)` against `gte(b, a)`, `not(gt(a, b))`, `gt(a, b)` and the other equal forms), where it answered `undetermined`, and the inputs it samples for a `jsDate` now include the date's neighbours a millisecond and a day either side and the dates the rules write, so a model that compares them wrongly is `refuted` instead of left `undetermined`.
