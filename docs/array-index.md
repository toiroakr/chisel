# Indexing a list by a value of the state

A machine that walks a list by a position kept in its state (a list of steps and the index of the current one) reads the current element with `$at`:

```ts
import * as c from "@toiroakr/chisel/runtime";

const State = c.object({ steps: c.array(c.object({ done: c.boolean() })).max(3), i: c.int().min(0).max(3) });

c.machine("walk", {
  state: State, command: c.enum(["advance"] as const), initial: [{ steps: [{ done: true }, { done: false }], i: 0 }],
  update: state => ({ state: { steps: state.steps, i: c.choose(state.steps.$at(state.i).done.$eq(true), c.choose(state.i.$lt(3), state.i.$plus(1), state.i), state.i) } }),
});
```

`state.steps.$at(state.i)` is a term for the element: a field (`.done`), `$length()`, `$trim()`, `$lowercase()`, `$uppercase()` and the comparisons `$eq`, `$ne`, `$lt`, `$lte`, `$gt`, `$gte` read it. The index is a term (`state.i`, `state.i.$plus(1)`) or a number (`$at(1)` is the same as `state.steps[1]`). Before this, only a constant index worked, and `state.steps[state.i]` threw `Cannot convert object to primitive value` while the machine was built.

## An index outside the list

Today's behaviour of a constant index, which `$at` keeps (observed with `xs[2]` on a two-element list, and with `xs[1]` on `[true]`):

| where the element is read | index outside the list |
| --- | --- |
| a comparison (`xs[1].$eq(true)`) | holds, as a comparison with an absent value always does |
| a value written into a required field of the next state | the schema refuses it (an optional field accepts the absent value and stays absent): `$.flag: Expected a boolean`; `runMachine` throws it and `checkMachine` is `broken` with it as the reason |
| `c.bind(schema, xs[1], …)` | `Invalid local construction: $: Expected a boolean` |

`$at` answers the same in each place (`test/array-index.test.ts` runs the same machine written with `$at` and with one branch per index, and compares the answers). A non-integer or negative index is outside the list too.

## Back ends

- `checkMachine` and `runMachine` (including the fast path of `src/machine-fast.ts`) read it directly.
- `checkMachineTla` writes `steps[i + 1]` (TLA+ sequences start at 1). A comparison is written `~(i \in Int /\ 0 <= i /\ i < Len(steps)) \/ (steps[i + 1].done = TRUE)` so that an index outside the list holds, as in TypeScript. A value written into the next state out of range is a TLC evaluation error, which is `undetermined`, never a disagreement. Lists and indexes that may be left out, and elements that are not an integer, a boolean, a string or an enum, are refused by name (`undetermined`). A constant index, `state.steps[0]`, is still not translated (the field is written `["0"]`, a string key on a sequence, and TLC answers `undetermined`).
- `proveMachine` writes the same text, but its proof engine answers `undetermined` (`Invalid string length`) for the machine above with or without `$at` (`test/array-index.test.ts` compares it with the same machine that has no `$at`), so no proof is claimed.
- `proveMachine(specification, { backend: "lean" })` first runs `checkMachine` and returns `broken` where that finds a violation; where it reaches the Lean translation it answers `undetermined` naming `the element of $.state.steps picked by an index`: Lean holds the list as a `List`, and an index outside it needs an `Option`, which the proof does not model.

## What it reads

`pathsRead` of a rule holding `$at` names the list and the index (`steps`, `i`), so an analysis that asks what a law reads (the `symmetry` check of `specifyMachine`, for one) is told no less than it was for a branch per index. `describeRule` writes it `$.steps[$.i].done == true`.

## Limits

The term of an element answers the comparisons, `$length()`, the string transforms and fields; `$plus`, `$all`, `$includes` and a nested `$at` on it are rejected when the machine is built, with a message naming the operation. The edge search of `stops` varies the index but does not write edge values into the elements, so a stop that only an element at its limit causes is `not resolved` rather than found. Reading a field of the element does not go through the absence check (`leftOutReadIn` does not step through arrays, for a constant index either).

`$at` is registered by `machine`, `invariant`, `transition` and the `requires` of `specifyMachine` (`src/at-term.ts`), so a bundle that never imports them does not hold it; a `refine` rule written before any of them has run does not have it yet. It is meant for machines: in a behavior's guard or `refine` rule the analyses of `/full` were not written for it and are not tested with it.
