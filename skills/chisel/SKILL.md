---
name: chisel
description: Write, check and replay state machines with @toiroakr/chisel. Use when asked to declare a machine or an invariant, to read the verdict of `chisel model-check`, or to replay a machine against production code.
---

# chisel machines

Import map (the package root is small on purpose):

- `@toiroakr/chisel/runtime`: `machine`, `runMachine`, `driveMachine`, the schemas (`c.int()`, `c.enum([...])`), `c.choose`.
- `@toiroakr/chisel/verification`: `specifyMachine`, `invariant`, `checkMachine`, `simulateMachine`, `replayMachine`, `proveMachine`, `checkMachineTla`, `fromItf`, `toItf`.

## Write an update

`update: (state, command) => ({ state: { ...state, phase: "paid" } })` keeps the fields it does not name. An object the state holds spreads the same way (`{ ...state, inner: { ...state.inner, done: true } }`); `machine` refuses the spread of a record, a list, a sum or an optional value, which has no fixed fields, so write those out. A boolean field stands as a condition (`c.and(state.paid, state.shipped)`, `state.n.$gte(1).$and(state.paid)`, `state.steps.$all(step => step.done)`) and a condition as the value of a boolean field (`{ big: state.n.$gte(2) }`).

The state and command types are the ones the `state` and `command` schemas declare, so write a value of an enum field plainly (`status: "paid"`, `commands: ["finish"]`), with no `as const` and no cast, and type the code a machine is replayed against with `c.Infer<typeof State>`. Name the update's parameter even where it is unused (`_state => …`): TypeScript reads an update that names none before the schemas. The whole update may be a choice, `c.choose(condition, { state: … }, { effects: [c.effect(…)] })`, or a `c.cond` or `c.bind` around one.

## Declare an invariant

`invariant(name, state => condition)` from `@toiroakr/chisel/verification` declares one. Put it in a separate `*.spec.ts` and pass it to `specifyMachine(machine, { invariants: [...] })`; the machine itself stays free of it. `checkMachine(specification)` then checks it on every reachable state.

```ts
import { invariant, specifyMachine, checkMachine } from "@toiroakr/chisel/verification";
export const specification = specifyMachine(workflow, {
  invariants: [invariant<number>("at most two", state => state.$lte(2))],
});
checkMachine(specification); // { status: "held", states: 3, transitions: 6 }
```

Related options of `specifyMachine`: `transitions` (properties of a step), `requires` (when a command may change the state), `terminal` (where the machine may rest), `liveness` with `leadsTo`, `columns`, `crashes`, `interleavings`, `symmetry` (interchangeable names such as tables A, B, C: `{ names, keys, values, commands }`; the search keeps one state of each orbit and checks the declaration, checked on a sample, not proved: a law or update that tells the items apart on the sampled states is refused or answers `undetermined`).

## Read a `model-check` verdict

`chisel model-check <file>` (add `--json` for the report, `--engine tla` for TLC, `--mutate` to change each guard once and list the changes no property rejects, `--state-space` to break the states down by field and name the fields no rule reads; not with `--engine tla`, `--simulate`, `--sample-starts` or `--jobs` above 1; a machine with `symmetry` or states that are not records gets no breakdown) prints one status per machine and exits 1 unless every one is `held` (with `--mutate`, a mutation `gap` also exits 1):

- `held`: every reachable state, within the search limits, keeps every property. The search finished.
- `broken`: a property failed. The report carries the shortest command sequence that reaches it (the counterexample): after `if (report.status === "broken")`, `report.counterexample` is there without a second check. Fix the machine or the property.
- `undetermined`: the answer is not known. The report's `reason` says why: a limit cut the search (the CLI flags `--max-states`, `--max-depth` and `--max-memory` (not applied to the `(interleavings)` report), or the `checkMachine` options `domainLimit`, `maxCommands`, `maxOutcomes` and `maxMemory`, in bytes), the command domain is open, or the engine cannot express something. It never means `held`: raise the limit, narrow the domain, or use `proveMachine` for an open one.
- `mismatch` (`--engine tla` only): the TLA+ translation disagreed with the TypeScript it came from, so neither answer is trusted.

`chisel prove-machine` answers `proved` or `undetermined`. `simulateMachine` (`--simulate`) answers `broken` or `undetermined`, never `held`, since sampling proves nothing.

## Replay a machine against code

`replayMachine(machine, subject)` runs the model's transitions against production code. The subject is three functions: `reset(state)` puts the code in a state, `run(command, faults)` runs one command (inject the `faults` listed), `read()` returns the state the code is in. The machine walks every reachable state and command, and the report is `passed`, `failed` (with the shortest sequence, the state the machine expected and the one the code answered, in `report.failure` once `report.status === "failed"`) or `undetermined` (a limit such as `maxReplays` was hit). `replayMachine(machine, subject, { traces: [fromItf(text)] })` replays recorded ITF traces instead.

```ts
const subject = { reset: state => { /* build the code in `state` */ }, run: async (command, faults) => { /* call it */ }, read: () => service.snapshot() };
await replayMachine(orderFlow, subject); // { status: "passed", replayed: 6, states: 3 }
```

## Commands

```sh
chisel model-check examples/order-machine.spec.ts
chisel model-check examples/order-machine.spec.ts --engine tla
chisel run-machine examples/order-machine.ts --state '{...}' --command '{"type":"submit"}'
printf 'init\nstep {"type":"submit"}\nback\n' | chisel repl examples/order-machine.spec.ts   # a session that keeps the state; commands, invariants, reach <goal>
chisel prove-machine examples/open-machine.spec.ts
```

Full reference: the README of the package.
