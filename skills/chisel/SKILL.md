---
name: chisel
description: Write, check and replay state machines with @toiroakr/chisel. Use when asked to declare a machine or an invariant, to read the verdict of `chisel model-check`, or to replay a machine against production code.
---

# chisel machines

Import map (the package root is small on purpose):

- `@toiroakr/chisel/runtime`: `machine`, `runMachine`, `decideMachine`, `driveMachine`, the schemas (`c.int()`, `c.enum([...])`), `c.choose`.
- `@toiroakr/chisel/verification`: `specifyMachine`, `invariant`, `checkMachine`, `simulateMachine`, `replayMachine`, `followRuns`, `checkRecovery`, `checkConcurrency`, `proveMachine`, `checkMachineTla`, `fromItf`, `toItf`, `valuesOf`, `runMachineOutcomes`.
- `@toiroakr/chisel/plain`: `machine` and `specify` taking ordinary functions of the values (`===`, `&&`, `?:`), for a machine that is only checked, simulated or replayed. Production code does not import it. `chisel model-check --mutate`, `--engine tla`, `chisel tla`, `chisel prove-machine` and `chisel explain --mutate` read its source by themselves (Vite 8 installed). To do so in code, read it first with `terms` (`mutants` for mistakes in the source) from `@toiroakr/chisel/lift`, in Vitest with the plugin `source()` from `@toiroakr/chisel/source`.

## Write an update

`update: (state, command) => ({ state: { ...state, phase: "paid" } })` keeps the fields it does not name. An object the state holds spreads the same way (`{ ...state, inner: { ...state.inner, done: true } }`); `machine` refuses the spread of a record, a list, a sum or an optional value, which has no fixed fields, so write those out. A boolean field stands as a condition (`c.and(state.paid, state.shipped)`, `state.n.$gte(1).$and(state.paid)`, `state.steps.$all(step => step.done)`) and a condition as the value of a boolean field (`{ big: state.n.$gte(2) }`). A value chosen with `c.choose` or `c.cond` between places and written values is compared like a place (`c.choose(state.useLeft, state.left, state.right).$eq("x")`); a value the model computes (`c.arithmetic`, `c.concat`) is bound first, `c.bind(schema, value, bound => … bound.$eq(…) …)`, as the error says.

The state and command types are the ones the `state` and `command` schemas declare, so write a value of an enum field plainly (`status: "paid"`, `commands: ["finish"]`), with no `as const` and no cast, and type the code a machine is replayed against with `c.Infer<typeof State>`. Name the update's parameter even where it is unused (`_state => …`): TypeScript reads an update that names none before the schemas. The whole update may be a choice, `c.choose(condition, { state: … }, { effects: [c.effect(…)] })`, or a `c.cond` or `c.bind` around one. Type a helper that writes one branch of an update as `(state: c.TermOf<State>): c.WrittenUpdate<State, Command>`, never with `as never`.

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
- `broken`: a property failed. The report carries the shortest command sequence that reaches it (the counterexample): after `if (report.status === "broken")`, `report.counterexample` is there without a second check. Fix the machine or the property. The search ends at the first violation by default; to collect witnesses by law, pass `counterexamples: "each law"` (`--counterexamples each-law`), or `"each state"` to distinguish states. The CLI rejects both collection modes for specifications declaring interleavings. Read `report.counterexamples`; collection stops at `maxCounterexamples` (`--max-counterexamples`, default 100) or other search limits. Do not weaken a law to get past the first, and do not rebuild the machine over fewer commands: `where: ({ state, command }) => boolean` leaves steps out of the search (`report.leftOut`).
- `undetermined`: the answer is not known. The report's `reason` says why: a limit cut the search (the CLI flags `--max-states`, `--max-depth` and `--max-memory` (not applied to the `(interleavings)` report), or the `checkMachine` options `domainLimit`, `maxCommands`, `maxOutcomes` and `maxMemory`, in bytes), the command domain is open, or the engine cannot express something. It never means `held`: raise the limit, narrow the domain, or use `proveMachine` for an open one.
- `mismatch` (`--engine tla` only): the TLA+ translation disagreed with the TypeScript it came from, so neither answer is trusted.

`chisel prove-machine` answers `proved` or `undetermined`. `simulateMachine` (`--simulate`) answers `broken` or `undetermined`, never `held`, since sampling proves nothing. Where ids and amounts are open, do not write a second machine over small values: declare it as production runs it, simulate it (it draws from the constants of the update, the state and the places the answer changes) and read `tried` for what was looked at.

## Replay a machine against code

`replayMachine(machine, subject)` runs the model's transitions against production code. The subject is three functions: `reset(state)` puts the code in a state, `run(command, faults)` runs one command (inject the `faults` listed), `read()` returns the state the code is in. The machine walks every reachable state and command, and the report is `passed`, `failed` (with the shortest sequence, the state the machine expected and the one the code answered, in `report.failure` once `report.status === "failed"`; its `reason` writes each command with its fields, and a state the schema refuses is kept in the step as `read`) or `undetermined` (a limit such as `maxReplays` was hit). `replayMachine(machine, subject, { traces: [fromItf(text)] })` replays recorded ITF traces instead.

The replay ends at the first disagreement. To find the others without rewriting the machine:

- `maxFailures: 20` goes on and lists them in `report.failures`; nothing is replayed through a step the code disagreed at (`report.unreplayed` counts the states that cut off).
- `where: ({ state, command }) => boolean` leaves steps out (a command, or one known disagreement); `report.leftOut` counts them.
- `mayThrow: ({ state, command }) => boolean` says where the code may refuse a command the machine runs. Do not add a `requires` for that alone: `checkMachine` also holds a `requires` to change the state wherever it holds. A false `requires` only accepts a throw: the update still runs and its state is compared, so the update must leave the state unchanged there.
- `depth: n` replays every sequence of at most `n` commands, for code whose answer depends on the way a state was reached. The default replays one shortest way to each state.
- `answers: ({ state, command, next, faults }) => answer` says what a command answers (an exit code, an error code, a returned value) and is compared with what the subject's `run` returned. Return plain data to keep a snapshot in the report. Use it instead of a `last` field in the machine's state, which multiplies the states.
- `resetTo: "state"` resets the code straight to each state and runs one command, when `reset` can build any state and the walk from the start is too slow. It never builds up what the code keeps outside its state, and with `maxFailures` it lists every state and command that disagree; keep a default replay as well.
- `faults: false` replays only the runs where every effect succeeds; `checkMachine(specification, { faults: false })` (`--no-faults`) searches the same runs. `runMachineOutcomes(machine, state, command)` lists every outcome of one command for a harness of your own, and `valuesOf(machine.command)` (also from `@toiroakr/chisel/verification`) lists every command of a finite command schema, in the order the checks run them, so the commands are never written out a second time.

```ts
const subject = { reset: state => { /* build the code in `state` */ }, run: async (command, faults) => { /* call it */ }, read: () => service.snapshot() };
await replayMachine(orderFlow, subject); // { status: "passed", replayed: 6, states: 3 }
```

Code that goes through many steps in one call (a deploy, a saga) cannot be asked for one command: use `followRuns(specification, { run, place, shows }, { runs, seed })`. `run({ start }, reached)` runs the code once and calls `reached(name, seen)` at each step, `place(state)` names a state as `reached` does, and `shows(state)` is what the code must show there. Declare the cases the drawn runs must cover as `reaches`.

In Vitest, `import "@toiroakr/chisel/vitest"` and write `expect(report).toHavePassed()` for the report of any check of real code (`replayMachine`, `followRuns`, `checkRecovery`, `checkConcurrency`, `replayRecording`), `toBeHeld()` for `checkMachine`, `toFindNoViolation()` for `simulateMachine` and `toReachEveryGoal({ atLeast })` for its goals. They print what differs; do not compare `report.status` or format a failure by hand.

## Rerun a command after its process died

`checkRecovery(subject, { start })` (from `@toiroakr/chisel/verification`) asks whether a command that writes to the outside world can be run again after being killed, any number of times. Use it in place of `replayMachine` when no model says more than "a rerun ends where an uninterrupted run does". The subject is `reset(state)`, `run(wrote)` and `read()`; the fakes call `wrote(name)` right after each write they apply. A failure names the writes before each death. `writeErrors: { refused, lost }`, each a function of the write's name answering the error the real client throws, also fails each write while the process lives on, which runs the command's own handlers: the fakes then call `writing(name)` right before each write as well, and a run that swallows the error must still end where an uninterrupted one does. `groupBy: "outcome"` lists one failure for each way of failing. `accepts` takes a refusal the docs describe; keep it narrow, and check it by breaking the code on purpose.

`checkConcurrency(subject, { operations })` (from `@toiroakr/chisel/verification`) asks whether two operations of the real code are safe when they overlap: every end has to be one that running them one after the other gives, so there is no model. `open()` answers a world for one run with `run(operation, step, side)`, `read()`, `waiting(side)` and `close()`; put each statement through `step(name, act)` and give each side its own connection to a real database, since a database behind one connection finds nothing. Annotate the `operation` parameter of `run`, which the operations are typed by. Name ids made anew with `generated`, and leave times and sequence numbers out of `read`. Prove that it can find something by taking a lock out on purpose.

## Commands

```sh
chisel model-check examples/order-machine.spec.ts
chisel model-check examples/order-machine.spec.ts --engine tla
chisel run-machine examples/order-machine.ts --state '{...}' --command '{"type":"submit"}'
printf 'init\nstep {"type":"submit"}\nback\n' | chisel repl examples/order-machine.spec.ts   # a session that keeps the state; commands, invariants, reach <goal>
chisel prove-machine examples/open-machine.spec.ts
```

Full reference, one file for each subject, in `node_modules/@toiroakr/chisel/docs/guide/`: `real-code.md` (replay, `followRuns`, recovery, concurrency, matchers), `machines.md` (writing one), `searching.md` (options and the command line), `machine-proofs.md`, `behaviors.md`, `analysis.md`, `explaining.md`, `commands.md`, `entry-points.md`. Search them for a name; the README only says which check fits.

## Review a change in what the program promises

1. Read the caller, its tests and the business rule. List boundary examples from that intent before reading the proposed implementation. Include one plausible wrong answer for each important rule.
2. Check that the contract requires the expected answers and rules out the wrong ones. For a state machine, also reach the states that exercise each rule. Keep an unreachable premise visible.
3. Compare the change with the previous contract. Show a newly allowed answer to the owner of the rule before accepting a weaker guarantee. Do not relax a condition just to pass a proof.
4. Exercise the actual entrypoint. Replay traces or check its call protocol and test the assumptions about external services. A proof of a reducer cannot establish that its caller passed the right value.
5. Use `verificationEvidence` and `chisel trust <file> --baseline reviewed.json` for the assumptions the project tracks. Report failures, sampled checks, empty coverage, unproved assumptions and omitted checks separately. Keep the check commands in CI alongside the baseline comparison.
