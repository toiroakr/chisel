# Checking the code you have

Replay a machine against a service, follow one long call, rerun after a death, overlap two operations, and hold a mock to the real thing. [All guides](../../README.md#guides).

## Checking a machine against an independent implementation

A `machine` is also the reducer that runs in production (`runMachine`, `driveMachine`), so `checkMachine` on it checks the model against itself: a mistake the reducer and the model share, because they are one expression, cannot show. Suppose the order flow lets `ship` run before `pay`, and no invariant says it must not:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { checkMachine, replayMachine, specifyMachine } from "@toiroakr/chisel/verification";

const State = c.object({ status: c.enum(["new", "paid", "shipped"]), paid: c.boolean() });
const Command = c.variants("type", { pay: c.object({}), ship: c.object({}) });
const flow = c.machine("order", {
  state: State, command: Command, initial: [{ status: "new", paid: false }],
  update: (state, command) => c.matchValue(Command, command, {
    pay: () => ({ state: { status: "paid", paid: true } }),
    ship: () => ({ effects: [c.effect("ship", { status: "shipped", paid: state.paid }, { failure: state })] }),
  }),
});
checkMachine(specifyMachine(flow, {})); // { status: "held" }: the model agrees with itself
```

`replayMachine` is the check that does not reuse that logic. The subject is the code written separately (a service, a handler), with its outside parts faked, and it answers for the state the model reaches. Here the service refuses to ship an unpaid order:

```ts
let state;
const service = {
  reset: start => { state = { ...start }; },
  run: async command => {
    if (command.type === "ship" && !state.paid) return;          // the rule only the code has
    state = command.type === "pay" ? { status: "paid", paid: true } : { status: "shipped", paid: state.paid };
  },
  read: () => state,
};
await replayMachine(flow, service, { faults: false });
// { status: "failed", failure: { reason: "After ship the machine reaches {\"status\":\"shipped\",\"paid\":false} but the subject reads {\"status\":\"new\",\"paid\":false}", ... } }
```

The disagreement is the finding: either the model is missing the rule (add `requires` or an invariant, and the model then fails on its own) or the code is wrong. Keep the subject independent for this to mean anything: if `run` calls `runMachine` or `driveMachine` on the same machine, both sides are the same expression and the replay passes whatever the bug.

## Following code that takes many steps in one call

`replayMachine` asks the code for one command at a time. A deploy or a saga has no such entrance: one call goes through every step to the end. `followRuns(specification, subject)` draws runs of the machine as `simulateMachine` does, runs the code once for each, and compares the two wherever the code stands at a step of the machine:

```ts
import "@toiroakr/chisel/vitest";
import { followRuns } from "@toiroakr/chisel/verification";

const report = await followRuns(deploySpec, {
  run: async ({ start }, reached) => {                 // one whole run of the code, from the drawn start
    const cloud = fakeCloud(start);
    cloud.onScript = number => reached(`script ${number}`, cloud.tables());
    cloud.onCommit = number => reached(`commit ${number}`, cloud.tables());
    await deploy(cloud);
    reached("done", cloud.tables());
  },
  place: state => state.step === "done" ? "done" : `${state.step} ${state.number}`, // what `reached` names a state by
  shows: state => state.tables,                        // what the code must show there
}, { runs: 1000, seed: process.env.SEED ?? "1" });
expect(report).toHavePassed();
expect(report).toReachEveryGoal({ atLeast: 10 });      // the cases the drawn runs must cover, declared as `reaches`
```

The steps of a run are the states its commands lead to, in order; one that leaves the state as it was is none, and a state `place` answers `undefined` for is one the code cannot be seen in. The code must reach each in that order and show there what `shows` answers, where a field written as `undefined` is one left out. It fails where a value differs, a step is left out, added or out of order, or the code throws, so let an expectation of your own throw inside `run`. Each different run is run once, one after another, and every one is run: `failed` counts the disagreements, and `failures` keeps `maxFailures` (10) of them, those of the fewest steps and the smallest start first. Each says in `differences` every value shown otherwise, with its place, what was expected and what was there.

`run.commands` and `run.steps` hold what the machine did, for code that is told which command comes next or which effect fails. `traces` takes runs already drawn in place of drawing them. A run ends where no command changes the state; where `steps` (20) cut it before that and the code goes on past it, the report is `undetermined` and says to raise `steps`. It is `undetermined` too, with the `counterexample`, where the machine breaks a law of its own, since then it says nothing of the code. `passed` holds for the runs drawn, which are a sample.

## Rerunning a command after its process died

`replayMachine` needs a machine that holds the same state as the code. Where the only question is whether a command can be run again after it was killed (a deploy, a migration, a sync), that machine would restate the command write by write. `checkRecovery(subject, { start })` needs none: it runs the code itself, and where the uninterrupted run ends is what every rerun is held to.

```ts
import { checkRecovery } from "@toiroakr/chisel/verification";

const cloud = fakeCloud(); // calls `cloud.wrote(name)` right after each write it applies
const report = await checkRecovery({
  reset: state => { cloud.state = state; },     // what outlives the process; forget everything else
  run: wrote => { cloud.wrote = wrote; return deploy(cloud); },
  read: () => cloud.state,                      // plain data, answered at once
}, { start: { tables: {}, checkpoint: 0 } });
```

One run gives the state left by a death after each of its writes. Each state not seen before is rerun, and the deaths of that rerun are tried in turn, so a state is run from once however many deaths and whichever writes lead to it. When the search ends, `passed` holds for any number of deaths in a row. A failure after the fewest deaths comes first: `failure.interrupted` lists the writes of each run that died, `failure.rerun` those of the last run, and `reason` says it in one line (`Interrupted after create table, then after record, the rerun threw "drift"`). `maxFailures: 20` lists more of them in `failures`; the writes of a rerun that failed are not interrupted.

One mistake often fails after many deaths. `groupBy: "outcome"` keeps the first failure of each group, those that threw the same message or ended different from the settled state at the same places, with its `group` (`threw "drift"`, `differs at $.checkpoint`) and how many more were found in `alike`. A function of the failure that answers a string groups them your way, such as by the code of the error. `maxFailures` then counts groups, and without it every group is looked for. A group says the failures look alike, not that they have one cause.

**A write that fails while the process lives on** runs the command's own handlers, which a death does not. `writeErrors` tries it: each write of each run is failed in turn, refused (not applied) or with its answer lost (applied, and the command gets an error all the same).

```ts
await checkRecovery({
  reset, read,
  run: (wrote, writing) => { cloud.wrote = wrote; cloud.writing = writing; return deploy(cloud); },
}, {
  start,
  writeErrors: {                                // the errors the real client throws; undefined leaves a write out
    refused: name => new CloudError("invalid argument", name),
    lost: name => new CloudError("deadline exceeded", name),
  },
});
```

The fakes call `writing(name)` right before they apply a write, after their own checks, and `wrote(name)` right after, and let what either throws reach the command. A run in which a write failed may throw, and what it left is rerun like what a death leaves, the writes of its handlers included. If it does not throw it claims to have finished, so it must end where the uninterrupted run does; a command that reports a failure another way has to be made to throw in `run`. `failedWrites` of a failure says which write failed in which run, and `report.writeFailures` counts them. One write fails in a run, so a failure of the handler's own writes is not tried, though a death among them is.

`accepts: ({ interrupted, state, rerun, actual, threw }) => boolean` takes a rerun that ends elsewhere as intended, such as one that refuses to go on until a person has looked; `report.accepted` counts them. Keep it narrow, since it hides whatever it answers `true` for. `maxStates` (10000 by default) bounds the search, and reaching it is `undetermined`, never `passed`.

It assumes that a death falls between two writes, that a write is applied whole or not at all, and that nothing else writes meanwhile. Without `writeErrors` it does not try a write that fails while the process lives on. A change after the last call of `wrote`, a write after `run` ended, a `reset` that does not put the state back and a state holding what is not copied (a `Map`, an instance other than a `Date`, a `Decimal` or a Temporal value, a field keyed by a symbol) throw, since deaths would be missed. Two mistakes in a fake are not seen: a write that forgets `wrote` before another that calls it is taken as one write with it, and a write left running after `run` ended may be counted to the next run, or come after the report. Two states that differ only in the order of their fields are one state.

## Running two operations at the same time

`checkInterleavings` reads two machines. Where the question is whether the code itself is safe when two of its operations overlap (two people receive one delivery, a payment is made while it is cancelled), `checkConcurrency(subject, { operations })` runs the code and needs no model: whatever overlaps, the end has to be one that running the two one after the other gives.

```ts
import { checkConcurrency } from "@toiroakr/chisel/verification";

const report = await checkConcurrency({
  open: async () => {                                  // a world of its own for one run
    const db = await databaseFromTemplate();           // such as PostgreSQL's `create database … template …`
    const clients = { first: await db.connect(), second: await db.connect() };
    return {
      // each statement goes through `step`, which holds the operation before it until its turn
      run: (operation: (db: Db) => Promise<unknown>, step, side) => // the type is what `operations` are checked against
        operation({ query: (sql, values) => step(sql, () => clients[side].query(sql, values)) }),
      waiting: side => db.waitsForLock(clients[side]), // wait_event_type = 'Lock' in pg_stat_activity
      read: () => db.allRows(),                        // plain data, without times of writing
      close: () => db.drop(),
    };
  },
}, {
  operations: { receive: db => receive(db, "D1"), cancel: db => cancel(db, "D1") },
  generated: /[0-9a-f]{8}(-[0-9a-f]{4}){3}-[0-9a-f]{12}/, // ids each run makes anew
});
```

Every pair of operations is tried, each with itself too (`pairs` names fewer). One of the two is held before a step while the other runs to its end, or as far as a lock lets it, for each step of either. The orders are chosen and not left to chance, so a mistake is found every time and at a named place: `With cancel run while receive was held before its step 3 (update "Delivery" …), the state is one neither serial order ends in: it differs at $.Delivery[0].status`. `kind` is `state` where no order of the operations that did not throw ends so, `answer` where the state is right and what the operations answered or threw is not, and `stuck` where each waits for the other for ever, or one goes on for ever after the other has ended. `failures` holds the first of each kind for each pair, `alike` how many more orders failed so, and `report.pairs` what was tried; `refused` there names an operation that threw in both serial orders, of which little was tried.

An operation that waits by trying again and again (`nowait` or `pg_try_advisory_lock` in a loop) gives way to the other once it has begun more than twice the steps it has in a serial order, and 20. A lock the database waits for is seen through `waiting` alone.

The store has to be a real one with a connection for each side. An in-memory database behind one connection runs the operations one after the other, and nothing is found.

`accepts: ({ kind, answers, state }) => boolean` takes an end as intended, such as the second of two alike refused by a unique index with the database's own error. `generated` names texts that differ from run to run: they are compared by what refers to what, and lists of objects without their order (where too many of them are alike in all else, the check is `undetermined`). Anything else that differs, such as a time or a number from a sequence, `read` and `run` leave out; the first serial order is run twice, and one that ends apart is refused with the places it differs at. `parallel` opens several worlds at once, `maxOrders` (10000 by default) bounds the orders and reaching it is `undetermined`, and `stepTimeout` (10 seconds) is how long a step may take without `waiting` saying that it waits.

It tries two operations at a time, with one switch made on purpose, between two steps: an operation put through `step` as a whole is never held, and a check that held none is `undetermined`. A mistake that takes three operations or two switches is not found, nor one in a start state nobody wrote.

## Holding a mock to the service it stands in for

`replayMachine` holds code to a model, so what the model gets wrong about a real service passes. Where the service itself can be called, run it once, keep what it did, and hold the mock to that. The machine then only says which commands to try, never what is right:

```ts
import { coveringSequences, recordRuns, replayRecording } from "@toiroakr/chisel/verification";

const { status, sequences } = coveringSequences(accounts, { maxLength: 50 });        // every command in every state, with few commands
const recording = await recordRuns(sequences, realService);                         // rarely, with credentials
writeFileSync("accounts.recording.json", JSON.stringify(recording));
await replayRecording(JSON.parse(readFileSync("accounts.recording.json", "utf8")), mock); // in every test run
```

`coveringSequences(machine, { where, maxLength, maxStates })` goes on from the state it is in, where `replayMachine` goes back to a start before each command, so a slow service is called little more than once for each pair of a state and a command, and reset once for each sequence. `status` is `undetermined`, with a `reason`, where a limit cut the search. Every effect succeeds; no fault is injected.

A subject is `reset(state)`, `run(command)` and `read()`, the same for the service and the mock. `recordRuns` keeps what `run` answers, that it threw, and what `read` shows after each command. All of it must be plain data that JSON writes as it is, and values that differ from run to run, such as a generated ID or the time, must be left out or named by the subject.

`replayRecording` lists every difference in `failures`. Where the answers differ and the states agree, it goes on; once the states differ, the rest of that sequence says nothing and is counted in `unreplayed`, so a smaller `maxLength` hides less and costs more resets. That code throws is compared, its message is not. `passed` means that the mock did what the service did when it was recorded: record again to see that the service has changed.

`recordingOf(traces, { state, command })` makes a recording of the traces of a Quint model (`quint run --mbt --out-itf`, read with `fromItf`), so code is held to that model with no machine written a second time. `state` picks out of a trace's state what `read` shows, and `command` reads a step's `action` and `picks`. Such traces hold only the steps the model takes, not the commands it refuses.

## Vitest matchers

`import "@toiroakr/chisel/vitest"` (once, in a setup file or a test file) adds Vitest matchers that print the reason and the counterexample, one field per line, instead of leaving a report to be read as JSON:

```ts
expect(implementation).toBeVerified();      // or a report from verify(); names the decision, the clause and the input
const report = checkMachine(spec, { mutants });
expect(report).toBeHeld();                  // on failure, the counterexample command by command
expect(report).toKillAllMutants();          // on failure, each surviving mutant and the commands that show the difference

expect(await replayMachine(machine, service)).toHavePassed();  // also followRuns, checkRecovery, checkConcurrency, replayRecording
const sampled = simulateMachine(spec, { runs: 1000 });
expect(sampled).toFindNoViolation();        // a sample never answers `held`, so `toBeHeld` is not for it
expect(sampled).toReachEveryGoal({ atLeast: 10 }); // on failure, the goals too few runs entered
```

`toHavePassed` fails for `undetermined` too, with its reason, and prints the first failure whole and the reasons of a few more. `toReachEveryGoal` reads the goals a specification declares in `reaches`, from any report that lists them; `atLeast` counts runs, which only `simulateMachine` and `followRuns` draw. Both throw for a promise, so a forgotten `await` does not pass.

`toKillAllMutants` counts a mutant as killed only when a property fails: a gap, an `equivalent` mutant (the replacement changed nothing, so it was probably written wrong) and an `undetermined` one (a limit cut the search) all fail it, each with what it means; an accepted gap is the caller's own decision and is left out, and a report with no mutants fails rather than passing for nothing. So `.not.toKillAllMutants()` passes for `undetermined` and for a report with no mutants as well as for a surviving mutant, and `.not.toBeVerified()` passes for `undetermined` as well as `refuted`. Counterexamples write Temporal values, Maps, Sets, bigints and `-0`, and mark a cycle as `[Circular]`. In Vitest, put `import "@toiroakr/chisel/vitest"` in a file listed under `setupFiles` of `vitest.config.ts`. The plain functions the matchers are made of (`whyNotVerified`, `whyMachineBroken`, `whyMutantsSurvived`, `survivingMutants`, `whyNotPassed`, `whyViolated`, `whyNotReached`) are in `@toiroakr/chisel/matchers`, for another test runner. Vitest 5 or later is an optional peer dependency, needed only for the `vitest` entry (its matcher types are declared as Vitest 5 does, which an earlier Vitest's types do not merge with).

## What each kind of failure is reported as

| What went wrong | Where it shows | Reported as |
| --- | --- | --- |
| The model breaks a law (an invariant, a transition law, a deadlock) | `checkMachine`, `simulateMachine`, `explore` | `status: "broken"` with the shortest `counterexample` and its `reason` (`Invariant shipped only when paid failed`); `checkMachine` lists one for each law with `counterexamples: "each law"` |
| An effect failed, or the process died after an effect | `driveMachine` in production; `checkMachine` and `replayMachine` explore them (`crashes: true` for deaths) | the command ends in the effect's `failure` state; `driveMachine` lists the error in `failures` and does not throw; `replayMachine` passes it as `faults` to `run` |
| A command or state outside its schema | `perform`, `runMachine`, `driveMachine` | a thrown `SpecificationError` that names the path (`Command: $.type: Expected one of pay, ship`); the machine is never run |
| An exception thrown by the host code | the subject's `run` under `replayMachine` | `status: "failed"` (`pay threw "boom" although the machine runs it`), unless a `requires` is false there, `mayThrow` allows it or a fault was injected; `reset` and `read` are not caught |
| Something that could not be decided (a limit, a trace that is not about this machine) | any check | `status: "undetermined"`, never `held` or `broken` |

A business refusal is none of these: the model answers it as a result case or a state, so it is data the model checks, not a failure.

A report is a union on its `status`, so what a failed check found is there once the status is read: after `if (report.status === "broken")` the report of `checkMachine`, `simulateMachine`, `checkInterleavings` or `explore` holds its `counterexample` and that of `checkRefinement` its `failure`, and after `report.status === "failed"` the report of `replayMachine` holds its `failure`, with no `!` and no second check. Under any other status the fields are optional as before. The fields themselves are declared by `MachineReportFields` (and `SimulationReportFields`, `InterleavingReportFields`, `RefinementReportFields`, `MachineReplayReportFields`, `ExploreReportFields`), which is what an interface of your own extends, since an interface cannot extend a union.

## Property-based tests

Run `npm exec -- vitest run test/codec.property.test.ts` to check exact integer and rational JSON codecs, optional fields, and state-key interning with fast-check. Failing runs report a seed and shrink path for reproduction.

Additional generated properties in `test/execution.property.test.ts` cover exact arithmetic and rounding, runtime invariants, structural equality, literal generation, and finite-machine execution and counterexample replay. They run as part of the normal test suite.
