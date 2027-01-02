# State machines

Write a machine, state its laws, search or sample its states, and run it in production. [All guides](../../README.md#guides).

## One reducer for runtime and exhaustive checking

For a finite command domain, `machine` uses one expression for both runtime state updates and exhaustive reachability checking. Commands emitted by a transition run through that same reducer in order. The returned state is yours to persist wherever you choose. Import the execution API from `@toiroakr/chisel/runtime`; put verification properties in a separate module importing `@toiroakr/chisel/verification`. This keeps invariant definitions, model checking, TLA+ translation, and the Manyan checker and Lean proofs out of the production import graph. `/runtime` is the method-based runtime (it also exports the behavior runtime described above, with the methods); the previous combined API is available from `/full`.

```ts
import * as c from "@toiroakr/chisel/runtime";

const State = c.int().min(0).max(2);
const Command = c.enum(["go", "finish"] as const);
export const workflow = c.machine("two steps", {
  state: State,
  command: Command,
  initial: [0],
  update: (state, command) => ({
    state: c.choose(state.$lt(2), state.$plus(1), state),
    commands: c.choose(command.$eq("go"), ["finish"], []),
  }),
});

c.runMachine(workflow, 0, "go"); // { state: 2, steps: [go: 0→1, finish: 1→2] }
```

An update keeps the fields it does not name when it spreads the state: `{ state: { ...state, phase: "paid" } }` is read as the update that lists every other field of the state schema (a machine whose state is a sum cannot spread it, since its fields depend on the case). An object the state holds spreads the same way, `{ ...state, inner: { ...state.inner, done: true } }` bringing the fields `inner` declares, and so does a command that is an object. Anything else has no fixed fields to bring, so `c.machine` refuses its spread where it is written rather than let it bring nothing: `Machine deploy spreads state.byName, but it is a record, whose keys are not fixed: …`, and likewise for a list, a sum, a value that may be left out, a field under one of those and a value that is no object. What a builder is handed spreads as well: the case `c.matchValue` settled (`some: doc => ({ ...doc, status: "active" })`, its discriminant included), the value `c.bind` binds, the element and accumulator of `c.map` and `c.fold`, and an element picked with `$at`; one that has no fixed fields is refused alike (`matchValue spreads some.lines, but it is a list, …`). A field the state schema marks optional is read like any other, so the TLA+ translation reports `undetermined` for a state that leaves it out. A condition written where a value is expected is read as the boolean it holds as, so a `boolean` field takes `{ big: state.a.$gte(2) }` without `c.choose(…, true, false)`, wherever in the update it stands, a `c.cond` branch included. The other way round, a `boolean` field given as it stands to `c.not`, `c.and`, `c.or`, `c.implies`, `c.iff` or `c.choose` is the condition that it is true: `c.or(state.paid, state.waived)` is `c.or(state.paid.$eq(true), state.waived.$eq(true))`. The methods of a condition read it the same way: `state.exists.$eq(true).$and(state.owned)`, `….$or(state.waived)`, and `state.steps.$all(step => step.done)` for what `$all` and `$any` hold of each element. `c.ite` and `c.cond` still take conditions only.

A whole list, record, object or sum is compared with `$eq` and `$ne`, with another place or with a value written out: `state.lines.$eq([])`, `state.payload.$eq(command.payload)`, `state.doc.$eq({ is: "none" })`. Two objects are equal when they hold the same fields, in any order. A value that holds a place (`{ ...state.now, count: 1 }`, `[state.now]`) is refused, since the place in it would not be read: compare its parts. A law may answer an expression, `c.matchValue(Doc, state.doc, { none: () => true, some: doc => doc.line.count.$lte(1) })`, whose cases are conditions or booleans as they stand, without `c.choose(…, true, false)`.

An update says that it refuses a command by writing the reason in place of a state: `c.choose(state.status.$eq("open"), { state: { ...state, status: "paid" } }, { refused: "only an open order is paid" })`. The state stays as it was and nothing is performed or emitted, so every check reads it as `{ state }`, but the step `runMachine` and `driveMachine` return carries `refused` with the reason, which a command accepted without changing anything does not. `replayMachine` then holds the code to it: `run` must throw where the machine refuses the command it replays, and may not where the machine takes it. Code that answers a refusal instead of throwing is compared through `answers`, which is handed `refused` (`answers: ({ refused }) => refused === undefined ? { ok: true } : { ok: false, reason: refused }`).

The reason is a text or an expression that answers one, read in the state and the command it refuses: `{ refused: c.concat("a payment that is ", state.status, " is not cancelled") }`. Code that asks before it writes takes `c.decideMachine(machine, state, command)`, which answers `{ accepted: true, state, events, steps }` or `{ accepted: false, reason }` (`events` are [what the command records](#recording-what-a-command-did)):

```ts
const decided = c.decideMachine(payment, current, { op: "settle", target });
if (!decided.accepted) throw new Error(decided.reason);
await save(decided.state);
```

It performs nothing, so it throws for a command that performs effects, which `driveMachine` runs.

The state and the command of a machine are the ones its `state` and `command` schemas declare, never what `initial` or `update` happen to write. A field declared `c.enum(["new", "paid"])` is `"new" | "paid"` in the machine's type, in what `runMachine` answers and in the subject `replayMachine` takes, so a service typed by `c.Infer<typeof State>` fits; `{ ...state, status: "paid" }`, `c.choose(…, "paid", "new")`, a `c.cond` between them and an emitted `["finish"]` are read as those values with no `as const`, and a start or an update writing a value the schema does not declare does not compile. An `update`, or a function of `initialFrom.derive`, that names no parameter is the exception: TypeScript reads it before the schemas, so name the parameter even where it is unused (`_state => ({ state: … })`). The whole update may be a choice as well: `c.choose(command.type.$eq("pay"), { state: { ...state, paid: true } }, { effects: [c.effect("ship", { ...state, shipped: true })] })` takes a state in one branch and effects in the other, as `c.cond` and a `c.bind` around either do. A helper that writes one branch of an update returns `c.WrittenUpdate<State, Command>`, the type `update` answers: `const paid = (state: c.TermOf<State>): c.WrittenUpdate<State, Command> => ({ state: { ...state, paid: true } })`. The helper's answer may be wrapped in `c.bind` or `c.matchValue` as it stands. A condition may be written wherever a template holds a boolean, in an update, in what `c.bind` or `model` answers and in a function of `initialFrom.derive`: `{ ...state, late: state.day.$gt(state.due) }` writes whether it holds.

An update that builds its conditions in a loop can join them with `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite`, which take `true` and `false` as well as a rule and fold them away (`c.and(true, x)` is `x`, `c.or(true, x)` is `true`). Given only rules, `c.and`, `c.or`, `c.not`, `c.implies` and `c.iff` answer a rule, so `clause.always("…", (read, answer) => c.iff(left, right))` needs no cast; with a `true` or `false` on either side the answer may be a boolean, which `clause.always` refuses. `c.choose` with a constant condition answers the branch it picks. A value chosen with `c.choose` or `c.cond` is compared as a place is, with `$eq`, `$ne` and, where its type is ordered, `$lt`, `$lte`, `$gt` and `$gte`: `c.choose(state.lock.$ne("none"), state.lock, state.config).$ne("none")` is the choice between the comparisons of its branches, `(lock != "none" and lock != "none") or (not lock != "none" and config != "none")`, a rule like any other, and a place takes a chosen value on its other side (`state.limit.$gte(chosen)`), as a chosen value takes another. Each branch is a place or a value written there, a branch that is a value settling its comparison at once. A value the model computes (`c.arithmetic`, `c.concat`, a `c.bind`) is no place, so comparing one, or a choice one of whose branches is one, is refused where it is written, saying what to write: `What add answers is a value the model computes, not a place, so it is not compared as it stands: bind it and compare what is bound, c.bind(schema, value, bound => … bound.$eq(…) …)`; so is a choice whose branches would be compared more than 256 times. `c.Chosen<T>` names what such a choice answers. In the package root, where a comparison is `eq(a, b)` of places and values, write the choice between the comparisons, `choose(condition, eq(a, x), eq(b, x))`. A `c.choose` between conditions or booleans is itself a condition, `(c and p) or (not c and q)`, so it may stand where a condition is expected: as the condition of another `c.choose`, or an argument of `c.and`, `c.or`, `c.not`, `c.implies`, `c.iff` and `c.ite` (`c.choose(c.choose(x.$eq(true), y.$eq(true), y.$eq(false)), yes, no)` takes `yes` where `x` and `y` agree). `c.cond` and `c.select` take one as a condition too; the methods of a rule (`$and`, `$or`) do not, so write those with `c.and` and `c.or`. Whatever is no condition is refused where it is written, never held as one that silently fails: `$and`, `$or`, what `$all` and `$any` answer for an element, `refine`, an `ensures` clause and the condition of `c.choose` throw for a boolean, a `c.choose`, `undefined` or any other value (`$and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not true: c.and, c.or and c.not also take a boolean and a choose between conditions`). In the package root a place given as a condition throws when the rule is first held (`$.ok is a place, not a condition: write eq(place, true)`). A branch that is neither a condition nor a boolean is refused where it is written, a place of the input among them (write `.$eq(true)`), and so is a choose nested so deep that its premise, which stands in both halves of the condition it becomes, would be written more than 256 times. The package root and `/full` read it alike. `c.ite` also chooses between two records of booleans field by field, `c.cond([[when, result], …], otherwise)` answers the result of the first condition that holds. `c.cond` builds a model expression, so to choose among booleans, rules and records of them nested to any depth, such as one record of flags per table, use `c.select([[when, flags], …], otherwise)`, which chooses every field the way a chain of `c.ite` would. A state with one entry per name is declared with `c.fields(["A", "B"], schema)`: the names are kept in the type (`Record<"A" | "B", T>`; a list typed as an array of names, which may hold only some of them, gives optional entries, and a name that a term reads as its operator, such as `$length`, is refused), so `state.tables.A.here` is a typed term, `c.Infer` gives the state of a trace without a hand-written interface, and a list in it is read by a position the state holds with `$at`. Where the entries have different schemas, `c.fields({ [name]: schema, … })` takes a shape whose names are decided at run time, read with `c.at(state, "table", "here")`, which gives a term that compares with a value or another field.

A set of a few known names is `c.set(["read", "write", "admin"])`. Its value is an object with a boolean for each name, so it needs nothing of its own in a check, a TLA+ or Lean translation or JSON, and a machine's start draws every set as often as another. What is asked of the whole set is asked of the schema, which knows the names:

```ts
const Roles = c.set(["read", "write", "admin"]);

Roles.of("read");                                   // { read: true, write: false, admin: false }
Roles.union(state.held, state.asked);               // also intersection and difference: a set, as an update writes one
Roles.where(name => state.role.$eq(name));          // the names a condition holds for
Roles.isSubset(state.held, Roles.of("read", "write")); // also isSame, isEmpty and has(set, "read"): a condition
Roles.every(state.held, name => Roles.has(state.asked, name)); // also some
```

A set is taken from a place of the state, from one of these, or from an object written with a condition for each name. A value the model computes, such as a `c.choose` between sets, is bound with `c.bind` first.

Where a command may hold only a few combinations of its fields, name them: `c.among(schema, values)` is the schema held to those values.

```ts
const Line = c.object({ item: c.int(), unit: c.enum(["box", "piece"]), quantity: c.int() });
const Listed = c.among(Line, [{ item: 1, unit: "box", quantity: 2 }, { item: 2, unit: "piece", quantity: 1 }]);
const Command = c.variants("type", { create: c.object({ lines: c.array(Listed).max(2) }), close: c.object({}) }); // 7 lists of lines, and close
```

A search lists those values and no others, so `item` and `quantity` need no bounds and the product of the fields counts against no limit. The type stays that of the schema, and a value the schema refuses is refused where it is written. A date or date-time named by itself is not listed whole, since the same date of another calendar equals it; name the object that holds it instead.

In a separate `workflow.spec.ts` file used by CI:

```ts
import { invariant, specifyMachine, checkMachine } from "@toiroakr/chisel/verification";
import { workflow } from "./workflow.js";

export const specification = specifyMachine(workflow, {
  invariants: [invariant<number>("at most two", state => state.$lte(2))],
});
checkMachine(specification); // { status: "held", states: 3, transitions: 6 }
```

A machine that production runs takes any id and any amount, which no search can list. Declare it over those, once, and let the checks choose the values: `simulateMachine(specification, { runs: 1000 })` (`chisel model-check --simulate --runs 1000`) runs the machine as it is declared and draws each id and amount from

- the constants the update and the laws write, and their neighbours, so a rule that turns at 1,000,000 is run at 999,999, 1,000,000 and 1,000,001;
- a wide range at random;
- the state the command is run in: a value it holds, the sum or difference of two, a whole object it holds, so a payment of exactly what is left is met;
- the place where the machine's answer changes, found by halving the range between two amounts it answers differently, so a limit worked out by a multiplication is met too.

Half the runs leave some commands out, so a list grows that a run of every command would keep short. Sampling proves nothing, so the answer is `broken` or `undetermined`, never `held`, and `report.tried` says what the runs looked at: how often each command was taken and how often it changed nothing, how many different values each field had with the least and the greatest, and the longest each list of the state became. The reason names the commands no run had the machine take. `checkMachine` also reads the constants of the update where it cannot list the commands. For a claim over every value use `proveMachine(specification, { backend: "lean" })`, which reads integers and records as declared and names what it cannot read.

[`examples/order-machine.ts`](../../examples/order-machine.ts) shows a typed order workflow with `submit`, internal `allocate`, and `receive` commands. [`examples/order-machine.spec.ts`](../../examples/order-machine.spec.ts) declares its invariant and transition property. `runMachine` returns each intermediate step, while `checkMachine` checks every command from every reachable state. A receipt before issuance or beyond the ordered quantity intentionally leaves the state unchanged; the invariant checks state safety rather than command acceptance.

A list is indexed by a value of the state with `$at`: `state.steps.$at(state.i).done.$eq(true)` reads the element at `i` (a field, `$length()` and the comparisons work on it, in an update, an invariant or a goal), where a constant index, `state.steps[0]`, only names the first one. A machine that walks a list by a position in its state no longer needs one branch per index, and `checkMachine` answers as the machine written with one branch per index does. An index outside the list reads as absent, exactly as a constant index does: a comparison with it holds, and a value written into a required field of the next state fails the schema (an optional field accepts the absent value; `$.flag: Expected a boolean`, so `checkMachine` is `broken` with that reason; `runMachine` throws it). The index operator, `state.steps[state.i]`, cannot be typed (TypeScript takes no object as an index) and now throws `A list is indexed by a term with $at(index)` instead of `Cannot convert object to primitive value`. `$at` is for machines (it is registered by `machine`, `invariant`, `transition` and `requires`); `checkMachineTla` translates it to a sequence selection, `steps[i + 1]`, guarded by `i \in Int /\ 0 <= i /\ i < Len(steps)` so that an index outside the list holds as it does in TypeScript (`proveMachine` can check small exhaustively enumerable domains with Manyan), for a list that is always present whose elements are integers, booleans, strings or enums (or objects with such fields), and answer `undetermined` naming the element otherwise. The Lean proof (`proveMachine(specification, { backend: "lean" })`) reads a list as a `List` and would need an `Option` for an index outside it, so it answers `undetermined`, naming `the element of $.state.steps picked by an index`. See [`docs/array-index.md`](https://github.com/toiroakr/chisel/blob/main/docs/array-index.md).

For a machine whose commands or states are too many to enumerate, `simulateMachine(specification, { runs, steps, seed })` (also `chisel model-check <file> --simulate [--seed N] [--runs N] [--steps N]`; `--seed` alone turns it on) samples random command sequences from the starting states with a seeded random source, checking the invariants, transitions and `requires` after every command, with each effect failing (and, with `crashes`, the process dying) at random with chance `faultRate` (default 0.2). It answers `broken` with the sequence that violated a property, or `undetermined` with a `reason` that starts `sampled N runs, no violation` (and says what cut a run short, such as a limit, when one did), and never `held`, since sampling proves nothing. A walk is long and the violation needs only some of its commands, so `simulateMachine` then shrinks the trace: it drops commands from it one at a time and then two at a time, replaying each candidate from the start state (each command keeps the effect failures and deaths it drew), and keeps a drop when the replay breaks with the same `reason`, not merely the same invariant (a failed effect or a death that causes it is part of the reason). It repeats until nothing more can be dropped. A counter that must stay below 3, walked for 50 commands, reports `["inc", "inc", "inc"]` instead of the twelve commands the walk drew; the report says `shrunk: { from: 12, to: 3 }` (`chisel model-check --simulate` prints `shrunk from 12 to 3 commands`), and has no `shrunk` where the trace could not be cut. `shrink: false` keeps the walk as drawn; `shrinkLimit` (default 10000) caps the replays, and a search it cut off says `exhausted: true`, since a shorter trace may then exist. The shrunk trace is a run the machine can take, but it is the shortest only among those the search tried (a local minimum), not the shortest there is: `checkMachine` finds that one, and its counterexample is never shrunk. Both reports carry `Use seed=<n> to reproduce`: the same seed (default 1) draws the same runs, so the same trace. A machine that declares `reaches` or `terminal` is sampled for them too. A walk that is in a state a goal holds in (the start state, or the state after any step of a command) makes that goal `reached`: the report's `reached` lists each goal with the commands of the walk that got there (the walk's own prefix, not shrunk). Each goal also carries `observedIn`, how many of the `runs` walks entered it in some state (once per walk, however many of its states held), which `--simulate` prints as `entered in N of M runs`; Quint's `--witnesses` reports the same rate. `collect: "reached"` also lists, as `traces`, the trace of every walk that entered the goal (one per walk, not shrunk), so one simulation gives all the runs that reach a goal instead of one run per seed. Each trace is kept in memory, so the cost grows with `runs` times `steps`, and a walk that breaks a property ends the sampling, so only the walks up to it are listed. `seed` may be a string: it is folded into the 32-bit seed (FNV-1a), the same string drawing the same runs, and the report says `Use seed="<text>" to reproduce`. A goal no walk entered is `undetermined`, never `unreached`, and `reached` is absent where the machine declares no goal, so the report is as before. With `terminal`, a walk that is in a state that is not terminal, where no command run with every effect succeeding changes the state, is `broken` with the commands to it (`Stuck in a state that is not terminal: no command changes it`, shrunk like any other counterexample). That is claimed only when every command of the schema was enumerated: where `domainLimit` cut the commands short a command not listed might be the way out, so the state is not called stuck and the reason says so. Use `checkMachine` where the state space is finite and `proveMachine` where it is not; use the simulation to look for a counterexample in either.

`traces: n` (`--traces n`) keeps the first `n` runs that broke nothing, each with its start, commands and steps, in the report's `traces`: inputs for a test of the code the machine describes, as `quint run --n-traces` gives. With `--out-itf <file>` `model-check --simulate` writes them, and the counterexample if there is one, as ITF (`--mbt` adds the command taken), and `toItf(trace, { status: "ok" })` does so from code. Most commands of a large machine are refused in most states, so a run drawn at random is mostly steps that do nothing. `draw: "accepted"` (`--draw accepted`) still checks such a command but does not make it a step: another is drawn in its place, until none is left and the run ends. A command is refused where the update writes `refused`; for a machine that writes none, it is one that runs no effect and leaves the state as it was.

`requires` in `specifyMachine` states, per command, the states and commands in which the command is meant to change the state (`requires: { allocate: order => order.phase.$eq("approved") }`). `checkMachine` is `broken` when a step changes the state although its precondition is false, or leaves the state unchanged although it holds, and the counterexample is the shortest command sequence that reaches such a step. A command without an entry is not held to one. It is a law about the model, in both directions; to say only that the code under `replayMachine` may refuse a command somewhere, give that check `mayThrow` instead.

`checkMachine` draws each command field from its domain's borders and constants; where that domain is too wide to list (an `int` from 0 to 1e9), it also draws the numbers the machine's invariants, transitions, preconditions and goals compare with, and each such number's distance from a number a start state holds (the value minus it, the value plus it, and it minus the value), at most an eighth of `domainLimit` of them and only where the plain domain is not already exhaustive, so one command can carry the state to a value a law names (`x != 123456789` is broken by the single command `123456789` from a start of 0, and by `123455789` from a start of 1000). A violation found this way is a run of the machine as written. A violation that needs several commands to add up to the value, or a value no law names, is still not drawn, and the search answers `undetermined`, never `held`.

`terminal` in `specifyMachine` (`terminal: order => order.phase.$eq("closed")`) names the states the machine may rest in. With it, `checkMachine` reports as `broken` a reachable state that is not terminal and in which no command changes the state, with the shortest commands to it: an order that can be `approved` but has no `cancel` from `approved` is stuck there, and adding `cancel` makes the machine `held`. A command changes the state when the run in which every effect succeeds ends in another state (a run with a failed effect or a dying process is a fault, not a way out); the state is judged as it settles, after the commands a command emits. A stuck state is reported only when every command was enumerated and every run read to the end; a cut-off search (`domainLimit`, `maxCommands`, `maxOutcomes`, `maxDepth`, `maxStates`) is `undetermined`, never `held`. Without `terminal` nothing changes. It belongs to `checkMachine` only: `checkMachineTla` throws, because TLC's deadlock check cannot say it (the translated `Next` can always repeat the state, so `CHECK_DEADLOCK TRUE` on a machine with a stuck state reports no error), and `--engine tla` refuses it, as it does `reaches`; `simulateMachine` (`--simulate`) samples it, see above.

`liveness` in `specifyMachine` states that something eventually happens (`leadsTo` comes from `@toiroakr/chisel/verification`, and takes the state type as `reach` does): `liveness: [leadsTo<{ phase: "submitted" | "paid" }>("a submitted order is paid", order => order.phase.$eq("submitted"), order => order.phase.$eq("paid"))]` says that whenever the premise holds, the conclusion holds then or later. Invariants cannot say it, since a retry loop after a failed effect breaks none of them. `checkMachine` looks, in the graph of the settled states it explored, for a lasso: the commands to a state where the premise holds and the conclusion does not, then commands that repeat forever without the conclusion holding. It reports `broken` with that as the counterexample, whose `loop` is the index of the command where the repeated part begins and whose `reason` says that the repeated commands leave the state as it is where that is so (a command nobody is made to run, or an effect that keeps failing). Without a fairness assumption such a run always exists, as in Quint, where `leadsTo` on a retry example is violated by `State 2: Stuttering`, so `fair: ["retry"]` names the commands (by tag) that a run may not put off forever: a run in which a fair command could change the state with every effect succeeding in each state of the repeated part, and never does, is not a counterexample. The retry of a charge that can fail forever is `broken` without `fair` and `held` with it; an order that can also be cancelled while submitted stays `broken` however `fair` is stated, because `cancel` leads away from `paid`. `strongFair: ["fire"]` states strong fairness: a command that is enabled again and again, even if it is disabled in between, must run again and again. A gate that a lamp toggling on and off keeps from firing (`fire` works only while the lamp is on) is `broken` under `fair: ["toggle", "fire"]`, since the run that toggles forever disables `fire` in every other state, and `held` under `fair: ["toggle"], strongFair: ["fire"]`. `orKeep` is not offered. Only settled states are read (after the commands a command emits), as for `terminal`. A search cut off by `maxStates`, `maxDepth`, `maxCommands`, `maxOutcomes` or `domainLimit` that found no lasso is `undetermined`, never `held`; a lasso found in the explored part is real and is reported, except that where `domainLimit` cut the command enumeration short only `always` is still checked (a finite run is real whatever commands were left out), and `leadsTo`, `eventually` and `infinitelyOften` are `undetermined`. Three more formulas take one predicate each and are read on the same graph of settled states: `always("at most 3", n => n.$lte(3))` holds in every settled state, and breaks with the commands to the first state that does not hold it (a finite run, so the counterexample has no `loop`); `eventually("reaches 3", n => n.$eq(3))` holds when every run from an initial state reaches a state that holds it, and breaks with a lasso that stays where it does not (a stuttering run is one, so it needs `fair`); `infinitelyOften("the lamp is on", s => s.on.$eq(true))` holds when every run from an initial state holds it again and again, and breaks with a lasso whose repeated part never holds it, the commands before it free to pass through states that do. When a lasso exists only because nothing makes a command run, the `reason` names the declaration that removes it: `it holds if retry is declared in fair (weak fairness)`, or `... in strongFair (strong fairness), weak fairness is not enough` where only strong fairness does. `always` reads only the settled states, so it differs from `invariant`, which is held on every state a command passes through. `checkMachineTla` and `simulateMachine` refuse a machine that declares `liveness` (any of the four formulas), and `model-check` refuses `--engine tla` and `--simulate` while a liveness property is still selected (`--only` / `--except` that leave only invariants, transitions or goals pass the machine on without it): the TLA+ translation runs the commands a command emits as steps of their own, so a state predicate there is also read between a command and the commands it emits (a machine whose `a` sets `n` to 1 and emits `b`, which sets 2, is `broken` for the invariant `n != 1` in `checkMachineTla`, while `leadsTo(n == 1, n == 0)` is `held` in `checkMachine`, which reads only the settled `n = 2`), so a temporal property over that graph would answer a different question. `proveMachine` does not read it either.

`checkMachine` ends at the first violation it finds, which is a shortest one, so a second broken law shows only once the first is fixed. `checkMachine(specification, { counterexamples: "each law" })` goes on instead, through the states that broke a law, and lists in `report.counterexamples` the shortest run that breaks each law: each invariant, each transition law, each half of each command's precondition (`changed the state although its precondition was false`, `left the state unchanged although its precondition held`), the terminal states, each liveness formula, and each command the machine itself fails on. `counterexamples: "each state"` lists the shortest run to each state that breaks a law (for a transition law or a precondition, each step that does), so every kind of breaking state is read off one search, where the alternative was to weaken the invariant by the state just found and check again. `report.counterexample` is the first of them, in the order the search met them. `maxCounterexamples` (default 100) bounds the list: where a run was found that the list has no room for, the search stops and `reason` says `Reached maxCounterexamples (100); the search stopped there`. The states and transitions counted are those of the whole search, a run listed later may pass through a state that already broke another law, the starts are searched in one queue (no start groups, so `chisel model-check --jobs` gains nothing), and a machine that holds answers the same report with or without the option. `chisel model-check <file> --counterexamples each-law` (or `each-state`, with `--max-counterexamples N`) prints each. The multi-counterexample CLI modes are not supported for specifications declaring interleavings; with either multi-counterexample mode, sampled starts are searched in one queue with a global counterexample and state budget. Without collection, each sampled start is searched separately with its own search limits.

`checkMachine(specification, { where: ({ state, command }) => boolean })` searches some of the steps only: a step it answers `false` for is left out, and so is every state only such steps lead to, as `replayMachine` reads its `where`. `where: ({ command }) => command.type === "deploy"` with `terminal` asks whether a state is ever left by `deploy` alone (`Stuck in a state that is not terminal: no command that where leaves in changes it`), with no second machine over a smaller command schema, and `where: ({ state, command }) => !(state.b && command.type === "setC")` leaves one known violation out so the rest is checked. The laws are held over the steps left in, and `report.leftOut` counts the others, so `held` says nothing of them. An unfound `reaches` goal is `undetermined` when `where` actually excluded a step; if it excluded none and the exhaustive search ended, the goal is `unreached`. It is not used with `mutate`, `mutants`, `slice` or a declared `symmetry`, and it has no CLI flag, being a function.

`chisel docs <file>` writes Markdown for each machine specification the file exports (`--name` picks one): the state as a table of fields with their type, the values they allow (an enum's values with their `labels`, the bounds of the field's own refinements, and those written on an object or sum) and their `describe` text, the initial states (at most 50, the first ones, then a line with how many it left out and the total, since a machine may list hundreds of thousands), each command with its fields and its `requires` precondition, then the invariants, transitions, goals and liveness properties of the specification by name with their conditions and `description`/`authority`/`limits` notes, the terminal condition, and the names of the commands declared fair or strongly fair (names only). It reads only what the declarations already hold, adds no field to a specification, lists nothing the machine does not declare, and a condition that is a model expression rather than a rule is not printed. It is a CLI command and is not part of the library entries; `test/fixtures/order-machine.docs.md` is the page for `examples/order-machine.spec.ts`, and a test compares the output with it. (`chisel doc` is a different command: it explains a diagnostic code.)

`columns` in `specifyMachine` (`columns: ["phase"]`) names the state fields that tell the rows of a table apart. Then `checkMachine` adds `matrix` to its report: for each value of the columns reached and each command, whether the command `changes` the state (`always`, `sometimes` or `never`, over every reachable state that shares those column values) and, where `requires` has an entry, whether its `precondition` holds. `model-check` prints it, and `--json` carries it. For the order workflow, `receive` with one unit in `phase=issued` reads `changes sometimes, precondition sometimes`, since it takes effect only while the ordered quantity has room. A cell no run reached, such as one cut off by `maxCommands`, reads `unknown` rather than `never`. The table lists each command as it is invoked from a state, so a state that exists only between a command and the commands it emits (`approved` in the order workflow) has no row; the precondition of an emitted command is still checked at every step. A `sometimes` that you expected to be `always` or `never` is a row to read. Columns are always chosen by you: a state field with many values (a counter, an id) would give one row per value.

A command that writes to something outside the machine returns `effects` instead of `state`. Each `c.effect(name, stateAfter)` names a write and the state the machine is in once it has succeeded; the state after the command is the one after the last effect, and with no effects the state is unchanged. The expression stays pure: the effect only says what the state would be.

```ts
update: (state, command) => ({
  effects: [
    c.effect("writeLabel", { ...state, label: "in-progress" }),
    c.effect("runScript", { ...state, migrated: true }),
    c.effect("writeLabel", { ...state, label: "checkpoint" }),
  ],
}),
```

`checkMachine` explores both outcomes of every effect. A failed effect stops the command, drops the commands it would have emitted and leaves the state as it was before that effect, so the writes before it stay. Where a failure should leave something else, write it: `c.effect("runScript", after, { failure: state })` rolls the whole command back. Invariants, transition properties and preconditions are held on every outcome, the states a failure leaves are reachable states from which every command is explored (so an invariant such as "a half-finished deploy always has a label `resolve` accepts" is held there too), and a counterexample names the effect that failed (`... failed after runScript failed`). These properties are held on the state each outcome ends in, not on the state between two effects of one command that went on to fail (see `crashes` below), and the checker does not say whether a sequence of commands eventually converges. A command that stopped at a failed effect may have written nothing yet, so a precondition that held is not held against it for leaving the state unchanged. `runMachine(machine, state, command, { fails: effect => effect.name === "runScript" })` follows the machine with the effects you say failed, and each step lists what `performed`; `chisel run-machine ... --fail runScript` does the same. `maxOutcomes` bounds the outcomes explored for one command (default 1000). The TLA+ translation makes each effect a choice between its success and its failure, and `--engine tla` and `prove-machine` read effects the same way.

A process can also die between two effects, and then no failure handling runs. `specifyMachine(machine, { crashes: true })` makes `checkMachine` explore a death before the first effect of each command and after each effect. The state the death leaves is a reachable state from which every command is explored, a death skips the failure handling (a `failure` state names what a failed effect leaves, not what a death leaves, so the writes of the effects already done stay), a death after the last effect loses the commands the command would have emitted, and the commands still queued behind it die with the process, so the state a death leaves is where the next command starts. Take a checkout that reserves stock and then charges the customer, each effect rolling the whole command back when it fails:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { invariant, specifyMachine, checkMachine } from "@toiroakr/chisel/verification";

const checkout = c.machine("checkout", {
  state: c.object({ reserved: c.boolean(), charged: c.boolean() }),
  command: c.enum(["checkout"]), initial: [{ reserved: false, charged: false }],
  update: state => ({
    effects: [
      c.effect("reserve", { reserved: true, charged: state.charged }, { failure: state }),
      c.effect("charge", { reserved: true, charged: true }, { failure: state }),
    ],
  }),
});
const leak = invariant("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
checkMachine(specifyMachine(checkout, { invariants: [leak] }));                       // held
checkMachine(specifyMachine(checkout, { invariants: [leak], crashes: true }));       // broken: checkout died after effect 1 (reserve)
```

A command without effects has no point to die at, and a command that stopped by dying is held to its precondition as a command that stopped at a failed effect is. `runMachine` takes `dies: point => point.completed === 1` to follow such a run, and `chisel run-machine ... --die-after 1` does the same. In TLA+ a death is one more outcome of the command, so `--engine tla` and `prove-machine` read it too.

`checkMachine(specification, { faults: false })` runs each command only with every effect succeeding and the process alive, as `replayMachine` does with the same option. It answers whether the laws hold while nothing fails, which tells a law the plain logic breaks from one only a failure breaks, with no second machine whose commands are written as one step. The report then holds `faults: false`, since `held` says nothing of a run where an effect fails; without the option the report is as before. `chisel model-check <file> --no-faults` does the same.

`runMachineOutcomes(machine, state, command, { crashes })` (from `@toiroakr/chisel/verification`) lists every way one command can end, as the checks explore them: the run where every effect succeeds first, then each run where an effect failed (and, with `crashes: true`, each where the process died), as `{ result }` with the state and the `steps` saying what each `performed`, or `{ error }` where the machine fails on the command. It is the oracle for a harness of your own: what the code may be left in after a command, whatever failed.

## Recording what a command did

Production code that changes a state often writes a row of what happened as well: an event of a history, a journal entry. A machine that declares `event` decides that too. The update writes `events` beside the state, values of that schema, and `decideMachine` answers them for the caller to store:

```ts
const Entry = c.object({ account: c.enum(["cash", "owed", "sales"]), amount: c.int() });
const Recorded = c.variants("type", {
  charged: c.object({ amount: c.int(), entries: c.array(Entry) }),
  spent: c.object({ amount: c.int(), entries: c.array(Entry) }),
});

const card = c.machine("card", {
  state: Card, command: Command, event: Recorded, initial: [{ left: 0 }],
  update: (state, command) => c.matchValue(Command, command, {
    charge: ({ amount }): c.WrittenUpdate<Card, Command, Recorded> => ({
      state: { left: c.arithmetic("add", state.left, amount) },
      events: [{ type: "charged", amount, entries: [{ account: "cash", amount }, { account: "owed", amount: c.arithmetic("subtract", 0, amount) }] }],
    }),
    spend: ({ amount }): c.WrittenUpdate<Card, Command, Recorded> => c.choose(state.left.$gte(amount), {
      state: { left: c.arithmetic("subtract", state.left, amount) },
      events: [{ type: "spent", amount, entries: [{ account: "owed", amount }, { account: "sales", amount: c.arithmetic("subtract", 0, amount) }] }],
    }, { refused: "too little is left" }),
  }),
});

const decided = c.decideMachine(card, current, command);
if (!decided.accepted) throw new Error(decided.reason);
for (const event of decided.events) await insertEvent(event); // in the same transaction as the state
await save(decided.state);
```

The machine writes nothing itself. A refused command records nothing, and `events` left out is none. The events of a command are followed by those of the commands it emits. They are written beside a state only: beside `effects`, which of them succeed decides what happened, so that is refused. An id the database gives is not known yet, so an event that undoes an earlier one names it by what the state holds, such as its place in a list, and the caller, which has the rows, looks the id up.

What is recorded is held to laws of its own, `events` of `specifyMachine`. Each is a condition over one step, `{ before, command, after, events }`:

```ts
const Sum = c.int();
specifyMachine(card, {
  events: {
    "the entries balance": ({ events }) => c.bind(Sum, c.fold(Recorded, Sum, events, 0, (sum, event) =>
      c.fold(Entry, Sum, event.entries, sum, (of, entry) => c.arithmetic("add", of, entry.amount))), sum => sum.$eq(0)),
    "the events rebuild the state": ({ before, after, events }) => c.bind(Card, c.fold(Recorded, Card, events, before, (state, event) =>
      c.matchValue(Recorded, event, {
        charged: ({ amount }) => ({ left: c.arithmetic("add", state.left, amount) }),
        spent: ({ amount }) => ({ left: c.arithmetic("subtract", state.left, amount) }),
      })), rebuilt => rebuilt.$eq(after)),
  },
});
```

The second is the one to write first where the state is read back from its history: an event left out, recorded twice or naming the wrong row breaks it. Unlike a transition law, a law of the events is asked of every step, one that leaves the state as it was or is refused included, so "nothing is recorded where nothing changed" can be said. A law that stops with an error fails, with the error in the reason. `checkMachine` and `simulateMachine` read these laws, and a broken one is a counterexample as any other is; an event its schema refuses stops the command. A change of `mutate` to a guard changes the state and the events together, and a guard written inside an event is changed too. The TLA+ translation, the provers and `checkInterleavings` read the states alone, so they refuse a specification with such laws rather than answer `held` without having read them: hand them `{ ...specification, events: [] }`. `replayMachine` hands `events` to `answers`, so code that returns what it recorded is held to it.

A machine written [with ordinary functions](#a-machine-written-with-ordinary-functions) answers `{ state, events: [...] }` alike, and its laws are `events: { "…": ({ before, command, after, events }) => events.every(…) }`.

## A machine written with ordinary functions

`@toiroakr/chisel/plain` takes the update and the laws as functions of the values themselves. A condition is `===`, `&&` and `?:`, a value that may be absent is an optional field, and TypeScript narrows both:

```ts
import * as c from "@toiroakr/chisel/runtime";
import { checkMachine } from "@toiroakr/chisel/verification";
import { effect, keep, machine, specify } from "@toiroakr/chisel/plain";
import type { Given, Whole } from "@toiroakr/chisel/plain";

const State = c.object({
  status: c.enum(["open", "paid", "shipped"]),
  count: c.int().min(0).max(3),
  note: c.object({ by: c.enum(["a", "b"]) }).optional(),
});
const Command = c.variants("type", { add: c.object({}), pay: c.object({ by: c.enum(["a", "b"]) }), ship: c.object({}) });

const order = machine("order", {
  state: State, command: Command, initial: [{ status: "open", count: 0 }],
  update: (state, command) => {
    switch (command.type) {
      case "add": return state.status === "open" && state.count < 3 ? { state: { ...state, count: state.count + 1 } } : { refused: "not open, or full" };
      case "pay": return state.status === "open" && state.count > 0 ? { state: { ...state, status: "paid", note: { by: command.by } } } : { state };
      case "ship": return state.status === "paid" ? { effects: [effect("send", { ...state, status: "shipped" })] } : { state };
    }
  },
});
export const specification = specify(order, {
  invariants: { "paid has items": state => state.status === "open" || state.count > 0 },
  transitions: { "never fewer": (before, after) => after.count >= before.count },
  reaches: { "is shipped": state => state.status === "shipped" },
  requires: { pay: state => state.status === "open" && state.count > 0 },
  terminal: state => state.status === "shipped",
});
checkMachine(specification, { faults: false });
```

What `machine` answers is a machine and what `specify` answers a specification, so whatever *runs* one takes it: `runMachine`, `checkMachine`, `simulateMachine`, `replayMachine`, `checkInterleavings` and `chisel model-check`. The functions are never read as they stand, so whatever reads a model does not: `proveMachine` is `undetermined`, the TLA+ translation and `mutate` refuse the machine, `stateSpace` gives no advice about it, and `simulateMachine` cannot draw the constants the update compares with, so a rule that turns at exactly 123,457 is likely missed there. [`terms`](#reading-those-functions-as-terms) reads the source of the functions and gives these back, and the `chisel` command reads it by itself where it needs to.

A state handed to a function is frozen, a `Date` in it included, so changing it in place throws. An update answers one of `{ state }`, `{ effects }` and `{ refused }`, and two of them together are an error; `simulateMachine` counts a command nothing came of as one the machine did not take. A law answering anything but `true` or `false` (a `&&` that ended in `undefined`) is an error, not a law that holds. The functions must answer the same for the same values: one that reads the clock or a variable that changes makes the check mean nothing. `liveness`, `conditions` and the notes of a law take terms, as in `specifyMachine`; the other options of `specifyMachine` are passed on as they are.

`{ ...state, step }` carries every other field over without a word, so a field an update forgets to clear still type-checks. To have each field accounted for, write the next state from scratch, in a function returning `Whole<State>`: `keep(state, names)` takes over the fields it names, and a field neither kept nor written, an optional one included, does not compile. Give `keep` its names written out or `as const`: a list whose length the type does not tell may name none.

```ts
const paid = (state: Given<c.Infer<typeof State>>, by: "a" | "b"): Whole<Given<c.Infer<typeof State>>> =>
  ({ ...keep(state, ["count"]), status: "paid", note: { by } }); // without `note`, a type error
```

`initialFrom: { schema, where, state }` draws the starts from a schema of their own: `where` says which draws are taken and `state` makes the start of one. `set(names)` is `c.set` whose operations answer at once, `fields(names, schema)` is `c.fields` whose entries may be left out where `schema` is optional, `each(names, name => value)` builds an object with one value for each name, and `same(a, b)` compares two values by what they hold, a field written as `undefined` being one left out, which `===` does not.

The entry reaches the checks, so keep it out of production code; a machine that production runs is written with `/runtime`.

## Reading those functions as terms

The commands that need the source of a machine written with `/plain` read it themselves, with nothing to set up but Vite 8 as a dependency of the project:

```sh
chisel model-check order.spec.ts --mutate        # one mistake at a time in the source: order.spec.ts:12: > becomes >= in `state.count > 0`
chisel model-check order.spec.ts --engine tla    # and chisel tla, which prints the module
chisel prove-machine order.spec.ts --backend lean   # needs a Lean toolchain: --lean <path> or $CHISEL_LEAN
chisel explain order.spec.ts --mutate
```

(What Lean needs is in [Proving a machine](machine-proofs.md#tla-z3-and-lean).) They print what they assumed where the functions throw (`readAssumes` in `--json`), and stop at the file and line of what they cannot read. `model-check` alone runs the functions as they are. With `--only` or `--except`, only the laws asked for are read. A change of `--mutate` that reaches the same states but may make the functions throw is `undetermined`, since the throw is not searched for.

In code, `terms(specification)` from `@toiroakr/chisel/lift` answers the same specification written with terms, which the proofs, the TLA+ translation and the simulation's choice of constants read. The source comes from a plugin of Vite, so run it in Vitest:

```ts
// vitest.config.ts
import { source } from "@toiroakr/chisel/source";
export default defineConfig({ plugins: [source()] });
```

```ts
import { mutants, terms } from "@toiroakr/chisel/lift";

const { specification: read, assumes } = terms(specification);
await proveMachine(read, { backend: "lean" }); // every obligation of the order above is proved
simulateMachine(read, { runs: 1000 }); // draws the constants the update compares with

for (const { description, specification: changed } of mutants(specification)) {
  if (checkMachine(changed).status !== "broken") console.log(`no law notices: ${description}`);
  // order.ts:12: > becomes >= in `state.count > 0`
}
```

The plugin notes the functions of every file that imports `/plain`; a file of helpers the machine calls is named in `source({ include: ["helpers.ts"] })`. The functions run as they were written. Write `update` and the laws as functions (`update: (state, command) => …`): one written as a method (`update(state, command) { … }`) cannot be noted, and `terms` says so.

`terms` follows each function over a state that stands for any state, taking both sides of a condition that turns on it. Constants, helpers, tables and lists of the program are what the program holds, so `if`, `switch`, `?.`, `??`, destructuring and spreads are read as they run. A list the state holds is walked:

- `for (const line of state.lines)`, `.entries()` and `for (let i = 0; i < list.length; i++)`, with `break`, `continue` and `return` in them, and one loop inside another;
- `map`, `filter`, `flatMap`, `forEach`, `find`, `findLast`, `findIndex`, `some`, `every`, `concat`, `reduce`, `slice`, `at`, `with`, `indexOf`, `join`, `sort`, `toSorted`, `toReversed`, `toSpliced` and a spread anywhere in a list;
- a fixed list of unlike values standing in a list (`[...byId.entries()]`, `state.ids.map((id, at) => [id, at])`), taken apart by `[id, at]` or by its places. One whose places differ from element to element is refused.

JavaScript's own functions are read of a value of the state as they are of any other:

| Of | What is read |
| --- | --- |
| a text | `length`, `trim`, `slice`, `split`, `includes`, `toLowerCase`, `padStart`, `replace`, `localeCompare` and the like, a template, a regular expression (`/^[A-Z]-\d+$/.test(state.code)`), `<` between two texts |
| a list | the methods above, `[...list].sort((a, b) => a.at - b.at)`, `new Set(list)` and `new Map(pairs)` with their methods |
| a record | `record[key]` by any text, `key in record`, `{ ...record, [key]: value }`, `delete`, `Object.keys`, `values`, `entries`, `fromEntries` and `groupBy` |
| a number | `%`, `/`, `Math.floor`, `ceil`, `round`, `trunc`, `abs`, `min`, `max`, a product of two values |
| a decimal, a Temporal value | its methods for arithmetic and comparison |

JavaScript counts a text in UTF-16 units and a rule in characters, and both are read for what they are: `text.length` and `[...text].length`.

What a text, a regular expression or a remainder answers is asked of JavaScript itself when the terms are run, so the terms hold no second account of it; sorting, sets and maps are read from a text of them written in JavaScript, held to the methods themselves by tests. A comparison handed to `sort` must order what it compares. A loop whose end turns on a number of the state (`while (left > 0) left -= 2`) is read where the schema says it ends within 64 turns.

What the function changes on the way is followed too, as long as it made it: a variable given another value (`total += line.amount`), a list pushed to, a field written, deleted or counted up (`counts[line.kind] += 1`, or `{ ...counts, [line.kind]: 1 }`, where the names are those of an enum or the whole numbers of a small range). So this is read:

```ts
const totals = (lines: readonly Line[]) => {
  const sums = { debit: 0, credit: 0 };
  for (const line of lines) {
    if (line.amount === 0) throw new Error("an empty line");
    sums[line.side] += line.amount;
  }
  return sums;
};
```

What it does not read it refuses, saying the file and the line, and never guesses: a list or an object changed while another name or another value holds it too (an element of a list changed through its own name among them), a change of the state itself, a loop nothing says ends within 64 turns, `while` and `do` as long as a list is, a number read from a text (`Number(state.code)`), `&`, `|` and the other operators on bits, `try`, `===` between two objects (write `same`), whether a field a loop wrote as `undefined` is there, `JSON.stringify` and other functions whose source it does not see, given a value of the state. Before it answers, it runs what it read beside the functions, on the steps of 200 drawn runs and on 500 states drawn from the schema whether a run reaches them or not, and throws where the two differ, or where a function throws and `assumes` does not say so; that guards against a mistake of the reader and proves nothing. A law that takes long is asked of fewer of those.

A loop becomes a `fold`, bound where it is read. `checkMachine`, `simulateMachine` and `mutants` take every such walk. The TLA+ translation takes one that carries whole numbers, truths, names of an enum, texts, and lists and objects of them, and refuses one that carries a decimal, a rational or a sum of cases. It writes a whole-number `%` and a quotient rounded by `Math.floor`, `ceil`, `trunc` or `round` as such, and what a text is asked as a table of what JavaScript answers of every text the machine holds; it refuses what reads a record by a key that is no name written in the source; `prove-machine` with TLAPS takes none, and Lean [some](./machine-proofs.md). A function that walks lists within lists many times over makes a large model: checking the functions as written is then much faster than checking the terms.

Two things the terms do not say: an error a function throws (a division by nought among them, since no state holds what it answers), and a sum that passes the whole numbers JavaScript adds exactly (`state.count + 1` of a count with no upper bound), which a rule adds without rounding. A sum inside a walk that passes them stops the terms with an error instead, and no assumption says so. `assumes` lists the conditions under which neither happens (`{ in, holds, condition }`, by the function and as text), and what is proved or checked of the terms holds where they do. `checkMachine` on the specification as written still stops at such an error.

`mutants` makes one mistake at a time in the source of the update and the helpers it calls (an operator exchanged, a condition negated, a constant moved by one) and words it by its line. A mutant may throw where the model does not, which its terms do not say either: `assumes` of the mutant holds the conditions for that, so one that no law notices and that assumes something may be caught by an error. Each backend reads of these terms what it reads of a machine written with terms, so `checkMachineTla` still refuses `terminal`, and a rule on an optional field inside another one may be beyond Lean. Use `mutants` in place of `mutate`, which on the terms counts one mistake of the source many times.

## Saying why a law exists and what it does not claim

An invariant has a name and an expression; a later change that breaks it cannot tell which decision it protects. `invariant`, `transition` and `reach` take a last argument `{ description, authority, limits }`, three optional non-empty strings: what the law says in words, the decision or contract that established the law, and what it does not claim.

```ts
import { invariant } from "@toiroakr/chisel/verification";

type Order = { ordered: number; received: number };
const cap = invariant<Order>("cannot receive more than ordered", order => order.received.$lte(order.ordered), {
  authority: "ADR-12: the supplier contract caps a delivery at the order",
  limits: "says nothing about returns or about stock held elsewhere",
});
```

Nothing checks them, and they change no verdict. When the law is broken, `checkMachine`, `simulateMachine` (`--simulate`) and `explore` put `description`, `authority` and `limits` on the `counterexample` beside its `reason` (and on a `reach` goal's entry in `reached`, whatever its status); `model-check` prints them as `description: …`, `authority: …` and `limits: …` lines under the counterexample or the goal, and `--json` carries these fields. A law declared without them reports exactly as before: the fields are absent, not empty. The `--engine tla` report carries them on a `reach` goal's entry in `reached`; it reads them nowhere else.

## Counterexamples as ITF traces

`toItf(counterexample, { vars?, source?, description?, status?, schema?, sets?, mbt? })` (from `@toiroakr/chisel/verification`) writes the counterexample of `checkMachine` as an [Informal Systems Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html) document, which Quint, Apalache and the trace viewers read. `#meta.format` is `"ITF"` and `#meta.status` is the status the run had: `status: "ok"` for a run that held and `"violation"` for a counterexample (by default `"violation"` when the trace holds a `reason` or a loop, as `checkMachine` writes it, and `"ok"` otherwise; `fromItf` returns it as `status`); `vars` lists the state fields (every field any state holds, sorted, by default; a state that is no object is the one variable `state`); `states` holds the start state and the state after each step, so it has one more entry than the trace has steps, each with its `#meta.index`. Tags follow what Quint 0.35.0 writes: an integer (a `number` that is a safe integer, or a `bigint`) is `{"#bigint": "1"}`, a list is a JSON array, a record a JSON object, strings and booleans are as they are, and a field left out stays out. With `schema` (the machine's state schema; `chisel model-check --out-itf` passes it) the forms of Quint's tooling are written: a `record` is `{"#map": [[key, value], …]}` and a `variants` value is `{"tag": <case>, "value": <its other fields>}` (`{"#tup": []}` when it has none), and a variable named in `sets` (a list with no repeated element, since a chisel schema has no set) is `{"#set": […]}`. `mbt::actionTaken` is a string as it is and the fields of `mbt::nondetPicks` are written as Quint's `Some(value)`. `fromItf(text, { schema?, commandSchema?, integers? })` (`schema` applies to the fields of an object state, or to the `state` variable of one that is no object; `commandSchema` reads the sums among the fields of `mbt::nondetPicks`) reads such a document back to states: `#map` as a record (a key that is not a string throws, since a chisel record has string keys), `#set` and `#tup` as lists, `{ tag, value }` as the sum's case where `schema` says the place holds a sum (without it the pair stays a record of `tag` and `value`), and `mbt::nondetPicks` as the command's fields (`Some(x)` is `x`, `None` leaves the field out); any other tag, such as `#unserializable`, throws naming the place. Integers read as numbers where they are safe, as bigints otherwise, or all as bigints with `{ integers: "bigint" }`.

ADR-015 has no tag for these values, so `toItf` throws a `SpecificationError` naming the place, instead of writing something close: a decimal (written as a string it would read back as text), a number that is not a safe integer (including `-0`), `null`, a temporal value, any class instance, `undefined` inside a list, and a field whose name starts with `#` (ITF reads it as a tag). A state field that `vars` leaves out throws too, so no field is lost without notice, and so does a name in `vars` that no state holds.

`chisel model-check <file> --out-itf <file>` writes the counterexample of every machine the chisel engine found broken (and of its interleavings; a lasso, which `eventually`, `infinitelyOften` and `leadsTo` give, is written with `"loop"`, see below): to the file given when exactly one is broken, otherwise with a counter and the machine name before the extension (`out.0.order_fulfillment.json` for `--out-itf out.json`). With `--engine tla` the TLC counterexample, which is text, is replayed through the native evaluator to get typed states (`itfTraceOfTla(specification, report.trace)`, from `@toiroakr/chisel/verification`): the replay must reproduce the printed state and pending queue. When the machine declares preconditions, the trace includes `last` after each step. Replay also matches that full command, including its arguments, because several commands may give the same state. An older trace without `last` is refused if the command is ambiguous on such a machine. If a step is not reproduced the command fails with `--out-itf: <machine>: At step N, TLC printed state … which the native evaluator does not reproduce …; nothing was written`, since that is a fault of the translation, and no file is written. `mbt: { command }` (the machine's command schema) writes `mbt::actionTaken` and `mbt::nondetPicks` into every state, each step's command read through that schema (a sum's tag must be one of its cases and its picks are written in the forms the schema gives). With the chisel engine, `--mbt` writes the same two variables (`toItf(trace, { mbt: { command: machine.command } })`: `init` and no picks for the first state, then each step's command named by its tag, or by itself when it is a string, with the other fields as picks; a step with no command, a state that is no object or a command that cannot be named throws, and so does an interleavings counterexample, whose steps are not whole commands), so a Quint model-based-testing driver can follow the trace. Each state after a command, when it is an object, also carries `mbt::actionTaken` (the command's tag, or the command itself for an enum) and `mbt::nondetPicks` (its other fields), which `replayMachine(…, { traces })` reads the command from. As with the chisel engine, a command that emits others is several steps, and `replayMachine` reads each state of a trace as the end of one external command. Not written, with the same kind of message: a machine with effects (the TLC step does not name which outcome it took), and an interleavings check (the TLA+ report holds no trace for it).

A lasso counterexample (from `eventually`, `infinitelyOften` or `leadsTo`: commands that repeat forever) is written with ADR-015's optional `loop`, the index in `states` of the state where the repetition begins; the last state is that state again. `checkMachine` gives it as `counterexample.loopState` (`counterexample.loop` counts commands, which differs from the state index where a command emits others and so takes more than one step), and `toItf` writes it as `loop`; `fromItf(text).loop` reads it back. An `always` violation is finite and has no `loop`; finite counterexamples are written exactly as before, and `toItf` refuses a `loopState` whose state is not the last state.

## Writing a scenario

`scenario(machine, start)` from `@toiroakr/chisel/verification` runs commands one after another and holds the state after a command to a condition written as an invariant, as Quint writes `init.then(up).then(up).expect(n == 2)`:

```ts
type Order = { phase: "draft" | "issued"; ordered: number; received: number };

scenario(order, { phase: "draft", ordered: 2, received: 0 })
  .then({ type: "submit" })
  .expect<Order>("the order is issued", order => order.phase.$eq("issued"))
  .then({ type: "receive", units: 2 })
  .expect<Order>("everything is received", order => order.received.$eq(order.ordered))
  .run(); // { state, steps }
```

`then` takes `runMachine`'s `fails` and `dies` as a second argument. A broken expectation throws `ScenarioFailure` with the steps run so far and a message such as `Scenario expectation "two units are received" failed after command 2 {"type":"receive","units":1}: state {...}`; a command the machine refuses fails the same way, naming its place in the scenario. `chisel repl` is the interactive counterpart.

## Running a machine in production

`runMachine` only follows the machine; `driveMachine` runs it. The transition that `checkMachine`, `model-check` and `prove-machine` read decides each next effect, and the `perform` you pass makes the outside world reach the state the effect names, so production code holds no second copy of the order of the steps or of what a failure leaves:

```ts
const { state, failures } = await c.driveMachine(order, current, { type: "submit" }, {
  perform: async effect => { await reconcile(effect.before, effect.after); },
});
```

`perform` gets the effect's name, its index and command, the state before it and the state it is to leave. When it returns, the effect succeeded; when it throws or rejects, the effect failed, and the command ends in the effect's failure state and drops the commands it would have emitted, exactly the outcome `checkMachine` explored. The error is listed in `failures` instead of thrown. `perform` may return `{ commands }`: what it observed, run as commands after those the transition emitted. Every command of the domain is explored in every reachable state, so these are checked like any other. A transition still cannot call a dependency; what reaches outside the machine is an effect.

Two runs of one flow can also work on the same state at once. `checkInterleavings(specification, { copies: [commandA, commandB] })` runs one copy per command against a single shared state. A copy reads the state when it starts a command, then performs that command's effects one step at a time, and every order in which the steps of the copies interleave is explored. An effect writes only the fields it changes from what its copy last saw (or the fields `writes: ["stock", "a"]` names, which must be fields of the state) onto the state as it is by then, so a write computed from a stale read overwrites what another copy wrote since, and `c.effect(name, after, { ifUnchanged: true })` applies only if nothing was written since the copy read the state, otherwise the copy ends `refused` with the shared state unchanged. Take two customers buying the last unit of a stock, each copy reading the stock and then writing it with its own flag:

```ts
const shop = c.machine("shop", {
  state: c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean() }),
  command: c.variants("type", { buy: c.object({ customer: c.enum(["a", "b"]) }) }),
  initial: [{ stock: 1, a: false, b: false }],
  update: (state, command) => ({
    effects: c.choose(state.stock.$gte(1), [
      c.effect("take", {
        stock: state.stock.$minus(1),
        a: c.choose(command.customer.$eq("a"), true, state.a),
        b: c.choose(command.customer.$eq("b"), true, state.b),
      }, { ifUnchanged: true }),                                 // drop the option to see the lost update
    ], []),
  }),
});
const once = invariant("the last unit is sold once", state => state.a.$eq(false).$or(state.b.$eq(false)));
const specification = specifyMachine(shop, { invariants: [once] });
checkInterleavings(specification, { copies: [{ type: "buy", customer: "a" }, { type: "buy", customer: "b" }] });
// held; terminals: finished/refused, refused/finished, and the sequential finished/finished
```

Without `ifUnchanged` both copies read a stock of 1 and both write, the report is `broken`, and the counterexample lists the order of the steps (`read`, `read`, `write`, `write`, each with its `copy`). The report's `terminals` list how each copy ended and the state left, so a claim such as "one copy always ends refused when they overlap" can be read off it. A command that declares a state instead of effects reads and writes in one step. `maxCopies` (default 2) and `maxStates` keep the search bounded and leave the result `undetermined` when exceeded.

Pass `{ copies, faults: true }` to `checkInterleavings` or `checkInterleavingsTla` to explore faults.
The default explores successful execution and guard refusals only. For the CLI, declare
`interleavings: { copies, faults: true }` in `specifyMachine`. The CLI checks it as `<name> (interleavings)`, and names there the laws of events it does not read over interleavings.
Optional `starts` and `maxCopies` apply to both engines.

- `failed` ends the command, skips its emissions and keeps already queued siblings. A declared `failure` replaces
  the entire shared state and counts as a write even if equal. Without one, concurrent writes survive unchanged.
- `crashed` stops that copy before an effect. `writeCrash` commits the final patch and stops before delivering
  new commands. Both clear just that copy's queue and leave its terminal status `crashed`.
- A stale `ifUnchanged` allows refusal or a crash before the effect. It blocks both success and recovery.
  A write followed by a return to the original value still invalidates the read.

Use `external: [{ before, after }]` on either checker or the CLI's `interleavings` declaration to
include optional atomic writes from outside the copies. Each pair is enabled whenever the entire
shared state matches `before`. It replaces the state with `after` and invalidates all earlier reads,
including when the values are equal. External events can repeat without consuming a command budget.
They can also occur before the first read and after every copy has stopped. The terminal list includes
the states reached by these later writes. Native counterexamples identify each outside step by
`action: "external"` and the zero-based `index` of the pair. No copy or command owns it.

`checkInterleavingsTla` (also `chisel model-check --engine tla`) checks the same invariants and transitions
on enumerable object states. It reports no terminals. It compares the generated scheduler and reachable
configuration graph against the native explorer, including states reached by concurrent patches.
When the commands fit within `domainLimit` it also compares individual steps and laws. With a larger command
domain it checks the graph for the specified copies and their emitted commands. A disagreement yields
`mismatch`. An incomplete graph comparison or exceeding `maxCommands` prevents a `held` result.
The separate comparison of state and command pairs may sample pairs within `validationLimit`.
A custom `validate` replaces the built-in comparison.

## Invariants a world keeps

Examples show that each behavior answers as its rows say. Some properties hold of a record only because the guards of several operations keep them together, and no single guard says so: a purchase order never receives more than it ordered because receiving checks what is open and changing the quantity checks what is received. Leave out either check and every example of each operation still passes, yet create, approve, issue, receive 3 of 8, then change the quantity to 2 reaches an order that has received more than it ordered.

A world declares the state its operations share, the states it starts from, the operations that move it, and what must hold of every state they reach, apart from the state's type: the type says what a state may hold, an invariant what a reachable state does hold.

```ts
type State = c.Infer<typeof Orders>;
type Order = State["orders"][number];

const purchasing = c.world("purchasing", {
  state: Orders,
  initial: [{ orders: [] }],
  operations: [
    { implementation: creating, input: (state, draw) => ({ kind: "create", id: `po-${state.orders.length + 1}`, quantity: draw.int(1, 10) }), next: appended },
    { implementation: receiving, input: (state, draw) => onOneOrder(draw.pick(state.orders), draw.int(1, 10)), next: replaced },
    { implementation: counting, state: "state" },
  ],
  invariants: [
    c.invariant<State>("no order receives more than it ordered", state => state.orders.$all(order => order.received.$lte(order.quantity))),
  ],
  transitions: [
    c.transition<State>("no order is lost", (before, after) => after.orders.$length().$gte(before.orders.$length())),
    c.transition<Order>("a closed order stays closed", { each: "orders", by: "id" }, (before, after) =>
      before.status.$ne("CLOSED").$or(after.status.$eq("CLOSED"))),
  ],
});

const report = await c.explore(purchasing, { runs: 100, steps: 20, seed: 1 });
```

An invariant is a condition over the state, written with the term operators as a guard is, or a model expression answering a boolean when it needs `fold`, `bind` or `plus` to say; a transition relates the state before an operation to the state after it, as an action property `[][P]_vars` does in TLA+: a step that leaves the state as it was is not held to it. With `each` and `by`, a transition relates one record before and after: the records at the field `each` names are paired by their field `by` (or, in a record, by their keys), as `\A id : orders[id] … orders'[id]` pairs them in TLA+, and each pair that changed is held to it; a record only before or only after is not paired, so that one disappearing is said by a transition over the whole state. Keys are compared as values, so a key may be an object, and a step whose state before or after holds two records with one key breaks the transition, since it cannot tell which record became which. `world` refuses a transition whose `each` reaches no array or record of the state, or whose `by` the records do not declare, since it would find no pair and hold of every walk. A property of how a state may change can also be an invariant of a state that keeps its history (received quantities that equal the receipts recorded); a transition says what needs the change itself: a status the state machine has no arrow to, a field that changed without a revision, a posted record that disappeared. An operation either acts on the whole world, taking the state at the input field `state` names and answering the next one at the same field of its result (an answer without the field, a refusal, leaves the state as it was; one holding it, even as `null`, is checked as the next state; `world` refuses an operation whose input or result declares the field in no case; a sum's discriminant may be the field, the state then naming the input case it is handed to) while the rest of its input is drawn at random, or acts on part of it, such as one order, with `input` building its input from the state through `draw` (`pick`, `int`, `value` of a schema; undefined when there is nothing to act on) and `next` placing the answer back in the world. Both are handed a copy of the state, which they may change in place: the state before the step is kept for the transitions.

`explore` first checks every invariant of every starting state (a broken one is reported with no steps and `runs: 0`), then starts each of `runs` walks from one of the starting states and takes `steps` operations chosen at random, so it only ever checks states the operations reach. At every state it checks the state's type and every invariant, and across every step every transition. The report is `held`; `broken` with the invariant broken (or the operation that failed) and the steps from the starting state, each with its operation, input and the state before and after; or `undetermined` with a reason when nothing broke but an operation never ran (it had nothing to act on in any state reached, or no step chose it) or was reached where a case is still `todo` or implemented outside Chisel, since the walks said nothing about it. It says how often each operation ran, moved the state, had nothing to act on (`skipped`) and could not be run (`pending`). `runs` and `steps` must be positive integers. A broken walk is shortened before it is reported: each step records the random numbers it drew, and steps are dropped one at a time while the rest, replayed with their numbers, still break the same invariant. The same `seed`, an integer from 0 to 4294967295 (1 by default), draws the same walks. A walk that finds nothing is evidence, not a proof, as sampled successes never are.
