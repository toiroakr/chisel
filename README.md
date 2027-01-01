# Chisel

Chisel checks the rules of a TypeScript program: that they agree with each other, and that the code follows them. You write the rules as ordinary TypeScript, or write none and let the code be its own measure, and the checks run in your test suite. It is experimental (0.x): a minor version may break.

```sh
npm install --save-dev @toiroakr/chisel
```

It needs Node.js 22.22, 24.15, 26 or newer, or Bun. Nothing else is set up; only the proofs fetch or ask for a prover of their own. The [Vitest matchers](docs/guide/real-code.md#vitest-matchers) need Vitest 5.

## Which check fits

Start from the question, not from the tool. The first four run the code you already have.

| The question | The check | What you write |
| --- | --- | --- |
| Can this command be run again after it died half-way (a deploy, a migration, a sync)? | [`checkRecovery`](docs/guide/real-code.md#rerunning-a-command-after-its-process-died) | a fake of the outside world; no rules |
| Is the data right when two of these operations overlap? | [`checkConcurrency`](docs/guide/real-code.md#running-two-operations-at-the-same-time) | a real database to run on; no rules |
| Does my mock do what the real service does? | [`recordRuns`, `replayRecording`](docs/guide/real-code.md#holding-a-mock-to-the-service-it-stands-in-for) | which commands to try; one recording of the service |
| Does the code follow the rules, in every state? | [`replayMachine`](docs/guide/real-code.md#checking-a-machine-against-an-independent-implementation), or [`followRuns`](docs/guide/real-code.md#following-code-that-takes-many-steps-in-one-call) where one call takes many steps | the rules as a machine |
| Do the rules contradict each other? | [`checkMachine`](docs/guide/searching.md), [`simulateMachine`](docs/guide/machines.md) | the rules as a machine, and laws they must keep |
| Does this decision keep its promise for every input? | [`verify`](docs/guide/behaviors.md) | the decision as a behavior, which production runs |

**When it is not worth it.** A function with a handful of cases is served by a table of examples. A machine earns its place where the order of events matters, several states and commands combine, or the same rules are checked against more than one implementation. To see whether it does, break the code on purpose in a few places and count what your tests miss without it.

## Ten minutes in an existing Vitest project

Write the rules. Every condition is plain TypeScript; the schema says which values there are:

```ts
// order.model.ts
import * as c from "@toiroakr/chisel/full";
import { machine, specify } from "@toiroakr/chisel/plain";

const State = c.object({ status: c.enum(["open", "paid", "shipped", "cancelled"]), refunded: c.boolean() });

export const order = machine("order", {
  state: State,
  command: c.enum(["pay", "ship", "cancel"]),
  initial: [{ status: "open", refunded: false }],
  update: (state, command) => {
    if (command === "pay" && state.status === "open") return { state: { ...state, status: "paid" } };
    if (command === "ship" && state.status === "paid") return { state: { ...state, status: "shipped" } };
    if (command === "cancel" && state.status === "open") return { state: { ...state, status: "cancelled" } };
    if (command === "cancel" && state.status === "paid") return { state: { status: "cancelled", refunded: true } };
    return { refused: `an order that is ${state.status} takes no ${command}` };
  },
});

export const orderSpec = specify(order, {
  invariants: { refundedOnlyWhenCancelled: state => !state.refunded || state.status === "cancelled" },
  transitions: { shippedIsFinal: (before, after) => before.status !== "shipped" || after.status === "shipped" },
});
```

Hold them to each other, and the code to them:

```ts
// order.test.ts
import "@toiroakr/chisel/vitest";
import { checkMachine, replayMachine } from "@toiroakr/chisel/verification";
import { expect, test } from "vitest";
import { orderSpec } from "./order.model.js";
import { OrderService } from "./order-service.js";

test("the rules agree with each other", () => {
  expect(checkMachine(orderSpec)).toBeHeld();
});

test("the service follows the rules", async () => {
  let service = new OrderService();
  const report = await replayMachine(orderSpec, {
    reset: () => { service = new OrderService(); },
    run: command => service[command](),
    read: () => ({ status: service.status, refunded: service.refunded }),
  });
  expect(report).toHavePassed();
});
```

`checkMachine` tries every command in every state the rules reach. `replayMachine` does the same to the service, and a command the rules refuse must throw there. Take `this.refunded = …` out of the service and the test says where the two part, after the shortest way there:

```text
After pay, cancel the machine reaches {"status":"cancelled","refunded":true} but the subject reads {"status":"cancelled","refunded":false}
```

The model and its checks stay in the tests, so nothing reaches what you ship. Nothing else has to be configured.

## What an answer means

- `held`, `passed` and `verified`: no violation in everything the check looked at, which is every state or input unless the check is a sample (`simulateMachine` and `followRuns` are).
- `broken`, `failed` and `refuted`: a violation, with a shortest or small run that shows it.
- `undetermined`: a limit was reached or something could not be read. It is never a pass, and `reason` says what to change.

A check says nothing about what the rules leave out, nor about a fake that behaves unlike the service it stands for.

## Guides

| Guide | What is in it |
| --- | --- |
| [Checking the code you have](docs/guide/real-code.md) | `replayMachine`, `followRuns`, `checkRecovery`, `checkConcurrency`, recordings, the Vitest matchers, what each failure is reported as |
| [State machines](docs/guide/machines.md) | writing a machine with functions or with terms, laws, effects that fail, sampling, running one in production |
| [Searching the states of a machine](docs/guide/searching.md) | the command line, CI, memory, starts given as a schema, refinement, mutants |
| [Proving a machine](docs/guide/machine-proofs.md) | TLA+, Z3 and Lean |
| [Behaviors and examples](docs/guide/behaviors.md) | a decision as data, generated examples, contracts, composition |
| [What `check` measures](docs/guide/analysis.md) | classes, border points, branches and ways |
| [Proving models equal and laws with Lean](docs/guide/lean-proofs.md) | `proveEquivalent`, `proveProperty` |
| [Explaining a guarantee to a reader](docs/guide/explaining.md) | explanations, diagrams, the assumptions behind a proof |
| [Commands](docs/guide/commands.md) | `chisel check`, `generate`, `run`, JSON |
| [Entry points](docs/guide/entry-points.md) | which import holds what, bundle size, moving from an older version |

**For coding agents.** The package ships a skill of about 90 lines, [`skills/chisel/SKILL.md`](skills/chisel/SKILL.md) (`node_modules/@toiroakr/chisel/skills/chisel/SKILL.md`), and the guides above under `node_modules/@toiroakr/chisel/docs/guide/`. Copy or link the skill into the agent's skills folder, and read one guide rather than all of them.

Working on chisel itself: [`docs/development.md`](docs/development.md).
