import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const State = c.object({ count: c.int().min(0).max(3) });
const Command = c.variants("type", { inc: c.object({}) });
type Counter = c.Infer<typeof State>;

const counter = c.machine("counter", {
  state: State, command: Command, initial: [{ count: 0 }],
  update: ((state: c.TermOf<Counter>) => ({
    state: { count: c.choose<number>(state.count.$lt(3), state.count.$plus(1), state.count) },
    commands: [],
  })) as never,
});

export const counterSpecification = v.specifyMachine(counter, {
  invariants: [
    c.invariant<Counter>("stays below two", state => state.count.$lt(2)),
    c.invariant<Counter>("never negative", state => state.count.$gte(0)),
  ],
  transitions: [c.transition<Counter>("never decreases", (before, after) => after.count.$gte(before.count))],
});

export const second = v.specifyMachine(c.machine("second counter", {
  state: State, command: Command, initial: [{ count: 0 }],
  update: ((state: c.TermOf<Counter>) => ({ state: { count: state.count }, commands: [] })) as never,
}), { invariants: [c.invariant<Counter>("stays at zero or more", state => state.count.$gte(0))] });
