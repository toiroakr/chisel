import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const counter = c.machine("counter", {
  state: c.int().min(0).max(2), command: c.enum(["go", "finish"] as const), initial: [0],
  update: (state, command) => ({ state: c.choose(command.$eq("go"), c.choose(state.$lt(2), state.$plus(1), state), state) }),
});

export const broken = v.specifyMachine(counter, { invariants: [c.invariant<number>("at most one", state => state.$lte(1))] });
