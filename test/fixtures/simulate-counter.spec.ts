import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const counter = c.machine("big counter", {
  state: c.int().min(0).max(1_000_000), command: c.enum(["inc", "reset"] as const), initial: [0],
  update: (state, command) => ({ state: c.choose(command.$eq("inc"), state.$plus(1), 0) }),
});

export const specification = v.specifyMachine(counter, { invariants: [c.invariant<number>("below 3", state => state.$lt(3))] });
