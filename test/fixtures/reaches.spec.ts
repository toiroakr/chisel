import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

export const counter = v.specifyMachine(
  c.machine("counter", { state: c.int().min(0).max(20), command: c.enum(["inc"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(6), state.$plus(1), state) }) }),
  { reaches: [v.reach<number>("five", state => state.$eq(5)), v.reach<number>("nine", state => state.$eq(9))] });
