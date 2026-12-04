import * as c from "../../src/index.js";

export const counter = c.specifyMachine(
  c.machine("counter", { state: c.int().min(0).max(20), command: c.enum(["inc"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(6), state.$plus(1), state) }) }),
  { reaches: [c.reach<number>("five", state => state.$eq(5)), c.reach<number>("nine", state => state.$eq(9))] });
