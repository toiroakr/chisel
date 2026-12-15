import * as c from "../../src/index.js";
import { invariant, specifyMachine } from "../../src/verification.js";

const machine = c.machine("counter", { state: c.int().min(0).max(20), command: c.enum(["inc"] as const), initial: [0],
  update: state => ({ state: c.choose(state.$lt(10), state.$plus(1), state) }) });

export const counter = specifyMachine(machine, {
  invariants: [invariant<number>("below three", state => state.$lt(3), {
    description: "The counter stays below three.",
    authority: "ADR-12: the cap is a contract with the warehouse",
    limits: "says nothing about stock held elsewhere",
  })],
});
