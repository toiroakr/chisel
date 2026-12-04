import { boolean, choose, int, invariant, machine } from "../src/index.js";
import { specifyMachine } from "../src/verification.js";

// From 0 in steps of 2 the state is never 3, but 1 (which satisfies "never three") steps to 3: true of every run, not preserved from every state.
const evens = machine("evens", {
  state: int().min(0).max(10), command: boolean(), initial: [0],
  update: state => ({ state: choose(state.$lte(8), state.$plus(2), state) }),
});

export const nonInductive = specifyMachine(evens, {
  invariants: [invariant<number>("never three", state => state.$ne(3))],
});
