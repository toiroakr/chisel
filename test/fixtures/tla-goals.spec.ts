import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

// Climbs to 5 and stays there: from 5, neither command changes the state.
const climber = c.machine("climber", {
  state: c.int().min(0).max(5), command: c.enum(["inc", "reset"] as const), initial: [0],
  update: (state, command) => ({ state: c.choose(state.$gte(5), state, c.choose(command.$eq("inc"), state.$plus(1), 0)) }),
});

export const specification = v.specifyMachine(climber, {
  reaches: [v.reach<number>("three", state => state.$eq(3)), v.reach<number>("negative", state => state.$lt(0))],
  terminal: state => state.$eq(9),
});
