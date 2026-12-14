import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const state = c.object({ ready: c.boolean(), used: c.boolean() });
const idle = { ready: false, used: false };
const ready = { ready: true, used: false };
type State = c.Infer<typeof state>;

const machine = c.machine("interference", {
  state, command: c.object({}), initial: [idle],
  update: s => ({
    effects: [c.effect<State>("publish", { ready: s.ready, used: s.ready }, { ifUnchanged: true })],
  }),
});

export const interference = v.specifyMachine(machine, {
  invariants: [c.invariant<State>("never used", s => s.used.$eq(false))],
  interleavings: { copies: [{}], faults: true, external: [
    { before: ready, after: idle },
    { before: idle, after: ready },
  ] },
});
