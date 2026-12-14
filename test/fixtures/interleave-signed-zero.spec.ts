import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const state = c.object({ n: c.int().min(0).max(1), locked: c.boolean() });
type State = c.Infer<typeof state>;
type Answer = { state: State } | { effects: readonly c.Effect<State>[] };
const machine = c.machine("signed", {
  state, command: c.object({ promote: c.boolean() }),
  initialFrom: { schema: c.object({ n: c.int().min(0).max(0), locked: c.literal(false) }) },
  update: (s, cmd) => c.choose<Answer>(cmd.promote.$eq(true), { state: { n: 1, locked: true } },
    { effects: c.choose<readonly c.Effect<State>[]>(s.locked.$eq(false),
      [c.effect<State>("write", { n: 0, locked: false })], []) }),
});
const locked = c.invariant<State>("locked", s => s.locked.$eq(false).$or(s.n.$eq(1)));

export const signed = v.specifyMachine(machine, {
  invariants: [locked], interleavings: { copies: [{ promote: false }, { promote: true }] },
});
