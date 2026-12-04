import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

export const State = c.object({ count: c.int().min(0).max(3), audits: c.int().min(0).max(2) });
export const Command = c.variants("type", { add: c.object({ by: c.int().min(1).max(2) }), audit: c.object({}) });
export type Tally = c.Infer<typeof State>;
export type TallyCommand = c.Infer<typeof Command>;

// add emits an audit, which TLC runs as a step of its own after the command that emitted it
export const tally = c.machine("tally", {
  state: State, command: Command, initial: [{ count: 0, audits: 0 }],
  update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
    add: (added: { by: never }) => ({
      state: { count: c.choose<number>(state.count.$plus(added.by as never).$gt(3), 3, state.count.$plus(added.by as never)), audits: state.audits },
      commands: [{ type: "audit" }],
    }),
    audit: () => ({ state: { count: state.count, audits: c.choose<number>(state.audits.$lt(2), state.audits.$plus(1), state.audits) } }),
  } as never),
});

export const broken = v.specifyMachine(tally, { invariants: [c.invariant<Tally>("count at most two", state => state.count.$lte(2))] });
