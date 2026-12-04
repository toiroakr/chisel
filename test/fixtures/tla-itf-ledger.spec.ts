import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

export const State = c.object({ total: c.int().min(0).max(3), note: c.enum(["a", "b"] as const).optional() });
export const Command = c.variants("type", { add: c.object({ by: c.int().min(1).max(2) }), clear: c.object({}) });
export type Ledger = c.Infer<typeof State>;
export type LedgerCommand = c.Infer<typeof Command>;

export const ledger = c.machine("ledger", {
  state: State, command: Command, initial: [{ total: 0 }],
  update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
    add: (added: { by: never }) => ({ state: { total: c.choose<number>(state.total.$plus(added.by as never).$gt(3), 3, state.total.$plus(added.by as never)) } }),
    clear: () => ({ state: { total: 0 } }),
  } as never),
});

export const broken = v.specifyMachine(ledger, { invariants: [c.invariant<Ledger>("total at most two", state => state.total.$lte(2))] });
