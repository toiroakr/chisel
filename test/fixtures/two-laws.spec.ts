import * as c from "../../src/index.js";
import { invariant, specifyMachine } from "../../src/verification.js";

const Paid = c.object({ charged: c.boolean(), paid: c.boolean(), refunded: c.boolean() });
type PaidState = c.Infer<typeof Paid>;
const Command = c.variants("type", { pay: c.object({}), refund: c.object({}) });
const machine = c.machine("pays", {
  state: Paid, command: Command, initial: [{ charged: false, paid: false, refunded: false }],
  update: (state, command) => c.matchValue(Command, command, {
    pay: () => ({ effects: [c.effect("charge", { ...state, charged: true }), c.effect("mark", { ...state, charged: true, paid: true })] }),
    refund: () => ({ state: { ...state, refunded: true } }),
  }),
});

// The first breaks only where an effect fails; the second whatever fails.
export const pays = specifyMachine(machine, {
  invariants: [
    invariant<PaidState>("charged only when paid", state => state.charged.$eq(state.paid)),
    invariant<PaidState>("refunded only when paid", state => state.refunded.$eq(false).$or(state.paid.$eq(true))),
  ],
});
