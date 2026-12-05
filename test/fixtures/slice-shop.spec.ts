import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const machine = c.machine("slice shop", {
  state: c.object({ paid: c.boolean(), note: c.enum(["a", "b", "none"] as const) }),
  command: c.variants("kind", { pay: c.object({}), log: c.object({ text: c.enum(["a", "b"] as const) }) }),
  initial: [{ paid: false, note: "none" }],
  update: (state, command) => ({ state: {
    paid: c.choose<boolean>(command.kind.$eq("pay"), true, state.paid),
    note: c.choose<"a" | "b" | "none">(command.kind.$eq("log"), command.text, state.note) } }),
});

export const specification = v.specifyMachine(machine as never, { invariants: [v.invariant<{ paid: boolean }>("paid is a boolean", state => state.paid.$eq(true).$or(state.paid.$eq(false)))] });
