import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const Command = c.variants("type", { submit: c.object({}), cancel: c.object({}) });

export const order = v.specifyMachine(
  c.machine("order", { state: c.object({ phase: c.enum(["draft", "approved", "closed"] as const) }), command: Command, initial: [{ phase: "draft" }],
    update: (state, command) => c.matchValue(Command, command, {
      submit: () => ({ state: { phase: c.choose(state.phase.$eq("draft"), "approved" as const, state.phase) }, commands: [] }),
      cancel: () => ({ state: { phase: c.choose(state.phase.$eq("draft"), "closed" as const, state.phase) }, commands: [] }),
    }) as never }),
  { terminal: state => state.phase.$eq("closed") });
