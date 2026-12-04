import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

const Command = c.variants("type", { retry: c.object({}) });

export const checkout = v.specifyMachine(
  c.machine("checkout", { state: c.object({ phase: c.enum(["submitted", "paid"] as const) }), command: Command, initial: [{ phase: "submitted" }],
    update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
      retry: () => ({ effects: [c.effect("charge", { phase: "paid" as const }, { failure: { phase: state.phase } })] }),
    } as never) }),
  { liveness: [v.leadsTo<{ phase: string }>("a submitted order is paid", state => state.phase.$eq("submitted"), state => state.phase.$eq("paid"))] });
