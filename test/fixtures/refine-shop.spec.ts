import * as c from "../../src/index.js";
import * as v from "../../src/verification.js";

type Phase = "draft" | "approved" | "rejected";
type Outcome = "pending" | "approved" | "rejected";
const Command = c.variants("kind", { approve: c.object({}), reject: c.object({}) });

const approval = c.machine("approval", {
  state: c.object({ phase: c.enum(["draft", "approved", "rejected"] as const) }), command: Command, initial: [{ phase: "draft" }],
  update: (state, command) => ({ state: { phase: c.choose<Phase>(command.kind.$eq("approve").$and(state.phase.$eq("draft")), "approved",
    c.choose<Phase>(command.kind.$eq("reject").$and(state.phase.$eq("draft")), "rejected", state.phase)) } }),
});
const outcome = c.machine("outcome", {
  state: c.object({ outcome: c.enum(["pending", "approved", "rejected"] as const) }), command: Command, initial: [{ outcome: "pending" }],
  update: (state, command) => ({ state: { outcome: c.choose<Outcome>(command.kind.$eq("approve").$and(state.outcome.$eq("pending")), "approved",
    c.choose<Outcome>(command.kind.$eq("reject").$and(state.outcome.$eq("pending")), "rejected", state.outcome)) } }),
});
const refinement = v.abstracts("approval refines outcome", approval, outcome, {
  map: state => ({ outcome: c.choose<Outcome>(state.phase.$eq("draft"), "pending", c.choose<Outcome>(state.phase.$eq("approved"), "approved", "rejected")) }),
});

const shop = c.machine("shop", {
  state: c.object({ approval: c.object({ outcome: c.enum(["pending", "approved", "rejected"] as const) }), placed: c.boolean() }),
  command: c.variants("kind", { approve: c.object({}), place: c.object({}) }), initial: [{ approval: { outcome: "pending" }, placed: false }],
  update: (state, command) => ({ state: {
    approval: { outcome: c.choose<Outcome>(command.kind.$eq("approve").$and(state.approval.outcome.$eq("pending")), "approved", state.approval.outcome) },
    placed: c.choose<boolean>(command.kind.$eq("place").$and(state.approval.outcome.$eq("approved")), true, state.placed) } }),
});

export const specification = v.specifyMachine(shop as never, {
  invariants: [v.invariant<{ placed: boolean; approval: { outcome: string } }>("placed needs approval", state => state.placed.$eq(true).$not().$or(state.approval.outcome.$eq("approved")))],
  assumes: [v.assumes("approval", refinement)],
});
