import * as c from "../../src/runtime.js";
import { always, invariant, reach, specifyMachine, transition } from "../../src/verification.js";

const State = c.object({
  status: c.enum(["open", "closed"] as const, { labels: { open: "accepting items", closed: "sealed" } }),
  items: c.array(c.int().min(0)).max(3),
  note: c.string().describe("free text for the clerk").optional(),
}).describe("a basket");
const Command = c.variants("type", {
  add: c.object({ qty: c.int().min(1).max(2) }),
  close: c.object({}),
});
type Basket = c.Infer<typeof State>;

const basket = c.machine("basket", {
  state: State,
  command: Command,
  initial: [{ status: "open", items: [] }],
  update: (state, command) => c.matchValue<typeof Command, { state: Basket }>(Command, command, {
    add: () => ({ state: { status: state.status, items: state.items, note: state.note } }),
    close: () => ({ state: { status: "closed" as const, items: state.items, note: state.note } }),
  }),
});

export const basketSpecification = specifyMachine(basket, {
  name: "basket rules",
  requires: { add: state => state.status.$eq("open") },
  invariants: [invariant<Basket>("at most three items", state => state.items.$length().$lte(3), { authority: "policy 7", limits: "says nothing of quantities" })],
  transitions: [transition<Basket>("closed stays closed", (before, after) => before.status.$ne("closed").$or(after.status.$eq("closed")))],
  reaches: [reach<Basket>("can be closed", state => state.status.$eq("closed"))],
  liveness: [always<Basket>("never more than three", state => state.items.$length().$lte(3))],
  fair: ["close"],
});
