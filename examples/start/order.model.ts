import * as c from "../../src/index.js";
import { machine, specify } from "../../src/plain.js";

const State = c.object({ status: c.enum(["open", "paid", "shipped", "cancelled"]), refunded: c.boolean() });

export const order = machine("order", {
  state: State,
  command: c.enum(["pay", "ship", "cancel"]),
  initial: [{ status: "open", refunded: false }],
  update: (state, command) => {
    if (command === "pay" && state.status === "open") return { state: { ...state, status: "paid" } };
    if (command === "ship" && state.status === "paid") return { state: { ...state, status: "shipped" } };
    if (command === "cancel" && state.status === "open") return { state: { ...state, status: "cancelled" } };
    if (command === "cancel" && state.status === "paid") return { state: { status: "cancelled", refunded: true } };
    return { refused: `an order that is ${state.status} takes no ${command}` };
  },
});

export const orderSpec = specify(order, {
  invariants: { refundedOnlyWhenCancelled: state => !state.refunded || state.status === "cancelled" },
  transitions: { shippedIsFinal: (before, after) => before.status !== "shipped" || after.status === "shipped" },
});
