import { invariant, reach, specifyMachine } from "../../src/verification.js";
import { orderMachine } from "../../examples/order-machine.js";

type Order = typeof orderMachine.initial[number];

export const replOrder = specifyMachine(orderMachine, {
  requires: {
    allocate: order => order.phase.$eq("approved"),
    receive: (order, command) => order.phase.$eq("issued").$and(order.received.$plus(command.units).$lte(order.ordered)),
  },
  invariants: [invariant<Order>("cannot receive more than ordered", order => order.received.$lte(order.ordered))],
  reaches: [reach<Order>("fully received", order => order.received.$eq(order.ordered)), reach<Order>("never", order => order.received.$gt(order.ordered))],
});
