import * as c from "../../src/index.js";

export const weak = c.behavior("shipping", {
  input: c.object({ total: c.int().min(49).max(51) }),
  result: c.boolean(),
  ensures: clause => [
    clause.always("free at 50 and above", (order, free) => c.implies(order.total.$gte(50), free.$eq(true))),
  ],
});
