import * as c from "../src/index.js";

export const shipping = c.behavior("shipping", {
  input: c.object({ total: c.int().min(49).max(51) }),
  result: c.boolean(),
  ensures: clause => [
    clause.always("free at 50 and above", (order, free) => c.iff(order.total.$gte(50), free.$eq(true))),
  ],
});

export const rows = c.examples(shipping, {
  below: { given: { total: 49 }, expect: false },
  threshold: { given: { total: 50 }, expect: true },
  above: { given: { total: 51 }, expect: true },
});
