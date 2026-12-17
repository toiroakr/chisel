import * as c from "../../src/index.js";

export const discount = c.behavior("discount", {
  input: c.object({ quantity: c.int().min(0).max(100), vip: c.boolean(), note: c.string().optional() }),
  result: c.enum(["none", "volume", "vip"]),
  disregards: { input: order => [order.note] },
});

export const implementation = c.implement(discount, {
  model: order => c.cond<"none" | "volume" | "vip">([
    [order.vip.$eq(true), "vip"],
    [order.quantity.$gte(10), "volume"],
  ], "none"),
});

export const examples = c.examples(discount, {
  small: { given: { quantity: 1, vip: false }, expect: "none" },
  bulk: { given: { quantity: 10, vip: false }, expect: "volume" },
});

export const specification = c.spec("discount", { examples, implementation });
