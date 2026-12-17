import * as c from "../../src/index.js";

export const discount = c.behavior("discount", {
  input: c.object({ quantity: c.int().min(0).max(100), vip: c.boolean() }),
  result: c.enum(["none", "volume", "vip"]),
});
