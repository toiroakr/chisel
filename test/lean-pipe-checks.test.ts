import { it, expect } from "vitest";
import "../src/checks.js";
import * as c from "../src/lean/index.js";
it("p", () => {
  expect(() => c.pipe(c.object({ a: c.optional(c.int()) }), c.check(self => c.gt((self as any).a, 1)))).toThrow(/may be left out/);
});
