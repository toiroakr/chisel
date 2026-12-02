import { it, expect } from "vitest";
import "../src/checks.js";
import * as c from "../src/lean/index.js";
it("refuses a clause reading a rawString", () => {
  const In = c.variants("k", { r: c.object({ s: c.rawString() }) });
  const Out = c.variants("t", { ok: c.object({ s: c.rawString() }) });
  expect(() => c.behavior("b", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }),
    ensures: clause => [clause.always("same", (i, v) => c.eq(i.s as never, v.s as never))] })).toThrow(/rawString/);
});
