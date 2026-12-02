import { it, expect } from "vitest";
import { satisfy, holds } from "../src/rule.js";
import * as c from "../src/index.js";
it("keeps a Date at the last instant away from a bound that is that instant", () => {
  const last = new Date(8.64e15);
  const rule = c.jsDate().refine(v => v.$ne(last)).invariants[0]!;
  const moved = satisfy(rule, last) as Date;
  expect(moved).toStrictEqual(new Date(8.64e15 - 1));
  expect(holds(rule, moved)).toBe(true);
});
