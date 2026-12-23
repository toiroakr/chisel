import { expect, it } from "vitest";
import * as c from "../src/index.js";
import { valuesOf } from "../src/verification.js";

it("lists negative zero only when requested", () => {
  const schema = c.int().min(-0).max(1);
  const ordinary = valuesOf(schema);
  expect(ordinary.some(value => Object.is(value, -0))).toBe(false);
  expect(ordinary).toContain(0);
  expect(valuesOf(schema, { negativeZero: true }).some(value => Object.is(value, -0))).toBe(true);
});
