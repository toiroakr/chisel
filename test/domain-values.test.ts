import { expect, it } from "vitest";
import * as c from "../src/index.js";
import { domainOf } from "../src/domain.js";
import { valuesOf } from "../src/verification.js";

it("lists negative zero only when requested", () => {
  const schema = c.int().min(-0).max(1);
  const ordinary = valuesOf(schema);
  expect(ordinary.some(value => Object.is(value, -0))).toBe(false);
  expect(ordinary).toContain(0);
  expect(valuesOf(schema, { negativeZero: true }).some(value => Object.is(value, -0))).toBe(true);
});

it("omits negative zero recursively from finite structured values", () => {
  const schema = c.object({
    direct: c.int().min(-0).max(1),
    nested: c.array(c.int().min(-0).max(0)).min(1).max(1),
  });
  const ordinary = valuesOf(schema);
  expect(ordinary).toContainEqual({ direct: 0, nested: [0] });
  expect(ordinary.some(value => Object.is(value.direct, -0) || Object.is(value.nested[0], -0))).toBe(false);
  const signed = valuesOf(schema, { negativeZero: true });
  expect(signed.some(value => Object.is(value.direct, -0))).toBe(true);
  expect(signed.some(value => Object.is(value.nested[0], -0))).toBe(true);
});

it("keeps negative zero recursively for checking domains of non-integer numbers", () => {
  const schema = c.object({ direct: c.number(), nested: c.array(c.number()).min(1).max(1) });
  const ordinary = domainOf(schema, 100);
  expect(ordinary.values.some((value: any) => Object.is(value.direct, -0) || Object.is(value.nested[0], -0))).toBe(false);
  const signed = domainOf(schema, 100, [], { signedZero: true });
  expect(signed.values.some((value: any) => Object.is(value.direct, -0))).toBe(true);
  expect(signed.values.some((value: any) => Object.is(value.nested[0], -0))).toBe(true);
});

it("refuses a large finite array domain without materializing a multiple of the requested values", () => {
  expect(() => valuesOf(c.array(c.boolean()).max(23), { limit: 100_000 })).toThrow("more than 100000 values");
});

it("lists an array fixed to length zero without enumerating its element", () => {
  expect(valuesOf(c.array(c.string()).max(0))).toStrictEqual([[]]);
});

it("lists refined products whose candidate count exceeds the result limit", () => {
  const schema = c.object({ a: c.int().min(1).max(40), b: c.int().min(1).max(40) }).refine(v => v.a.$eq(v.b));
  expect(valuesOf(schema, { limit: 40 })).toStrictEqual(Array.from({ length: 40 }, (_, i) => ({ a: i + 1, b: i + 1 })));
  expect(() => valuesOf(schema, { limit: 39 })).toThrow("more than 39 values");
});

it("only explicit opt-out removes a signed zero literal from a checking domain", () => {
  const schema = c.object({ n: c.literal(-0) });
  expect(domainOf(schema, 100)).toStrictEqual({ values: [{ n: -0 }], exhaustive: true });
  expect(valuesOf(schema)).toStrictEqual([]);
  expect(valuesOf(schema, { negativeZero: true })).toStrictEqual([{ n: -0 }]);
});
