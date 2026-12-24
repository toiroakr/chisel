import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { stateKeys } from "../src/state-key.js";

const int64 = fc.bigInt({ min: -(1n << 63n), max: (1n << 63n) - 1n });
const json = fc.jsonValue().map(value => JSON.parse(JSON.stringify(value)) as unknown);

describe("codec and state-key properties", () => {
  it("round-trips nested int64 values through JSON without losing precision", () => {
    const schema = c.object({ values: c.array(c.int64()) });
    fc.assert(fc.property(fc.array(int64, { maxLength: 30 }), values => {
      const encoded = c.encode(schema, { values });
      expect(encoded).toStrictEqual({ success: true, value: { values: values.map(String) } });
      if (!encoded.success) throw new Error("encoding failed");
      expect(c.decode(schema, JSON.parse(JSON.stringify(encoded.value))))
        .toStrictEqual({ success: true, value: { values } });
    }), { numRuns: 300, examples: [[[-(1n << 63n), (1n << 63n) - 1n]]] });
  });

  it("round-trips exact rational values in record fields", () => {
    const schema = c.object({ value: c.rational() });
    fc.assert(fc.property(int64, fc.bigInt({ min: 1n, max: 1000000n }), (numerator, denominator) => {
      const value = new c.Rational(numerator, denominator);
      const encoded = c.encode(schema, { value });
      expect(encoded).toStrictEqual({ success: true, value: { value: value.toString() } });
      if (!encoded.success) throw new Error("encoding failed");
      expect(c.decode(schema, encoded.value)).toStrictEqual({ success: true, value: { value } });
    }), { numRuns: 300 });
  });

  it("distinguishes absent optional fields from fields containing null", () => {
    const schema = c.object({ count: c.int64(), note: c.literal(null).optional() });
    fc.assert(fc.property(int64, fc.boolean(), (count, present) => {
      const original = present ? { count, note: null } : { count };
      const wire = present ? { count: String(count), note: null } : { count: String(count) };
      expect(c.encode(schema, original)).toStrictEqual({ success: true, value: wire });
      expect(c.decode(schema, wire)).toStrictEqual({ success: true, value: original });
    }), { numRuns: 300 });
  });

  it("round-trips arbitrary plain JSON states through interned keys", () => {
    fc.assert(fc.property(fc.array(json, { maxLength: 20 }), values => {
      const keys = stateKeys();
      const encoded = values.map(value => keys.of(value));
      values.forEach((value, index) => {
        const result = encoded[index]!;
        expect(result.plain).toBe(true);
        expect(keys.decode(result.key)).toStrictEqual(value);
        expect(keys.of(value).key).toBe(result.key);
      });
    }), { numRuns: 300 });
  });

  it("assigns different plain keys to different JSON states", () => {
    fc.assert(fc.property(json, json, (left, right) => {
      const keys = stateKeys();
      const a = keys.of({ left });
      const b = keys.of({ left: right });
      if (a.key === b.key) expect(left).toStrictEqual(right);
    }), { numRuns: 300 });
  });
});
