import { isDeepStrictEqual } from "node:util";
import { runInNewContext } from "node:vm";
import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { Rational, roundedAt } from "../src/exact.js";
import { deepEqual } from "../src/equal.js";
import { formatTypeScriptValue } from "../src/codegen.js";

const fraction = fc.tuple(fc.bigInt({ min: -1000000n, max: 1000000n }), fc.bigInt({ min: 1n, max: 1000000n }))
  .map(([n, d]) => new Rational(n, d));

describe("exact arithmetic and execution properties", () => {
  it("normalizes signed fractions and parses their canonical representation", () => {
    fc.assert(fc.property(fraction, fc.bigInt({ min: 1n, max: 100n }), (value, scale) => {
      expect(new Rational(-value.numerator * scale, -value.denominator * scale)).toStrictEqual(value);
      expect(new Rational(value.toString())).toStrictEqual(value);
      expect(value.denominator > 0n).toBe(true);
    }), { numRuns: 300 });
  });

  it("obeys additive inverses, commutativity and distributivity exactly", () => {
    fc.assert(fc.property(fraction, fraction, fraction, (a, b, d) => {
      expect(a.plus(b).minus(b)).toStrictEqual(a);
      expect(a.plus(b)).toStrictEqual(b.plus(a));
      expect(a.times(b.plus(d))).toStrictEqual(a.times(b).plus(a.times(d)));
      if (b.numerator !== 0n) expect(a.times(b).dividedBy(b)).toStrictEqual(a);
      expect(a.comparedTo(b) + b.comparedTo(a)).toBe(0);
    }), { numRuns: 300 });
  });

  it("bounds decimal rounding between floor and ceiling and is idempotent", () => {
    fc.assert(fc.property(fraction, fc.integer({ min: 0, max: 6 }), (value, scale) => {
      const floor = roundedAt(value, scale, "floor");
      const ceiling = roundedAt(value, scale, "ceiling");
      expect(floor.comparedTo(value) <= 0).toBe(true);
      expect(ceiling.comparedTo(value) >= 0).toBe(true);
      expect(ceiling.minus(floor).comparedTo(new Rational(1n, 10n ** BigInt(scale))) <= 0).toBe(true);
      for (const mode of ["half-up", "half-down", "half-even", "up", "down", "floor", "ceiling"] as const) {
        const rounded = roundedAt(value, scale, mode);
        expect(rounded.comparedTo(floor) >= 0 && rounded.comparedTo(ceiling) <= 0).toBe(true);
        expect(roundedAt(rounded, scale, mode)).toStrictEqual(rounded);
      }
    }), { numRuns: 300 });
  });

  it("evaluates arithmetic record invariants like an independent numeric predicate", () => {
    const schema = c.object({ available: c.int(), used: c.int(), extra: c.int() })
      .refine(v => v.available.$gte(v.used.$plus(v.extra)));
    fc.assert(fc.property(fc.integer({ min: -10000, max: 10000 }), fc.integer({ min: -10000, max: 10000 }), fc.integer({ min: -10000, max: 10000 }), (available, used, extra) => {
      expect(schema.parse({ available, used, extra }).success).toBe(available >= used + extra);
    }), { numRuns: 300 });
  });

  it("matches Node on JSON and compares unordered containers structurally", () => {
    const value = fc.jsonValue().map(value => JSON.parse(JSON.stringify(value)) as unknown);
    expect(deepEqual(new Set([undefined, 0, {}]), new Set([new Set(), new Date(0), []]))).toBe(false);
    fc.assert(fc.property(value, value, fc.integer({ min: -1000000000, max: 1000000000 }), (a, b, timestamp) => {
      expect(deepEqual(a, b)).toBe(isDeepStrictEqual(a, b));
      expect(deepEqual(a, structuredClone(a))).toBe(true);
      expect(deepEqual(a, b)).toBe(deepEqual(b, a));
      const map = new Map<unknown, unknown>([["left", a], ["right", b], ["date", new Date(timestamp)]]);
      const reversed = new Map([...structuredClone(map)].reverse());
      expect(deepEqual(map, reversed)).toBe(true);
      reversed.set(Symbol("extra"), a);
      expect(deepEqual(map, reversed)).toBe(false);
      const set = new Set([a, b, new Date(timestamp)]);
      const reordered = new Set([...structuredClone(set)].reverse());
      expect(deepEqual(set, reordered)).toBe(true);
      reordered.add(Symbol("extra"));
      expect(deepEqual(set, reordered)).toBe(false);
    }), { numRuns: 300 });
  });

  it("prints string literals without changing their values or allowing interpolation", () => {
    fc.assert(fc.property(fc.oneof(fc.string(), fc.constantFrom("${process.exit()}", "\u2028\u2029", "\\\"'`")), value => {
      expect(runInNewContext(formatTypeScriptValue(value))).toBe(value);
    }), { numRuns: 300 });
  });
});


function counter(limit: number) {
  return c.machine("bounded property counter", {
    state: c.int().min(0).max(limit), command: c.enum(["next"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(limit), state.$plus(1), state) }),
  });
}

describe("generated finite-machine properties", () => {
  it("executes a bounded counter and exhaustively visits exactly its reachable states", () => {
    fc.assert(fc.property(fc.integer({ min: 1, max: 12 }), fc.integer({ min: 0, max: 30 }), (limit, steps) => {
      const machine = counter(limit);
      let state = 0;
      for (let index = 0; index < steps; index++) {
        state = c.runMachine(machine, state, "next").state;
        expect(state).toBe(Math.min(index + 1, limit));
      }
      expect(v.checkMachine(v.specifyMachine(machine, {}))).toStrictEqual({ status: "held", states: limit + 1, transitions: limit + 1 });
    }), { numRuns: 80 });
  });

  it("finds the shortest invariant violation and replays it to the same state", () => {
    fc.assert(fc.property(fc.integer({ min: 1, max: 12 }), fc.nat(100), (limit, value) => {
      const bound = value % limit;
      const machine = counter(limit);
      const report = v.checkMachine(v.specifyMachine(machine, { invariants: [c.invariant<number>("within bound", state => state.$lte(bound))] }));
      expect(report.status).toBe("broken");
      if (report.status !== "broken" || !report.counterexample) throw new Error("counterexample missing");
      expect(report.counterexample.commands).toStrictEqual(Array<string>(bound + 1).fill("next"));
      let state = 0;
      for (const command of report.counterexample.commands) state = c.runMachine(machine, state, command).state;
      expect(state).toBe(bound + 1);
    }), { numRuns: 80 });
  });
});
