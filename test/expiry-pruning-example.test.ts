import { describe, expect, it } from "vitest";
import * as fc from "fast-check";
import * as c from "../src/index.js";
import { baselineDecide, baselineImplementation } from "../examples/expiry-pruning/baseline.js";
import { decideExpiry, Read, expiryDecision, expiryImplementation, type Verdict } from "../examples/expiry-pruning/decision.js";
import { decodeLabel, encodeLabel, Expiry, type ReadResult } from "../examples/expiry-pruning/expiry.js";

const seed = 545;
const now = new Date("2026-12-23T12:00:00Z");
const reasons: ReadResult[] = [
  { error: Error("unavailable") },
  { expiry: { state: "unset" } },
  { expiry: { state: "invalid", value: "値\u0000\ud800" } },
  { expiry: { state: "recorded", expiresAt: new Date(+now + 1) } },
];
const expected: Verdict[] = [
  { verdict: "keep", reason: "readFailed" },
  { verdict: "keep", reason: "unset" },
  { verdict: "keep", reason: "invalid" },
  { verdict: "keep", reason: "notExpired" },
];

describe("expiry pruning: explicit and compact consumers", () => {
  it("proves all four input paths in both implementations", () => {
    for (const impl of [baselineImplementation, expiryImplementation]) {
      const report = c.verify(impl);
      expect(report.status).toBe("verified");
      expect(report.decisions).toHaveLength(4);
      expect(report.decisions.every(decision => decision.status === "verified")).toBe(true);
    }
  });

  it("preserves exact keep reasons and the equality boundary", () => {
    reasons.forEach((read, index) => {
      expect(decideExpiry(read, now)).toStrictEqual(expected[index]);
      expect(baselineDecide(read, now)).toStrictEqual(expected[index]);
    });
    for (const delta of [-1, 0, 1]) {
      const read = { expiry: { state: "recorded" as const, expiresAt: new Date(+now + delta) } };
      const verdict = delta <= 0 ? { verdict: "candidate" } : expected[3];
      expect(decideExpiry(read, now)).toStrictEqual(verdict);
      expect(baselineDecide(read, now)).toStrictEqual(verdict);
    }
  });

  it("matches an independent arithmetic oracle across the full valid Date range", () => {
    const date = fc.integer({ min: -8_640_000_000_000_000, max: 8_640_000_000_000_000 });
    fc.assert(fc.property(date, date, (expiry, reference) => {
      const read = { expiry: { state: "recorded" as const, expiresAt: new Date(expiry) } };
      const expected = expiry <= reference ? { verdict: "candidate" } : { verdict: "keep", reason: "notExpired" };
      expect(decideExpiry(read, new Date(reference))).toStrictEqual(expected);
      expect(baselineDecide(read, new Date(reference))).toStrictEqual(expected);
    }), { seed, numRuns: 300 });
  });

  it("refutes wrong reasons and an off-by-one date mutation", () => {
    const variants = [
      c.implement(expiryDecision, { cases: { ...expiryImplementation.cases, readFailed: c.always({ verdict: "keep", reason: "unset" }) } }),
      c.implement(expiryDecision, { cases: { ...expiryImplementation.cases, unset: c.always({ verdict: "keep", reason: "invalid" }) } }),
      c.implement(expiryDecision, { cases: { ...expiryImplementation.cases, invalid: c.always({ verdict: "keep", reason: "readFailed" }) } }),
      c.implement(expiryDecision, { cases: { ...expiryImplementation.cases, recorded: c.model("wrong-future-reason", read => ({
        result: c.choose(read.expiresAt.$lte(read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "unset" as const }),
      })) } }),
      c.implement(expiryDecision, { cases: { ...expiryImplementation.cases, recorded: c.model("strict-before", read => ({
        result: c.choose(read.expiresAt.$lt(read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "notExpired" as const }),
      })) } }),
    ];
    for (const mutant of variants) {
      const report = c.verify(mutant);
      expect(report.status).toBe("refuted");
      expect(report.decisions.some(decision => decision.status === "refuted")).toBe(true);
    }
  });

  it("only decodes full labels and preserves malformed text exactly", () => {
    expect(decodeLabel(undefined)).toStrictEqual({ state: "unset" });
    expect(decodeLabel("")).toStrictEqual({ state: "unset" });
    expect(decodeLabel("s-0000001")).toStrictEqual({ state: "recorded", expiresAt: new Date(1000) });
    for (const value of ["s--1", "s-1.2", "s-1\n", "s-８", "s-8640000000001", "s-0000000000000000", "☃", "\ud800"]) {
      expect(decodeLabel(value)).toStrictEqual({ state: "invalid", value });
      expect(decideExpiry({ expiry: decodeLabel(value) }, now)).toStrictEqual(expected[2]);
    }
    expect(() => encodeLabel(new Date(-1))).toThrow(RangeError);
    expect(() => encodeLabel(new Date(NaN))).toThrow(RangeError);
  });

  it("uses Chisel's existing structured codec without conflating it with the label codec", () => {
    for (const expiry of [decodeLabel(undefined), decodeLabel("s-123"), decodeLabel("\ud800e\u0301")]) {
      const encoded = c.encode(Expiry, expiry);
      expect(encoded.success).toBe(true);
      if (!encoded.success) throw Error("codec failed");
      const decoded = c.decode(Expiry, JSON.parse(JSON.stringify(encoded.value)));
      expect(decoded).toStrictEqual({ success: true, value: expiry });
    }
    const malformed = { state: "recorded", expiresAt: "not a date", now: now.toISOString() };
    const rejected = c.decode(Read, malformed);
    expect(rejected.success).toBe(false);
    if (rejected.success) throw Error("unexpected decode");
    expect(rejected.issues.some(issue => issue.path.includes("expiresAt"))).toBe(true);
    expect(() => c.decide(expiryImplementation, { state: "recorded", expiresAt: new Date(NaN), now })).toThrow(c.InvalidInputError);
  });

  it("roundtrips canonical labels at second resolution against a BigInt oracle", () => {
    fc.assert(fc.property(fc.integer({ min: 0, max: 8_640_000_000_000_000 }), milliseconds => {
      const expected = Number(BigInt(milliseconds) / 1000n * 1000n);
      const label = encodeLabel(new Date(milliseconds));
      expect(decodeLabel(label)).toStrictEqual({ state: "recorded", expiresAt: new Date(expected) });
    }), { seed, numRuns: 300 });
    for (const ms of [0, 999, 1000, 8_640_000_000_000_000]) {
      expect(decodeLabel(encodeLabel(new Date(ms)))).toStrictEqual({ state: "recorded", expiresAt: new Date(Math.floor(ms / 1000) * 1000) });
    }
  });
});
