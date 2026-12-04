import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { reportDocument } from "../src/index.js";
import { validate } from "./support/json-schema.js";
import schema from "../schema/report.schema.json" with { type: "json" };

// Three fields chosen on values of their own, none reading another: 2 + 2 + 4 = 8 ways.
const estimate = c.behavior("estimate", {
  input: c.variants("kind", { request: c.object({ a: c.int(), b: c.int(), d: c.int() }) }),
  result: c.object({ x: c.int(), y: c.int(), z: c.int() }),
  effects: c.variants("kind", {}),
});
const implementation = c.implement(estimate, {
  cases: {
    request: c.model("estimate", input => ({
      result: {
        x: c.choose(input.a.$gt(0), 1, 0),
        y: c.choose(input.b.$gt(0), 1, 0),
        z: c.choose(input.d.$gt(10), 3, c.choose(input.d.$gt(5), 2, c.choose(input.d.$gt(0), 1, 0))),
      },
      effects: [],
    })),
  },
});
const specification = c.spec("estimate", { examples: c.examples(estimate, {}), implementation });

describe("check with toTheEnd", () => {
  it("leaves the decision unmeasured without it and measures it with it, naming it as past the limit", async () => {
    const without = await c.check(specification, { feasibility: { ways: 4 } });
    const lifted = await c.check(specification, { feasibility: { ways: 4 }, toTheEnd: true });

    expect(without.measuredPastLimit).toStrictEqual([]);
    expect(without.toBeChangedFirst.map(change => change.decision)).toStrictEqual(["estimate"]);
    expect(without.measures.rules.status).toBe("unavailable");
    expect(lifted.toBeChangedFirst).toStrictEqual([]);
    expect(lifted.measuredPastLimit).toStrictEqual([{ decision: "estimate", ways: 8, limit: 4 }]);
    expect(lifted.measures.rules.status).not.toBe("unavailable");
    expect(c.modelChanges(specification, { feasibility: { ways: 4 }, toTheEnd: true })).toStrictEqual([]);
    expect(() => c.modelChanges(specification, { feasibility: { ways: 0 }, toTheEnd: true })).toThrow("feasibility.ways");
    expect(validate(schema as never, reportDocument([lifted], { id: "x", name: "x" }))).toStrictEqual([]);
  });

  it("names nothing as past the limit where the decision was within it, and an unmeasured run is not satisfied", async () => {
    expect((await c.check(specification, { toTheEnd: true })).measuredPastLimit).toStrictEqual([]);
    expect((await c.check(specification, { feasibility: { ways: 4 } })).verdict).toBe("not_satisfied");
  });
});
