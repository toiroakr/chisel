import { describe, expect, it } from "vitest";
import * as c from "../src/lean/index.js";
import * as full from "../src/index.js";
import { describe as describeRule } from "../src/lean/rule.js";

describe("things the function-based root keeps to itself", () => {
  it("copies a Date bound when the rule is made, so changing it later changes nothing", () => {
    const bound = new Date("2025-01-01T00:00:00.000Z");
    const rule = c.check(self => c.lte(self as never, bound as never));
    bound.setTime(0);
    expect(describeRule(rule)).toContain("2025-01-01T00:00:00.000Z");
  });

  it("hands each run its own Date, and leaves the template it was given unfrozen", () => {
    const template = { result: { at: new Date(1000), nested: { n: 1 } }, effects: [] as never[] };
    const Out = c.variants("t", { ok: c.object({ at: c.jsDate(), nested: c.object({ n: c.int() }) }) });
    const behavior = c.behavior("fresh", { input: c.variants("k", { r: c.object({}) }), result: Out, effects: c.variants("e", { none: c.object({}) }) });
    const implementation = c.implement(behavior, { cases: { r: c.model("r", () => ({ ...template, result: { t: "ok" as const, at: new Date(1000), nested: { n: 1 } } })) } as never, controls: {} });
    const first = c.performSync(implementation, { k: "r" } as never) as { result: { at: Date } };
    first.result.at.setTime(0);
    const second = c.performSync(implementation, { k: "r" } as never) as { result: { at: Date } };
    expect(second.result.at.getTime()).toBe(1000);
    expect(Object.isFrozen(template.result.nested)).toBe(false);
  });
});

describe("what the method-based runtime and the analyses accept", () => {
  it("refuses an invalid Date written in a model", () => {
    expect(() => full.model("x", () => ({ result: { at: new Date(Number.NaN) } }) as never)).toThrow(/invalid Date/);
  });

  it("proves a model that hands a rawString input on as a rawString result", () => {
    const In = c.variants("k", { r: c.object({ s: c.rawString() }) });
    const Out = c.variants("t", { ok: c.object({ s: c.rawString() }) });
    const behavior = c.behavior("pass", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }) });
    const implementation = c.implement(behavior, { cases: { r: c.model("r", (x: any) => ({ result: { t: "ok", s: x.s }, effects: [] })) } as never, controls: {} });
    expect(full.verify(implementation).status).toBe("verified");
  });
});

describe("a quantifier in a rule on the whole value", () => {
  it("keeps the root input, so length of it still measures the array", () => {
    const schema = c.pipe(c.array(c.int()), c.check(xs => c.all(xs as never, (x: any) => c.lte(x, c.length(xs as never) as never))));
    expect(schema.parse([1]).success).toBe(true);
    expect(schema.parse([2]).success).toBe(false);
  });
});
