import { it, expect } from "vitest";
import "../src/checks.js";
import * as c from "../src/lean/index.js";

const Effects = c.variants("e", { none: c.object({}) });
const read = (field: string) => c.check(self => c.gt((self as any)[field], 1));

it("leaves a rule that reads a field that may be left out to the checks, which run when a behavior reads the schema", () => {
  const Input = c.variants("k", { r: c.pipe(c.object({ a: c.optional(c.int()) }), read("a")) });
  expect(() => c.behavior("b", { input: Input, result: c.variants("t", { ok: c.object({}) }), effects: Effects })).toThrow(/may be left out/);
});

it("reads a schema nested in a result the same way", () => {
  const Result = c.variants("t", { ok: c.object({ items: c.array(c.pipe(c.object({ a: c.optional(c.int()) }), read("a"))) }) });
  expect(() => c.behavior("b", { input: c.variants("k", { r: c.object({}) }), result: Result, effects: Effects })).toThrow(/may be left out/);
});

it("builds the schema itself without any check, so the root carries none", () => {
  expect(() => c.pipe(c.object({ a: c.optional(c.int()) }), read("a"))).not.toThrow();
});

it("reads a behavior whose schemas hold literals, and a Date constant whose valueOf is overridden", () => {
  const Input = c.variants("k", { r: c.object({ kind: c.literal("x"), none: c.literal(null) }) });
  expect(() => c.behavior("b", { input: Input, result: c.variants("t", { ok: c.object({}) }), effects: Effects })).not.toThrow();
  const odd = new Date(1000);
  (odd as any).valueOf = () => 0;
  const behavior = c.behavior("odd", { input: c.variants("k", { r: c.object({}) }), result: c.variants("t", { ok: c.object({ at: c.jsDate() }) }), effects: Effects });
  const run = c.implement(behavior, { cases: { r: c.model("r", () => ({ result: { t: "ok" as const, at: odd }, effects: [] })) } as never, controls: {} });
  expect((c.performSync(run, { k: "r" } as never).result as { at: Date }).at.getTime()).toBe(1000);
});

it("refuses two invariants of one schema that share a name, as refine of the method-based runtime does", () => {
  const Input = c.variants("k", { r: c.pipe(c.object({ n: c.int() }), c.check("bound", self => c.gte((self as any).n, 0)), c.check("bound", self => c.lte((self as any).n, 9))) });
  expect(() => c.behavior("b", { input: Input, result: c.variants("t", { ok: c.object({}) }), effects: Effects })).toThrow(/Invariant bound is declared more than once/);
});
