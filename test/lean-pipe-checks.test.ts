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
