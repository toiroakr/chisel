import { it, expect } from "vitest";
import "../src/checks.js";
import * as c from "../src/lean/index.js";
it("refuses a clause reading a rawString", () => {
  const In = c.variants("k", { r: c.object({ s: c.rawString() }) });
  const Out = c.variants("t", { ok: c.object({ s: c.rawString() }) });
  expect(() => c.behavior("b", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }),
    ensures: clause => [clause.always("same", (i, v) => c.eq(i.s as never, v.s as never))] })).toThrow(/rawString/);
});

it("refuses a clause that does not relate the input to the answer", () => {
  const In = c.variants("k", { r: c.object({ n: c.int() }) });
  const Out = c.variants("t", { ok: c.object({ n: c.int() }) });
  expect(() => c.behavior("b", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }),
    ensures: clause => [clause.always("answer only", (_i, v) => c.gte(v.n as never, 0 as never))] })).toThrow("Ensures answer only must relate the input to the answer; a law between fields of the answer goes on the result schema, with c.pipe(schema, c.check(...))");
});

it("sends a clause reading the input alone to the input schema", () => {
  const In = c.variants("k", { r: c.object({ n: c.int() }) });
  const Out = c.variants("t", { ok: c.object({ n: c.int() }) });
  expect(() => c.behavior("b", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }),
    ensures: clause => [clause.always("input only", i => c.gte(i.n as never, 0 as never))] })).toThrow("Ensures input only must relate the input to the answer; a law on the input goes on the input schema, with c.pipe(schema, c.check(...))");
});
