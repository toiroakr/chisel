import { describe, expect, it } from "vitest";
import * as lean from "../src/lean/index.js";
import * as full from "../src/index.js";

const corpus: unknown[] = [
  "a", "", "é", "\ud800", 1, null, undefined, true, [], {}, new Date(0), new Date(NaN), { a: "x" }, { a: 1 }, { a: "x", b: 2 }, { kind: "p", a: "x" },
  { kind: "q" }, { kind: "p" }, { kind: 3 }, [1], { a: undefined }, { a: new Date(5) },
  1.5, NaN, Infinity, 2 ** 60, false, ["a", "b"], ["a", 1], { x: "a", y: 2 }, "b", "e\u0301",
];

const pairs: [string, lean.Schema<unknown>, { parse(value: unknown): unknown }][] = [
  ["string", lean.string(), full.string()],
  ["rawString", lean.rawString(), full.rawString()],
  ["jsDate", lean.jsDate(), full.jsDate()],
  ["optional", lean.optional(lean.string()), full.string().optional()],
  ["object", lean.object({ a: lean.string() }), full.object({ a: full.string() })],
  ["object with optional", lean.object({ a: lean.optional(lean.string()) }), full.object({ a: full.string().optional() })],
  ["variants", lean.variants("kind", { p: lean.object({ a: lean.string() }), q: lean.object({}) }), full.variants("kind", { p: full.object({ a: full.string() }), q: full.object({}) })],
  ["string with a length bound", lean.pipe(lean.string(), lean.minLength(2), lean.maxLength(3)), full.string().min(2).max(3)],
  ["boolean", lean.boolean(), full.boolean()],
  ["number", lean.number(), full.number()],
  ["int", lean.int(), full.int()],
  ["literal", lean.literal("a"), full.literal("a")],
  ["enum", lean.enum(["a", "b"]), full.enum(["a", "b"])],
  ["array", lean.array(lean.string()), full.array(full.string())],
  ["record", lean.record(lean.string()), full.record(full.string())],
  ["named bound", lean.pipe(lean.string(), lean.check("not empty", self => lean.ne(self, ""))), full.string().refine("not empty", self => self.$ne(""))],
];

describe("the function-based schemas parse as the method-based ones do", () => {
  for (const [name, made, written] of pairs) {
    it(name, () => {
      for (const value of [...corpus, "ab", "abcd", "abc"]) expect(made.parse(value), String(JSON.stringify(value))).toStrictEqual(written.parse(value));
    });
  }
});
