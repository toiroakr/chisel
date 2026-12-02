import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

describe("rawString", () => {
  it("carries a decomposed string without normalizing it", () => {
    const decomposed = "é";

    expect(c.rawString().parse(decomposed)).toStrictEqual({ success: true, value: decomposed });
  });

  it("accepts an unpaired surrogate that string() refuses", () => {
    expect(c.rawString().parse("\ud800")).toStrictEqual({ success: true, value: "\ud800" });
    expect(c.string().parse("\ud800").success).toBe(false);
  });

  it("refuses a value that is not a string", () => {
    expect(c.rawString().parse(1)).toStrictEqual({
      success: false,
      issues: [{ path: "$", message: "Expected a string" }],
    });
  });

  it("is compared as written when a recorded answer is checked", async () => {
    const definition = c.behavior("echo", { input: c.variants("kind", { input: c.object({}) }), result: c.rawString(), effects: c.variants("kind", {}) });
    const rows = c.examples(definition, { text: { given: { kind: "input" }, expect: { result: "e\u0301", effects: [] } } });

    expect((await c.test(rows, () => ({ result: "e\u0301", effects: [] }))).failures).toStrictEqual([]);
    expect((await c.test(rows, () => ({ result: "\u00e9", effects: [] }))).failures).toHaveLength(1);
  });

  it("round-trips through the JSON boundary unchanged", () => {
    const value = "é\ud800";

    const encoded = c.encode(c.rawString(), value);
    expect(encoded).toStrictEqual({ success: true, value });
    const sent = JSON.parse(JSON.stringify((encoded as { value: unknown }).value));
    expect(sent).toBe(value);
    expect(c.decode(c.rawString(), sent)).toStrictEqual({ success: true, value });
  });

  it("stands in with a placeholder named after its field", () => {
    expect(c.object({ label: c.rawString() }).placeholder()).toStrictEqual({ label: "<label>" });
  });
});

describe("a rawString is carried, never read", () => {
  const input = (field: ReturnType<typeof c.rawString>) => c.variants("kind", { input: c.object({ label: field }) });

  const reads: [string, (v: any) => any][] = [
    ["an equality", v => v.label.$eq("\u00e9")],
    ["an ordering", v => v.label.$lt("z")],
    ["a length", v => v.label.$length().$gte(1)],
    ["a transform", v => v.label.$trim().$eq("x")],
    ["a relation", v => v.label.$startsWith("x")],
  ];

  it.for(reads)("refuses %s in an invariant", ([, rule]) => {
    expect(() => c.object({ label: c.rawString() }).refine(rule)).toThrow(
      "refine reads $.label, a rawString, which is only carried: compare a string() instead",
    );
  });

  it("refuses a guard reading it", () => {
    const behavior = c.behavior("guarded", { input: input(c.rawString()), result: c.object({}), effects: c.variants("kind", {}) });

    expect(() => c.implement(behavior, { cases: { input: c.action("a", {
      guards: i => [i.label.$eq("x").$else(() => ({ result: {}, effects: [] }))],
      run: () => ({ result: {}, effects: [] }),
    }) } })).toThrow("reads $.label, a rawString, which is only carried");
  });

  it("refuses a model condition reading it", () => {
    const behavior = c.behavior("chosen", { input: input(c.rawString()), result: c.variants("out", { a: c.object({}), b: c.object({}) }), effects: c.variants("kind", {}) });

    expect(() => c.implement(behavior, { cases: { input: c.model("m", i => ({
      result: c.choose(i.label.$eq("x"), { out: "a" as const }, { out: "b" as const }),
      effects: [],
    })) } })).toThrow("reads $.label, a rawString, which is only carried");
  });

  it("refuses an ensures clause reading it", () => {
    expect(() => c.behavior("ensured", {
      input: input(c.rawString()), result: c.object({ label: c.string() }), effects: c.variants("kind", {}),
      ensures: clause => [clause.always("same", (i: any, o: any) => i.label.$eq(o.label))],
    })).toThrow("a rawString, which is only carried");
  });

  it("refuses concat with a rawString operand", () => {
    const behavior = c.behavior("joined", { input: input(c.rawString()), result: c.string(), effects: c.variants("kind", {}) });

    expect(() => c.implement(behavior, { cases: { input: c.model("j", i => ({ result: c.concat(i.label, "!"), effects: [] })) } }))
      .toThrow("reads $.label, a rawString, which is only carried");
  });

  it("refuses concat of a rawString that a choice hands on", () => {
    const behavior = c.behavior("chosen", { input: c.variants("kind", { input: c.object({ label: c.rawString(), on: c.boolean() }) }), result: c.string(), effects: c.variants("kind", {}) });

    expect(() => c.implement(behavior, { cases: { input: c.model("j", i => ({ result: c.concat(c.choose(i.on.$eq(true), i.label, ""), ""), effects: [] })) } }))
      .toThrow("a rawString, which is only carried");
  });

  it("refuses concat of what a dependency answers as a rawString", () => {
    const behavior = c.behavior("fetched", {
      input: c.variants("kind", { input: c.object({ key: c.string() }) }), result: c.string(), effects: c.variants("kind", {}),
      dependencies: { fetch: c.dependency(c.string(), c.rawString()) },
    });

    expect(() => c.implement(behavior, { cases: { input: c.model("j", (i, deps) => ({ result: c.concat(c.call(deps.fetch, i.key), "!"), effects: [] })) } }))
      .toThrow("a rawString, which is only carried");
  });

  it("still lets a model pass it through unchanged", async () => {
    const behavior = c.behavior("echo", { input: input(c.rawString()), result: c.object({ label: c.rawString() }), effects: c.variants("kind", {}) });
    const echo = c.implement(behavior, { cases: { input: c.model("e", i => ({ result: { label: i.label }, effects: [] })) } });

    expect(await c.perform(echo, { kind: "input", label: "e\u0301\ud800" })).toStrictEqual({ result: { label: "e\u0301\ud800" }, effects: [] });
  });

  it("keeps a text constant of a model as written", async () => {
    const behavior = c.behavior("fixed", { input: c.variants("kind", { input: c.object({}) }), result: c.rawString(), effects: c.variants("kind", {}) });
    const fixed = c.implement(behavior, { cases: { input: c.model("f", () => ({ result: "e\u0301\ud800", effects: [] })) } });

    expect(await c.perform(fixed, { kind: "input" })).toStrictEqual({ result: "e\u0301\ud800", effects: [] });
  });
});

describe("a string answered into a rawString", () => {
  it("composes, since every string is a rawString", () => {
    const first = c.behavior("first", { input: c.variants("k", { i: c.object({}) }), result: c.variants("t", { r: c.object({ v: c.string() }) }), effects: c.variants("k", {}) });
    const second = c.behavior("second", { input: c.variants("t", { r: c.object({ v: c.rawString() }) }), result: c.variants("t", { o: c.object({}) }), effects: c.variants("k", {}) });

    expect(() => c.compose("both", [
      c.implement(first, { cases: { i: c.model("a", () => ({ result: { t: "r" as const, v: "x" }, effects: [] })) } }),
      c.implement(second, { cases: { r: c.model("b", () => ({ result: { t: "o" as const }, effects: [] })) } }),
    ])).not.toThrow();
  });
});
