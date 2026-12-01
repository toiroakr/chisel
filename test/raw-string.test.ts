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
    expect(c.decode(c.rawString(), value)).toStrictEqual({ success: true, value });
  });

  it("stands in with a placeholder named after its field", () => {
    expect(c.object({ label: c.rawString() }).placeholder()).toStrictEqual({ label: "<label>" });
  });
});
