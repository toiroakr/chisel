import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

const input = c.variants("type", {
  quote: c.object({ speed: c.enum(["slow", "normal", "fast"]), tax: c.enum(["standard", "reduced"]) }),
});
const definition = c.behavior("quote", {
  input,
  result: c.object({ fee: c.int(), rate: c.int() }),
  effects: c.variants("type", {}),
});
const examples = c.examples(definition, {});

const feeOf = (value: { speed: any }) => c.choose(value.speed.$eq("slow"), 3, c.choose(value.speed.$eq("normal"), 5, 9));
const independent = c.implement(definition, {
  cases: { quote: c.model("independent", value => ({
    result: { fee: feeOf(value), rate: c.choose(value.tax.$eq("standard"), 10, 8) },
    effects: [],
  })) },
});
const summed = c.implement(definition, {
  cases: { quote: c.model("summed", value => ({
    result: { fee: c.arithmetic("add", feeOf(value), c.choose(value.tax.$eq("standard"), 10, 8)), rate: 0 },
    effects: [],
  })) },
});
const opaque = c.implement(definition, {
  cases: { quote: c.action("opaque", { run: value => ({ result: { fee: value.speed === "slow" ? 3 : 5, rate: value.tax === "standard" ? 10 : 8 }, effects: [] }) }) },
});

const pairsOf = async (implementation: typeof independent) =>
  (await c.check(c.spec("quote", { examples, implementation }))).measures.pairs;

describe("interaction groups of pair obligations", () => {
  it("owes no combination of two decisions written to different fields", async () => {
    const pairs = await pairsOf(independent);
    expect(pairs.obligations).toStrictEqual([]);
    expect(pairs.groups).toStrictEqual([{ case: "quote", status: "read", fields: [["speed"], ["tax"]] }]);
  });

  it("still owes every combination of decisions that are summed", async () => {
    const pairs = await pairsOf(summed);
    expect(pairs.obligations).toHaveLength(6);
    expect(pairs.groups).toStrictEqual([{ case: "quote", status: "read", fields: [["speed", "tax"]] }]);
  });

  it("owes what it always owed where the body cannot be read", async () => {
    const pairs = await pairsOf(opaque);
    expect(pairs.obligations).toHaveLength(6);
    expect(pairs.groups).toStrictEqual([{ case: "quote", status: "not read", fields: [] }]);
  });

  it("offers a subset of the rows it offered, none for the independent decisions", () => {
    const rows = (implementation: typeof independent) => c.generate(examples, implementation).rows.map(row => JSON.stringify(row.given));
    const before = rows(opaque);
    const after = rows(independent);
    expect(after.every(row => before.includes(row))).toBe(true);
    expect(after.length).toBeLessThan(before.length);
  });
});
