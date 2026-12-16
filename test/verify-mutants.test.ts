import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

// A discount is taken off a price of 0..3; the answer may be at most 1 below the price.
const Price = c.behavior("price", {
  input: c.variants("kind", { quote: c.object({ price: c.int().min(0).max(3), vip: c.boolean() }) }),
  result: c.int().min(-5).max(3),
  effects: c.variants("kind", {}),
  ensures: clause => [clause.always("at most 1 off", (input, value) => value.$gte(input.price.$minus(1)))],
});
const priced = c.implement(Price, { cases: { quote: c.model("price", quote => ({
  result: c.arithmetic("subtract", quote.price, c.mutationSite("discount", c.choose(quote.vip.$eq(true), 0, 0))), effects: [],
})) } });

describe("verify with mutants", () => {
  it("reports no mutants unless some are asked for", () => {
    expect(c.verify(priced).mutants).toBeUndefined();
  });

  it("kills a mutant that breaks a clause on some input, with that input", () => {
    const report = c.verify(priced, { mutants: { "takes 4 off": { discount: 4 } } });
    expect(report.status).toBe("verified");
    expect(report.mutants).toMatchObject([{ name: "takes 4 off", status: "killed", counterexample: { kind: "quote" } }]);
  });

  it("reports a mutant that still keeps every clause as surviving", () => {
    const report = c.verify(priced, { mutants: { "takes 1 off": { discount: 1 } } });
    expect(report.mutants).toMatchObject([{ name: "takes 1 off", status: "survived" }]);
  });

  it("hands a replacement written as a function the context of the place", () => {
    const named = c.implement(Price, { cases: { quote: c.model("price", quote => ({
      result: c.arithmetic("subtract", quote.price, c.mutationSite("discount", c.choose(quote.vip.$eq(true), 0, 0), { most: 1 })), effects: [],
    })) } });
    const report = c.verify(named, { mutants: { "four times the most": { discount: (context: unknown) => (context as { most: number }).most * 4 } } });
    expect(report.mutants).toMatchObject([{ status: "killed" }]);
  });

  it("refuses a mutant that names a place the model does not declare", () => {
    expect(() => c.verify(priced, { mutants: { typo: { discont: 4 } } })).toThrow("Mutant typo replaces discont, which the model does not declare as a mutation site (it declares: discount)");
  });

  it("refuses a mutant that replaces nothing", () => {
    expect(() => c.verify(priced, { mutants: { empty: {} } })).toThrow("Mutant empty replaces no mutation site");
  });

  it("answers as it did for the unchanged model", () => {
    const plain = c.implement(Price, { cases: { quote: c.model("price", quote => ({
      result: c.arithmetic("subtract", quote.price, c.choose(quote.vip.$eq(true), 0, 0)), effects: [],
    })) } });
    expect(c.verify(priced)).toStrictEqual(c.verify(plain));
  });
});
