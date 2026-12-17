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

  it("judges a mutant by the cases it changes, not by another case the model itself breaks", () => {
    const Two = c.behavior("two", {
      input: c.variants("kind", { a: c.object({ price: c.int().min(0).max(3) }), b: c.object({ price: c.int().min(0).max(3) }) }),
      result: c.int().min(0).max(3), effects: c.variants("kind", {}),
    });
    const impl = c.implement(Two, { cases: {
      a: c.model("a", input => ({ result: c.arithmetic("subtract", input.price, c.mutationSite("off", c.choose(input.price.$eq(99), 1, 0))), effects: [] })),
      b: c.model("b", input => ({ result: c.arithmetic("subtract", input.price, 5), effects: [] })),
    } });
    expect(c.verify(impl).status).toBe("refuted");
    expect(c.verify(impl, { mutants: { harmless: { off: 0 } } }).mutants).toMatchObject([{ status: "survived" }]);
  });

  it("hands a replacement function the context of each place once, whatever the number of cases", () => {
    const Two = c.behavior("two", {
      input: c.variants("kind", { a: c.object({ price: c.int().min(0).max(3) }), b: c.object({ price: c.int().min(0).max(3) }) }),
      result: c.int().min(0).max(3), effects: c.variants("kind", {}),
    });
    const site = (input: { price: never }) => c.mutationSite("off", c.choose((input as any).price.$eq(99), 1, 0));
    const impl = c.implement(Two, { cases: {
      a: c.model("a", input => ({ result: c.arithmetic("subtract", input.price, site(input as never) as never), effects: [] })),
      b: c.model("b", input => ({ result: c.arithmetic("subtract", input.price, site(input as never) as never), effects: [] })),
    } });
    let calls = 0;
    c.verify(impl, { mutants: { counted: { off: () => ++calls * 0 } } });
    expect(calls).toBe(2);
  });

  it("reads a condition replaced by a boolean as the choice settled that way", () => {
    const Zero = c.behavior("zero", { input: c.variants("kind", { q: c.object({ vip: c.boolean() }) }), result: c.int().min(0).max(0), effects: c.variants("kind", {}) });
    const impl = c.implement(Zero, { cases: { q: c.model("zero", q => ({ result: c.choose(c.mutationSite("cond", q.vip.$eq(true)), 0, 0), effects: [] })) } });
    const withYes = c.implement(Zero, { cases: { q: c.model("zero", q => ({ result: c.choose(c.mutationSite("cond", q.vip.$eq(true).$and(q.vip.$eq(false))), 1, 0), effects: [] })) } });
    expect(c.verify(impl, { mutants: { always: { cond: true } } }).mutants).toMatchObject([{ status: "survived" }]);
    expect(c.verify(withYes, { mutants: { always: { cond: true } } }).mutants).toMatchObject([{ status: "killed" }]);
  });

  it("refuses a boolean that replaces a rule inside and, or and not", () => {
    const Zero = c.behavior("zero", { input: c.variants("kind", { q: c.object({ vip: c.boolean(), other: c.boolean() }) }), result: c.int().min(0).max(1), effects: c.variants("kind", {}) });
    const impl = c.implement(Zero, { cases: { q: c.model("zero", q => ({ result: c.choose(c.mutationSite("cond", q.vip.$eq(true)).$and(q.other.$eq(true)), 1, 0), effects: [] })) } });
    expect(() => c.verify(impl, { mutants: { always: { cond: true } } })).toThrow("A boolean replaces a rule inside and");
  });

  it("reads a replacement that puts back what the place holds as a mutant the model survives", () => {
    const kept = c.implement(Price, { cases: { quote: c.model("price", quote => {
      const place = c.choose(quote.vip.$eq(true), 1, 0);
      return { result: c.arithmetic("subtract", quote.price, c.mutationSite("discount", place, place)), effects: [] };
    }) } });
    expect(c.verify(kept, { mutants: { "same place": { discount: (context: unknown) => context } } }).mutants).toMatchObject([{ status: "survived" }]);
  });

  it("finds a counterexample at a constant only the mutant writes", () => {
    const Wide = c.behavior("wide", { input: c.variants("kind", { q: c.object({ n: c.int().min(0) }) }), result: c.int().min(0).max(1), effects: c.variants("kind", {}) });
    const impl = c.implement(Wide, { cases: { q: c.model("wide", q => ({ result: c.mutationSite("pick", c.choose(q.n.$gt(1), 0, 0), q), effects: [] })) } });
    const report = c.verify(impl, { mutants: { "bigger answer": { pick: (q: any) => c.choose(q.n.$gt(7777777), 2, 0) } } });
    expect(report.mutants).toMatchObject([{ status: "killed", counterexample: { n: 7777778 } }]);
  });
});
