import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

type Fields = c.TermOf<{ x: boolean; y: boolean }>;
const B = c.behavior("nested-choose", {
  input: c.variants("k", { r: c.object({ x: c.boolean(), y: c.boolean() }) }),
  result: c.variants("o", { yes: c.object({}), no: c.object({}) }),
  effects: c.variants("t", { none: c.object({}) }),
});
// Where x and y stand as the four inputs, in this order: false/false, false/true, true/false, true/true.
const answers = (condition: (input: Fields) => Parameters<typeof c.choose>[0] | boolean): string[] => {
  const implementation = c.implement(B, {
    cases: { r: c.model("m", i => ({ result: c.choose(condition(i as never) as never, { o: "yes" as const }, { o: "no" as const }), effects: [] })) },
    controls: {},
  });
  return [false, true].flatMap(x => [false, true].map(y => c.performSync(implementation, { k: "r", x, y }).result.o));
};
// "x and y agree": if x then y else not y.
const agree = (i: Fields) => c.choose(i.x.$eq(true), i.y.$eq(true), i.y.$eq(false));

describe("a choose written as the condition of another choose", () => {
  it("is read as the condition it chooses, so x and y agreeing answers yes", () => {
    expect(answers(agree)).toStrictEqual(["yes", "no", "no", "yes"]);
  });
  it("reads a choose that is itself the branch of one", () => {
    // if x then (if y then true else false) else (if y then false else true)
    const nested = (i: Fields) => c.choose(i.x.$eq(true), c.choose(i.y.$eq(true), true, false), c.choose(i.y.$eq(true), false, true));
    expect(answers(nested)).toStrictEqual(["yes", "no", "no", "yes"]);
  });
  it("reads a choose between constants as the constant", () => {
    expect(answers(i => c.choose(i.x.$eq(true), true, true))).toStrictEqual(["yes", "yes", "yes", "yes"]);
    expect(answers(i => c.choose(i.x.$eq(true), true, false))).toStrictEqual(["no", "no", "yes", "yes"]);
  });
  it("refuses a branch that is neither a condition nor a boolean, naming what it is", () => {
    expect(() => answers(i => c.choose(i.x.$eq(true), 1 as never, i.y.$eq(true)))).toThrow("A choose used as a condition must choose between conditions or booleans");
  });
});

describe("what a choose may stand for as a condition", () => {
  it("refuses a place of the input as a branch, since one left out would hold as true does", () => {
    expect(() => answers(i => c.choose(i.x.$eq(true), i.y as never, false))).toThrow("a place of the input (write `.$eq(true)`)");
  });
  it("refuses a chain whose premise would be written 2^n times, instead of running for ever", () => {
    const chain = (i: Fields) => Array.from({ length: 20 }).reduce<Parameters<typeof c.choose>[0]>(previous => c.choose(previous, i.x.$eq(true), i.y.$eq(true)) as never, i.x.$eq(true));
    expect(() => answers(chain)).toThrow("is nested so deep");
  });
  it("counts the comparisons through not, and and or, so wrapping a chain in them does not hide its size", () => {
    const chain = (i: Fields) => Array.from({ length: 20 }).reduce<Parameters<typeof c.choose>[0]>(previous => c.choose(c.not(previous as never), i.x.$eq(true), i.y.$eq(true)) as never, i.x.$eq(true));
    expect(() => answers(chain)).toThrow("is nested so deep");
  });
  it("refuses a chain whose branches are the same node without expanding it 2^n times", () => {
    const shared = (i: Fields) => Array.from({ length: 30 }).reduce<Parameters<typeof c.choose>[0]>(previous => c.choose(i.x.$eq(true), previous as never, previous as never) as never, c.choose(i.x.$eq(true), false, false));
    const started = Date.now();
    expect(() => answers(shared)).toThrow("is nested so deep");
    expect(Date.now() - started).toBeLessThan(1000);
  });
  it("counts a premise that is itself a long and as the comparisons it holds", () => {
    const wide = (i: Fields) => {
      const premise = c.and(...Array.from({ length: 100 }, () => i.x.$eq(true)));
      return Array.from({ length: 6 }).reduce<Parameters<typeof c.choose>[0]>(previous => c.choose(premise as never, previous as never, i.y.$eq(true)) as never, i.x.$eq(true));
    };
    expect(() => answers(wide)).toThrow("is nested so deep");
  });
  it("keeps a chain of a few as it is", () => {
    const chain = (i: Fields) => Array.from({ length: 3 }).reduce<Parameters<typeof c.choose>[0]>(previous => c.choose(previous, i.x.$eq(true), i.y.$eq(true)) as never, i.x.$eq(true));
    expect(answers(chain)).toHaveLength(4);
  });
});

describe("a choose given to the combinators of conditions", () => {
  it.each([
    ["not", (i: Parameters<typeof agree>[0]) => c.not(agree(i)), ["no", "yes", "yes", "no"]],
    ["or", (i: Parameters<typeof agree>[0]) => c.or(agree(i), i.x.$eq(true).$and(i.y.$eq(false))), ["yes", "no", "yes", "yes"]],
    ["and", (i: Parameters<typeof agree>[0]) => c.and(agree(i), i.x.$eq(true)), ["no", "no", "no", "yes"]],
    ["implies", (i: Parameters<typeof agree>[0]) => c.implies(agree(i), i.x.$eq(true)), ["no", "yes", "yes", "yes"]],
    ["iff", (i: Parameters<typeof agree>[0]) => c.iff(agree(i), i.x.$eq(true)), ["no", "yes", "no", "yes"]],
    ["ite", (i: Parameters<typeof agree>[0]) => c.ite(agree(i), i.x.$eq(true), i.y.$eq(true)), ["no", "yes", "no", "yes"]],
  ] as const)("%s reads it as the condition it chooses", (_name, condition, expected) => {
    expect(answers(condition as never)).toStrictEqual(expected);
  });
});

describe("what the reading leaves as it was", () => {
  it("takes a rule that was copied (and so lost its $and) as the premise of a choose", () => {
    const copy = (i: Fields) => c.choose({ ...i.x.$eq(true) } as c.Rule, i.y.$eq(true), i.y.$eq(false));
    expect(answers(copy)).toStrictEqual(["yes", "no", "no", "yes"]);
    expect(answers(i => c.and(copy(i), i.x.$eq(true)))).toStrictEqual(["no", "no", "no", "yes"]);
  });
  it("lets c.ite choose between two records of booleans under a choose as its condition", () => {
    const flags = (i: Fields) => c.ite(agree(i), { a: i.x.$eq(true), b: true }, { a: false, b: i.y.$eq(true) });
    expect(answers(i => flags(i).a)).toStrictEqual(["no", "no", "no", "yes"]);
    expect(answers(i => flags(i).b)).toStrictEqual(["yes", "yes", "no", "yes"]);
  });
  it("takes a choose as a condition of c.cond and c.select", () => {
    expect(answers(i => c.select([[agree(i), true]], false))).toStrictEqual(["yes", "no", "no", "yes"]);
  });
});
