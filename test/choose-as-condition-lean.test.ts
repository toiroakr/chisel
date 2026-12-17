import { describe, expect, it } from "vitest";
import * as c from "../src/lean/index.js";

// The package root is the function-based runtime: its `choose`, `and`, `or`, `not`, `implies`, `iff` and `ite` read a choose between conditions as well.
const B = c.behavior("nested-choose", {
  input: c.variants("k", { r: c.object({ x: c.boolean(), y: c.boolean() }) }),
  result: c.variants("o", { yes: c.object({}), no: c.object({}) }),
  effects: c.variants("t", { none: c.object({}) }),
});
type Fields = c.Terms<{ x: boolean; y: boolean }>;
// The four inputs in this order: false/false, false/true, true/false, true/true.
const answers = (condition: (input: Fields) => never): string[] => {
  const implementation = c.implement(B, {
    cases: { r: c.model("m", i => ({ result: c.choose(condition(i as Fields), { o: "yes" as const }, { o: "no" as const }), effects: [] })) },
    controls: {},
  });
  return [false, true].flatMap(x => [false, true].map(y => (c.performSync(implementation, { k: "r", x, y }) as { result: { o: string } }).result.o));
};
// "x and y agree": if x then y else not y.
const agree = (i: Fields) => c.choose(c.eq(i.x, true), c.eq(i.y, true), c.eq(i.y, false));

describe("a choose written as a condition, in the function-based runtime", () => {
  it("is read as the condition it chooses where it is the condition of another choose", () => {
    expect(answers(agree as never)).toStrictEqual(["yes", "no", "no", "yes"]);
  });
  it.each([
    ["not", (i: Fields) => c.not(agree(i)), ["no", "yes", "yes", "no"]],
    ["or", (i: Fields) => c.or(agree(i), c.and(c.eq(i.x, true), c.eq(i.y, false))), ["yes", "no", "yes", "yes"]],
    ["and", (i: Fields) => c.and(agree(i), c.eq(i.x, true)), ["no", "no", "no", "yes"]],
    ["implies", (i: Fields) => c.implies(agree(i), c.eq(i.x, true)), ["no", "yes", "yes", "yes"]],
    ["iff", (i: Fields) => c.iff(agree(i), c.eq(i.x, true)), ["no", "yes", "no", "yes"]],
    ["ite", (i: Fields) => c.ite(agree(i), c.eq(i.x, true), c.eq(i.y, true)), ["no", "yes", "no", "yes"]],
  ] as const)("%s reads it as the condition it chooses", (_name, condition, expected) => {
    expect(answers(condition as never)).toStrictEqual(expected);
  });
  it("refuses a place of the input as a branch, and a chain whose premise would be written 2^n times", () => {
    expect(() => answers(i => c.choose(c.eq(i.x, true), i.y as never, false) as never)).toThrow("must choose between conditions or booleans");
    const chain = (i: Fields) => Array.from({ length: 20 }).reduce<never>(previous => c.choose(previous, c.eq(i.x, true), c.eq(i.y, true)) as never, c.eq(i.x, true) as never);
    expect(() => answers(chain)).toThrow("nested too deep");
  });
  it("counts the comparisons through not, and and or, and does not expand shared branches 2^n times", () => {
    const wrapped = (i: Fields) => Array.from({ length: 20 }).reduce<never>(previous => c.choose(c.not(previous), c.eq(i.x, true), c.eq(i.y, true)) as never, c.eq(i.x, true) as never);
    expect(() => answers(wrapped)).toThrow("nested too deep");
    const shared = (i: Fields) => Array.from({ length: 30 }).reduce<never>(previous => c.choose(c.eq(i.x, true), previous, previous) as never, c.choose(c.eq(i.x, true), false, false) as never);
    const started = Date.now();
    expect(() => answers(shared)).toThrow("nested too deep");
    expect(Date.now() - started).toBeLessThan(1000);
    const wide = (i: Fields) => {
      const premise = c.and(...Array.from({ length: 100 }, () => c.eq(i.x, true)));
      return Array.from({ length: 6 }).reduce<never>(previous => c.choose(premise, previous, c.eq(i.y, true)) as never, c.eq(i.x, true) as never);
    };
    expect(() => answers(wide)).toThrow("nested too deep");
  });
});
