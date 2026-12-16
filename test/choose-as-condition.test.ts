import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

type Fields = c.TermOf<{ x: boolean; y: boolean }>;
const B = c.behavior("nested-choose", {
  input: c.variants("k", { r: c.object({ x: c.boolean(), y: c.boolean() }) }),
  result: c.variants("o", { yes: c.object({}), no: c.object({}) }),
  effects: c.variants("t", { none: c.object({}) }),
});
// Where x and y stand as the four inputs, in this order: false/false, false/true, true/false, true/true.
const answers = (condition: (input: Fields) => Parameters<typeof c.choose>[0]): string[] => {
  const implementation = c.implement(B, {
    cases: { r: c.model("m", i => ({ result: c.choose(condition(i as never), { o: "yes" as const }, { o: "no" as const }), effects: [] })) },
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
