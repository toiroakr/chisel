import * as c from "../src/index.js";

// Three models of "the larger of two amounts": `maximum` and `swapped` spell it differently, `slipped` answers 0 where `b` is 7 and `a` is not greater (a=0, b=7 is where chisel finds it).
export const larger = c.behavior("larger", {
  input: c.variants("kind", { request: c.object({ a: c.int().min(0).max(100), b: c.int().min(0).max(100) }) }),
  result: c.int().min(0).max(100),
  effects: c.variants("kind", {}),
});
export const maximum = c.implement(larger, {
  cases: { request: c.model("maximum", input => ({ result: c.choose(input.a.$gte(input.b), input.a, input.b), effects: [] })) },
});
export const swapped = c.implement(larger, {
  cases: { request: c.model("swapped", input => ({ result: c.choose(input.b.$lte(input.a), input.a, input.b), effects: [] })) },
});
export const slipped = c.implement(larger, {
  cases: { request: c.model("slipped", input => ({ result: c.choose(input.a.$gt(input.b), input.a, c.choose(input.b.$eq(7), 0, input.b)), effects: [] })) },
});
