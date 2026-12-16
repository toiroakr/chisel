import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as lean from "../src/lean/index.js";

describe("method-based runtime", () => {
  const input = c.variants("kind", { given: c.object({ count: c.int() }) });
  const result = c.variants("outcome", { yes: c.object({ count: c.int() }) });
  const effects = c.variants("type", {});

  it("lets always() take iff and implies of two rules without a cast", () => {
    const behavior = c.behavior("check", {
      input, result, effects,
      ensures: clause => [
        clause.always("iff of rules", (read, answer) => c.iff(read.count.$gte(1), answer.count.$gte(1))),
        clause.always("implies of rules", (read, answer) => c.implies(read.count.$gte(1), answer.count.$gte(1))),
      ],
    });

    expect(behavior.ensures).toHaveLength(2);
  });

  it("keeps the wider type when a side is a boolean, which always() refuses", () => {
    c.behavior("check", {
      input, result, effects,
      ensures: clause => [
        // @ts-expect-error a boolean on one side leaves the answer boolean | rule
        clause.always("iff with true", (read, answer) => c.iff(true, read.count.$eq(answer.count))),
        // @ts-expect-error a boolean on one side leaves the answer boolean | rule
        clause.always("implies with false", (read, answer) => c.implies(read.count.$eq(answer.count), false)),
      ],
    });
  });
});

describe("function-based runtime", () => {
  const input = lean.variants("kind", { given: lean.object({ count: lean.int() }) });
  const result = lean.variants("outcome", { yes: lean.object({ count: lean.int() }) });
  const effects = lean.variants("type", { none: lean.object({}) });

  it("lets always() take iff and implies of two rules without a cast", () => {
    const behavior = lean.behavior("check", {
      input, result, effects,
      ensures: clause => [
        clause.always("iff of rules", (read, answer) => lean.iff(lean.gte(read.count, 1), lean.gte(answer.count, 1))),
        clause.always("implies of rules", (read, answer) => lean.implies(lean.gte(read.count, 1), lean.gte(answer.count, 1))),
      ],
    });

    expect(behavior.ensures).toHaveLength(2);
  });

  it("keeps the wider type when a side is a boolean, which always() refuses", () => {
    lean.behavior("check", {
      input, result, effects,
      ensures: clause => [
        // @ts-expect-error a boolean on one side leaves the answer boolean | rule
        clause.always("iff with true", (read, answer) => lean.iff(true, lean.eq(read.count, answer.count))),
        // @ts-expect-error a boolean on one side leaves the answer boolean | rule
        clause.always("implies with false", (read, answer) => lean.implies(lean.eq(read.count, answer.count), false)),
      ],
    });
  });
});
