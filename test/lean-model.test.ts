import { describe, expect, it } from "vitest";
import * as lean from "../src/lean/index.js";
import * as full from "../src/index.js";

const inputs = [{ xs: [] }, { xs: [1] }, { xs: [3, 0, 2] }, { xs: [-1, 5] }, { xs: [2, 2] }];

const leanBehavior = lean.behavior("sample", {
  input: lean.variants("kind", { go: lean.object({ xs: lean.array(lean.int()) }) }),
  result: lean.variants("tag", { out: lean.object({ positive: lean.boolean(), any: lean.boolean(), flags: lean.array(lean.int()), largest: lean.int(), twice: lean.int(), total: lean.int(), label: lean.string() }) }),
  effects: lean.variants("kind", {}),
});
const leanRun = lean.implement(leanBehavior, { cases: { go: lean.model("go", input => ({
  result: {
    tag: "out" as const,
    positive: lean.choose(lean.all(input.xs, x => lean.gt(x, 0)), true, false),
    any: lean.choose(lean.any(input.xs, x => lean.gt(x, 2)), true, false),
    flags: lean.map(lean.int(), lean.int(), input.xs, x => lean.choose(lean.gt(x, 1), 1, 0)),
    largest: lean.fold(lean.int(), lean.int(), input.xs, 0, (largest, x) => lean.choose(lean.gt(x, largest), x, largest)),
    twice: lean.bind(lean.int(), 2, n => lean.choose(lean.gt(n, 1), 1, 0)),
    total: lean.fold(lean.int(), lean.int(), input.xs, 0, (sum, x) => lean.arithmetic("add", sum, x)),
    label: lean.concat("n=", lean.choose(lean.any(input.xs, x => lean.gt(x, 2)), "big", "small")),
  },
  effects: [],
})) } });

const fullBehavior = full.behavior("sample", {
  input: full.variants("kind", { go: full.object({ xs: full.array(full.int()) }) }),
  result: full.variants("tag", { out: full.object({ positive: full.boolean(), any: full.boolean(), flags: full.array(full.int()), largest: full.int(), twice: full.int(), total: full.int(), label: full.string() }) }),
  effects: full.variants("kind", {}),
});
const fullRun = full.implement(fullBehavior, { cases: { go: full.model("go", input => ({
  result: {
    tag: "out" as const,
    positive: full.choose(input.xs.$all(x => x.$gt(0)), true, false),
    any: full.choose(input.xs.$any(x => x.$gt(2)), true, false),
    flags: full.map(full.int(), full.int(), input.xs, x => full.choose(x.$gt(1), 1, 0)),
    largest: full.fold(full.int(), full.int(), input.xs, 0, (largest, x) => full.choose(x.$gt(largest), x, largest)),
    twice: full.bind(full.int(), 2, n => full.choose(n.$gt(1), 1, 0)),
    total: full.fold(full.int(), full.int(), input.xs, 0, (sum, x) => full.arithmetic("add", sum, x)),
    label: full.concat("n=", full.choose(input.xs.$any(x => x.$gt(2)), "big", "small")),
  },
  effects: [],
})) } });

describe("the function-based model nodes", () => {
  it.each(inputs)("answer as the method-based ones do for %j", given => {
    expect(lean.performSync(leanRun, { kind: "go", ...given })).toStrictEqual(full.performSync(fullRun, { kind: "go", ...given } as never));
  });

  it("are read by the analyses as the method-based ones are", async () => {
    const examples = full.examples(leanBehavior, {
      mixed: { given: { kind: "go", xs: [3, 0, 2] }, expect: { result: { tag: "out", positive: false, any: true, flags: [1, 0, 1], largest: 3, twice: 1, total: 5, label: "n=big" }, effects: [] } },
    });
    const report = await full.check(full.spec("sample", { examples, implementation: leanRun }));
    expect(report.failures).toStrictEqual([]);
  });
});
