import { behavior, examples, int, object, variants } from "../../src/index.js";

export const doubling = behavior("doubling", {
  input: variants("kind", { value: object({ n: int() }) }),
  result: variants("type", { doubled: object({ n: int() }) }),
  effects: variants("type", { none: object({}) }),
});

export const doublingExamples = examples(doubling, {
  two: { given: { kind: "value", n: 2 }, expect: { result: { type: "doubled", n: 4 }, effects: [] } },
  three: { given: { kind: "value", n: 3 }, expect: { result: { type: "doubled", n: 6 }, effects: [] } },
});
