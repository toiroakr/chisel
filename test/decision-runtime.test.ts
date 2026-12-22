import { expect, it, vi } from "vitest";
vi.resetModules();
const c = await import("../src/runtime.js");

it("rejects unknown and optional paths without loading the check hooks", () => {
  for (const key of ["enabled", "typo"]) {
    expect(() => c.decision("read", {
      input: c.object({ flags: c.object({ enabled: c.boolean().optional() }) }),
      result: c.boolean(),
      model: input => c.table(input, [[{ flags: { [key]: true } }, true], [c.otherwise, false]]),
    })).toThrow(/flags/);
  }
});

it("keeps the analysis wrapper out of the public scalar decision input", () => {
  const enabled = c.decision("enabled", {
    input: c.enum(["yes", "no"]), result: c.boolean(),
    model: input => c.choose(input.$eq("yes"), true, false),
  });
  expect(c.decide(enabled, "yes")).toBe(true);
  // @ts-expect-error decide accepts the raw enum only
  expect(() => c.decide(enabled, { value: "yes" })).toThrow(c.InvalidInputError);
});

it("does not let undefined turn a comparison into a wildcard", () => {
  for (const flag of [undefined, c.oneOf([true, undefined]), c.not(undefined as never)]) {
    expect(() => c.decision("read", {
      input: c.object({ flag: c.boolean() }), result: c.boolean(),
      model: input => c.table(input, [[{ flag } as never, true], [c.otherwise, false]]),
    })).toThrow(/undefined/);
  }
});
