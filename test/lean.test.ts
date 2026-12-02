import { describe, expect, it } from "vitest";
import * as lean from "../src/lean/index.js";
import * as full from "../src/index.js";

const input = lean.variants("state", { recorded: lean.object({ expiresAt: lean.jsDate(), now: lean.jsDate(), name: lean.string(), raw: lean.rawString() }) });
const result = lean.variants("verdict", { candidate: lean.object({ name: lean.string() }), keep: lean.object({}) });
const effects = lean.variants("kind", {});

const expiry = lean.behavior("expiry", {
  input, result, effects,
  ensures: clause => [clause.when("candidate only when expired, named after the input", ["candidate"], (input, value) => lean.and(lean.lte(input.expiresAt, input.now), lean.eq(value.name, input.name)))],
});
const decide = lean.implement(expiry, { cases: { recorded: lean.model("decide", input => ({
  result: lean.choose(lean.lte(input.expiresAt, input.now), { verdict: "candidate" as const, name: input.name }, { verdict: "keep" as const }),
  effects: [],
})) } });

const given = (expiresAt: number, now: number) => ({ state: "recorded" as const, expiresAt: new Date(expiresAt), now: new Date(now), name: "a", raw: "a" });

describe("the function-based runtime", () => {
  it("runs a decision from the declaration", () => {
    expect(lean.performSync(decide, given(1, 2))).toStrictEqual({ result: { verdict: "candidate", name: "a" }, effects: [] });
    expect(lean.performSync(decide, given(3, 2))).toStrictEqual({ result: { verdict: "keep" }, effects: [] });
  });

  it("refuses input that is not the declared shape, naming each fault", () => {
    expect(() => lean.performSync(decide, { ...given(1, 2), expiresAt: "x" as never, extra: 1 } as never))
      .toThrow("Invalid input: $.expiresAt: Expected a valid Date; $.extra: Unexpected key");
  });

  it("holds the answer to the ensures clauses", () => {
    const wrong = lean.implement(expiry, { cases: { recorded: lean.model("wrong", input => ({ result: { verdict: "candidate" as const, name: input.name }, effects: [] })) } });
    expect(() => lean.performSync(wrong, given(3, 2))).toThrow("Ensures candidate only when expired, named after the input does not hold: and(input.expiresAt <= input.now, value.name == input.name)");
  });

  it("holds the answer to the part of a clause that relates it to the input, and verify refutes the model that breaks it", () => {
    const misnamed = lean.implement(expiry, { cases: { recorded: lean.model("misnamed", input => ({
      result: lean.choose(lean.lte(input.expiresAt, input.now), { verdict: "candidate" as const, name: "someone else" }, { verdict: "keep" as const }),
      effects: [],
    })) } });
    expect(() => lean.performSync(misnamed, given(1, 2))).toThrow("Ensures candidate only when expired, named after the input does not hold");
    expect(full.verify(misnamed).status).toBe("refuted");
  });

  it("gives the analyses the declaration it runs", async () => {
    const report = await full.check(full.spec("expiry", {
      examples: full.examples(expiry, {
        expired: { given: given(1, 2), expect: { result: { verdict: "candidate", name: "a" }, effects: [] } },
        fresh: { given: given(3, 2), expect: { result: { verdict: "keep" }, effects: [] } },
      }),
      implementation: decide,
    }));
    expect(report.failures).toStrictEqual([]);
  });

  it("is proved by verify, as the declaration the legacy builders write is", () => {
    expect(full.verify(decide).status).toBe("verified");
  });

  it("types the example rows of the analyses by the declaration", () => {
    expect(() => full.examples(expiry, {
      // @ts-expect-error a verdict the result does not declare
      bad: { given: given(1, 2), expect: { result: { verdict: "unknown" }, effects: [] } },
    })).not.toThrow();
  });
});
