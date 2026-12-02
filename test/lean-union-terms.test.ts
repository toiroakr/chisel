import { describe, expect, expectTypeOf, it } from "vitest";
import * as c from "../src/lean/index.js";
import { verify } from "../src/index.js";
import type { Ref } from "../src/lean/rule.js";

const Read = c.variants("state", {
  readFailed: c.object({}),
  recorded: c.object({ expiresAt: c.jsDate(), now: c.jsDate() }),
  invalid: c.object({ value: c.rawString() }),
});
const Verdict = c.variants("verdict", {
  candidate: c.object({}),
  keep: c.object({ reason: c.enum(["readFailed", "invalid", "notExpired"]) }),
});
const None = c.variants("type", { none: c.object({}) });

const days = (n: number) => new Date(Date.UTC(2025, 0, n));

describe("terms of a union", () => {
  it("expose the fields of every case, typed by the cases that declare them", () => {
    c.behavior("typed-keys", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [
        clause.always("types", (read, answer) => {
          expectTypeOf(read.expiresAt).toEqualTypeOf<Ref<Date>>();
          expectTypeOf(read.value).toEqualTypeOf<Ref<string>>();
          expectTypeOf(read.state).toEqualTypeOf<Ref<"readFailed" | "recorded" | "invalid">>();
          // @ts-expect-error no case declares this field
          read.nothing;
          return c.or(c.eq(answer.verdict, "keep"), c.eq(read.state, "readFailed"));
        }),
      ],
    });
  });

  it("read a field of one case without a cast, once an earlier condition names the case", () => {
    const decide = c.behavior("decide", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [
        clause.always("only a passed expiry is a candidate", (read, answer) =>
          c.or(c.eq(answer.verdict, "keep"), c.and(c.eq(read.state, "recorded"), c.lte(read.expiresAt, read.now)))),
      ],
    });
    const model = (compare: typeof c.lte) => c.implement(decide, {
      cases: {
        readFailed: c.model("failed", () => ({ result: { verdict: "keep", reason: "readFailed" }, effects: [] })),
        invalid: c.model("invalid", () => ({ result: { verdict: "keep", reason: "invalid" }, effects: [] })),
        recorded: c.model("recorded", read => ({
          result: c.choose(compare(read.expiresAt, read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "notExpired" as const }),
          effects: [],
        })),
      },
      controls: {},
    });
    expect(verify(model(c.lte)).status).toBe("verified");
    const wrong = model(c.gte);
    expect(verify(wrong).status).not.toBe("verified");
    expect(() => c.performSync(wrong, { state: "recorded", expiresAt: days(5), now: days(2) })).toThrow(/Ensures only a passed expiry is a candidate does not hold/);
  });

  it("read an unnarrowed field of one case as absent in the others, so the comparison holds there", () => {
    const decide = c.behavior("unnarrowed", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [clause.always("a comparison with no case named", (read, answer) => c.or(c.eq(answer.verdict, "keep"), c.lte(read.expiresAt, read.now)))],
    });
    const answersCandidate = c.implement(decide, {
      cases: {
        readFailed: c.model("failed", () => ({ result: { verdict: "candidate" }, effects: [] })),
        invalid: c.model("invalid", () => ({ result: { verdict: "candidate" }, effects: [] })),
        recorded: c.model("recorded", () => ({ result: { verdict: "candidate" }, effects: [] })),
      },
      controls: {},
    });
    expect(c.performSync(answersCandidate, { state: "readFailed" }).result).toStrictEqual({ verdict: "candidate" });
  });
});

describe("a rule given for input cases", () => {
  const decide = c.behavior("given", {
    input: Read, result: Verdict, effects: None,
    ensures: clause => [
      c.given("a passed expiry is a candidate", ["recorded"], (read, answer) =>
        c.or(c.eq(answer.verdict, "candidate"), c.not(c.lte(read.expiresAt, read.now)))),
    ],
  });
  const implementation = (candidateWhen: typeof c.lte) => c.implement(decide, {
    cases: {
      readFailed: c.model("failed", () => ({ result: { verdict: "keep", reason: "readFailed" }, effects: [] })),
      invalid: c.model("invalid", () => ({ result: { verdict: "keep", reason: "invalid" }, effects: [] })),
      recorded: c.model("recorded", read => ({
        result: c.choose(candidateWhen(read.expiresAt, read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "notExpired" as const }),
        effects: [],
      })),
    },
    controls: {},
  });

  it("types the input as those cases", () => {
    c.behavior("given types", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [c.given("typed", ["recorded"], (read, answer) => {
        expectTypeOf(read.expiresAt).toEqualTypeOf<Ref<Date>>();
        // @ts-expect-error the recorded case declares no value
        read.value;
        return c.or(c.eq(answer.verdict, "candidate"), c.not(c.lte(read.expiresAt, read.now)));
      })],
    });
  });

  it("holds of the named cases and leaves the others alone", () => {
    const right = implementation(c.lte);
    expect(c.performSync(right, { state: "recorded", expiresAt: days(1), now: days(2) }).result).toStrictEqual({ verdict: "candidate" });
    expect(c.performSync(right, { state: "invalid", value: "x" }).result).toStrictEqual({ verdict: "keep", reason: "invalid" });
    expect(verify(right).status).toBe("verified");
  });

  it("is broken by an implementation that disagrees on a named case", () => {
    const wrong = implementation(c.lt);
    expect(() => c.performSync(wrong, { state: "recorded", expiresAt: days(2), now: days(2) })).toThrow(/Ensures a passed expiry is a candidate does not hold/);
    expect(verify(wrong).status).not.toBe("verified");
  });
});
