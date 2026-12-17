import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as runtime from "../src/runtime.js";

const Facts = c.variants("kind", {
  facts: c.object({
    owner: c.enum(["workspace", "application"]),
    labelled: c.boolean(),
    appId: c.enum(["absent", "own", "other"]),
  }),
});
type Answer = "own" | "conflict" | "unmanaged";
const Outcome = c.enum(["own", "conflict", "unmanaged"]);
const noEffects = c.variants("kind", {});

const classify = c.behavior("classify", {
  input: Facts,
  result: Outcome,
  effects: noEffects,
  ensures: clause => [
    clause.never("an application never owns a resource tagged with another app id", c.is({ owner: "application", appId: "other" }), "own"),
  ],
});
const model = (answerWhenOther: Answer) => c.model<c.Infer<typeof Facts>, Answer, never>("classify", () => ({
  result: c.cond<Answer>([
    [c.is({ labelled: false }), "unmanaged"],
    [c.is({ owner: "application", appId: "other" }), answerWhenOther],
    [c.is({ owner: "application", appId: c.not("absent") }), "own"],
    [c.is({ appId: c.oneOf(["absent", "own"]) }), "unmanaged"],
  ], "conflict"),
  effects: [],
}));
const implementationOf = (answerWhenOther: Answer) => c.implement(classify, { cases: { facts: model(answerWhenOther) } });
const run = (implementation: ReturnType<typeof implementationOf>, facts: Omit<c.Infer<typeof Facts>, "kind">) =>
  c.performSync(implementation, { kind: "facts", ...facts }).result;

describe("c.is, a condition written as the values it expects", () => {
  const implementation = implementationOf("conflict");

  it("holds when every field it names has that value, whatever the fields it leaves out hold", () => {
    expect(run(implementation, { owner: "workspace", labelled: false, appId: "own" })).toBe("unmanaged");
    expect(run(implementation, { owner: "application", labelled: true, appId: "other" })).toBe("conflict");
  });

  it("reads c.not(value) as any other value and c.oneOf([...]) as any of the values", () => {
    expect(run(implementation, { owner: "application", labelled: true, appId: "own" })).toBe("own");
    expect(run(implementation, { owner: "workspace", labelled: true, appId: "absent" })).toBe("unmanaged");
    expect(run(implementation, { owner: "workspace", labelled: true, appId: "other" })).toBe("conflict");
  });

  it("is a rule the model analysis reads, so each condition is a way of the decision", async () => {
    const report = await c.check(c.spec("classify", { implementation, examples: c.examples(classify, {}) }));
    const ways = report.measures.rules.status === "complete" ? report.measures.rules.rules.map(rule => rule.way) : [];
    expect(ways).toContain('$.labelled == false holds → otherwise');
    expect(ways.some(way => way.includes('$.appId != "absent" holds'))).toBe(true);
  });

  it("is also exported by the runtime entry", () => {
    expect(runtime.is).toBe(c.is);
    expect(runtime.oneOf).toBe(c.oneOf);
  });

  it("keeps c.not on a rule or a boolean as the negation it was", () => {
    expect(c.not(true)).toBe(false);
    expect(c.not(false)).toBe(true);
  });
});

describe("clause.never, a condition under which an answer is never given", () => {
  it("lets an implementation that keeps it answer", () => {
    expect(run(implementationOf("conflict"), { owner: "application", labelled: true, appId: "other" })).toBe("conflict");
  });

  it("makes an implementation that gives the answer under the condition fail, naming the clause", () => {
    expect(() => run(implementationOf("own"), { owner: "application", labelled: true, appId: "other" })).toThrow(
      /an application never owns a resource tagged with another app id/,
    );
  });

  it("does not hold the answer against an input the condition does not match", () => {
    expect(run(implementationOf("own"), { owner: "application", labelled: true, appId: "own" })).toBe("own");
  });

  it("is reported by the ensures measure, which names the clause", async () => {
    const report = await c.check(c.spec("classify", { implementation: implementationOf("conflict"), examples: c.examples(classify, {}) }));
    expect(report.ensures.rules.map(entry => entry.clause)).toContain("an application never owns a resource tagged with another app id");
  });
});

describe("c.is over nested fields and sums", () => {
  const Order = c.variants("kind", {
    order: c.object({
      pay: c.variants("kind", { card: c.object({ last4: c.string() }), cash: c.object({}) }),
      address: c.object({ country: c.enum(["JP", "US"]) }),
    }),
  });
  const verdict = c.behavior("verdict", {
    input: Order,
    result: c.variants("verdict", { ok: c.object({}), blocked: c.object({}) }),
    effects: c.variants("kind", {}),
    ensures: clause => [clause.never("a US cash order is never ok", c.is({ pay: { kind: "cash" }, address: { country: "US" } }), "ok")],
  });
  type Verdict = c.Infer<typeof verdict.result>;
  const implementationOf = (cashInUs: Verdict) => c.implement(verdict, { cases: { order: c.model<c.Infer<typeof Order>, Verdict, never>("verdict", () => ({
    result: c.cond<Verdict>([[c.is({ pay: { kind: "cash" }, address: { country: "US" } }), cashInUs]], { verdict: "ok" }),
    effects: [],
  })) } });
  const given = (pay: c.Infer<typeof Order>["pay"], country: "JP" | "US") => ({ kind: "order" as const, pay, address: { country } });

  it("reads a field of a nested object and the discriminant of a nested sum", () => {
    const implementation = implementationOf({ verdict: "blocked" });
    expect(c.performSync(implementation, given({ kind: "cash" }, "US")).result).toStrictEqual({ verdict: "blocked" });
    expect(c.performSync(implementation, given({ kind: "cash" }, "JP")).result).toStrictEqual({ verdict: "ok" });
    expect(c.performSync(implementation, given({ kind: "card", last4: "4242" }, "US")).result).toStrictEqual({ verdict: "ok" });
  });

  it("checks the names and values of c.is<Input> against the input", () => {
    type Input = { owner: "workspace" | "application" };
    c.is<Input>({ owner: "workspace" });
    // @ts-expect-error a misspelt field is refused once the input's type is given
    c.is<Input>({ owne: "workspace" });
    type Nullable = { address: { country: "US" | "JP"; city: string } | null };
    c.is<Nullable>({ address: { country: "US" } });
    c.is<Nullable>({ address: null });
    // @ts-expect-error a value the field does not take is refused
    c.is<Input>({ owner: "nobody" });
  });

  it("holds a clause.never over a sum result to the case's name", () => {
    expect(() => c.performSync(implementationOf({ verdict: "ok" }), given({ kind: "cash" }, "US"))).toThrow(/a US cash order is never ok/);
    expect(c.performSync(implementationOf({ verdict: "ok" }), given({ kind: "cash" }, "JP")).result).toStrictEqual({ verdict: "ok" });
  });

  it("refuses a c.is that names no field and a c.oneOf that names no value", () => {
    expect(() => c.is({})).toThrow(/names no field/);
    expect(() => c.is({ pay: {} })).toThrow(/names no field/);
    expect(() => c.oneOf([])).toThrow(/names no value/);
  });
});

describe("clause.only, c.oneOf as an answer, and c.is over a list", () => {
  const Many = c.enum(["own", "takeover", "conflict", "unmanaged"]);
  type Many = c.Infer<typeof Many>;
  const FactsOnly = c.object({
    owner: c.enum(["workspace", "application"]),
    labelled: c.boolean(),
    appId: c.enum(["absent", "own", "other"]),
  });
  const classifyMany = c.behavior("classify-many", {
    input: FactsOnly,
    result: Many,
    ensures: clause => [
      clause.only("only the workspace takes over", "takeover", c.is({ owner: "workspace" })),
      clause.only("only a labelled resource is owned or taken over", c.oneOf(["own", "takeover"]), c.is({ labelled: true })),
      clause.never("an unlabelled resource is never in conflict or owned", c.is({ labelled: false }), c.oneOf(["conflict", "own"])),
      clause.only("a conflict needs another app id or an application owner", "conflict", c.is([{ appId: "other" }, { owner: "application", labelled: true }])),
    ],
  });
  const implementationOf = (answer: Many) => c.implement(classifyMany, { model: () => answer });
  const perform = (answer: Many, facts: c.Infer<typeof FactsOnly>) => c.performSync(implementationOf(answer), facts);
  const workspace = { owner: "workspace", labelled: true, appId: "absent" } as const;
  const application = { owner: "application", labelled: true, appId: "own" } as const;

  it("lets an answer through where its condition holds, and refuses it elsewhere, naming the clause", () => {
    expect(perform("takeover", workspace)).toBe("takeover");
    expect(() => perform("takeover", application)).toThrow(/only the workspace takes over/);
  });

  it("takes a list of answers as c.oneOf, for only and for never alike", () => {
    expect(perform("unmanaged", { ...workspace, labelled: false })).toBe("unmanaged");
    expect(() => perform("conflict", { ...application, labelled: false })).toThrow(/an unlabelled resource is never in conflict or owned/);
    expect(() => perform("own", { ...workspace, labelled: false })).toThrow(/only a labelled resource is owned or taken over/);
    expect(perform("own", { ...application, labelled: true })).toBe("own");
  });

  it("reads c.is of a list as any of its conditions", () => {
    expect(perform("conflict", { owner: "workspace", labelled: true, appId: "other" })).toBe("conflict");
    expect(perform("conflict", application)).toBe("conflict");
    expect(() => perform("conflict", workspace)).toThrow(/a conflict needs another app id or an application owner/);
  });

  it("refuses c.is([]), since nothing would match it, as it refuses c.is({}), which everything would", () => {
    expect(() => c.is([])).toThrow(/c.is names no condition/);
    expect(() => c.is({})).toThrow(/c.is names no field/);
  });
});
