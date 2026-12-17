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
