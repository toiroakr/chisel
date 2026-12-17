import { describe, expect, expectTypeOf, it } from "vitest";
import * as c from "../src/index.js";
import * as lean from "../src/lean/index.js";

const Facts = c.variants("kind", {
  facts: c.object({ labelled: c.boolean(), owner: c.enum(["workspace", "application"]) }),
});
const Outcome = c.enum(["own", "unmanaged"]);

const classify = c.behavior("classify", { input: Facts, result: Outcome });
const classification = c.implement(classify, {
  cases: {
    facts: c.model<c.Infer<typeof Facts>, "own" | "unmanaged", never>("classify", () => ({
      result: c.cond<"own" | "unmanaged">([[c.is({ labelled: true }), "own"]], "unmanaged"),
    })),
  },
});
const given = { kind: "facts", labelled: true, owner: "workspace" } as const;

describe("a behavior that declares no effects", () => {
  it("answers with the result itself from performSync and perform", async () => {
    expect(c.performSync(classification, given)).toBe("own");
    expect(await c.perform(classification, { ...given, labelled: false })).toBe("unmanaged");
    expectTypeOf(c.performSync(classification, given)).toEqualTypeOf<"own" | "unmanaged">();
  });

  it("keeps { result, effects } for a behavior that writes effects, even with none", () => {
    const written = c.behavior("written", { input: Facts, result: Outcome, effects: c.variants("kind", {}) });
    const implementation = c.implement(written, {
      cases: { facts: c.model<c.Infer<typeof Facts>, "own" | "unmanaged", never>("written", () => ({ result: "own", effects: [] })) },
    });
    expect(c.performSync(implementation, given)).toStrictEqual({ result: "own", effects: [] });
  });

  it("reads an example's expect as the result and passes a subject that answers the result", async () => {
    const rows = c.examples(classify, {
      labelled: { given, expect: "own" },
      unlabelled: { given: { ...given, labelled: false }, expect: "unmanaged" },
      open: { given, expect: c.todo("decide later") },
    });
    const outcome = await c.test(rows, input => c.performSync(classification, input));
    expect(outcome.failures).toStrictEqual([]);
    expect(outcome.skipped.map(row => row.name)).toStrictEqual(["open"]);
    const wrong = await c.test(rows, () => "unmanaged");
    expect(wrong.failures.map(row => row.name)).toStrictEqual(["labelled"]);
  });

  it("is checked against its examples", async () => {
    const rows = c.examples(classify, { labelled: { given, expect: "own" } });
    const report = await c.check(c.spec("classify", { examples: rows, implementation: classification }));
    expect(report.failures).toStrictEqual([]);
  });

  it("holds the answer to the result schema", () => {
    const broken = c.implement(classify, {
      cases: { facts: c.model<c.Infer<typeof Facts>, "own" | "unmanaged", never>("broken", () => ({ result: "elsewhere" as "own" })) },
    });
    expect(() => c.performSync(broken, given)).toThrow(/Invalid result/);
  });
});

describe("a behavior with no effects and a result of several cases", () => {
  const Verdict = c.variants("verdict", { keep: c.object({}), candidate: c.object({ name: c.string() }) });
  const Named = c.variants("kind", { named: c.object({ name: c.string(), live: c.boolean() }) });
  const verdict = c.behavior("verdict", { input: Named, result: Verdict });
  const implementation = c.implement(verdict, {
    cases: {
      named: c.model<c.Infer<typeof Named>, c.Infer<typeof Verdict>, never>("verdict", input => ({
        result: c.choose<c.Infer<typeof Verdict>>(c.is({ live: true }), { verdict: "keep" }, { verdict: "candidate", name: input.name }),
      })),
    },
  });

  it("is proved and checked against rows that name only the case", async () => {
    const rows = c.examples(verdict, {
      live: { given: { kind: "named", name: "a", live: true }, expect: c.caseOf("keep") },
      dead: { given: { kind: "named", name: "a", live: false }, expect: { verdict: "candidate", name: "a" } },
    });
    const report = await c.check(c.spec("verdict", { examples: rows, implementation }), { level: "full" });
    expect(report.failures).toStrictEqual([]);
    expect(report.measures.constructions.status).toBe("verified");
    expect(c.performSync(implementation, { kind: "named", name: "b", live: false })).toStrictEqual({ verdict: "candidate", name: "b" });
  });
});

describe("what stays refused", () => {
  const Written = c.variants("kind", { write: c.object({}) });
  it("does not read a missing list of effects as none where effects are declared", () => {
    const written = c.behavior("written", { input: Facts, result: c.boolean(), effects: Written });
    const implementation = c.implement(written, {
      cases: { facts: c.model<c.Infer<typeof Facts>, boolean, c.Infer<typeof Written>>("written", () => ({ result: true }) as never) },
    });
    expect(() => c.performSync(implementation, given)).toThrow(/answered no list of effects/);
  });

  it("reads an expected result that looks like todo() as a result where the schema takes it", async () => {
    const Looks = c.variants("kind", { todo: c.object({ reason: c.string() }), done: c.object({}) });
    const looks = c.behavior("looks", { input: Facts, result: Looks });
    const rows = c.examples(looks, { row: { given, expect: { kind: "todo", reason: "x" } } });
    const outcome = await c.test(rows, () => ({ kind: "done" }));
    expect(outcome.skipped).toStrictEqual([]);
    expect(outcome.failures.map(row => row.name)).toStrictEqual(["row"]);
  });

  it("shows a failure as the result alone", async () => {
    const rows = c.examples(classify, { labelled: { given, expect: "own" } });
    const outcome = await c.test(rows, () => "unmanaged");
    expect(outcome.failures[0]!.message).toBe('Expected "own", received "unmanaged"');
  });
});

describe("the lean entry", () => {
  it("answers with the result itself too", async () => {
    const Input = lean.variants("kind", { facts: lean.object({ labelled: lean.boolean() }) });
    const behavior = lean.behavior("lean classify", { input: Input, result: lean.enum(["own", "unmanaged"]) });
    const implementation = lean.implement(behavior, {
      cases: { facts: lean.model<lean.Infer<typeof Input>, "own" | "unmanaged", never>("lean classify", () => ({ result: "own" })) },
    });
    expect(lean.performSync(implementation, { kind: "facts", labelled: true })).toBe("own");
    expect(await lean.perform(implementation, { kind: "facts", labelled: true })).toBe("own");
  });
});
