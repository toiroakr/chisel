import { fileURLToPath } from "node:url";
import { Decimal } from "decimal.js";
import { runCommand } from "@politty/zod";
import { describe, expect, expectTypeOf, it } from "vitest";
import { cli } from "../src/cli.js";
import { implementation as discounting, specification as discountSpecification } from "./fixtures/single-input.js";
import * as c from "../src/index.js";
import * as lean from "../src/lean/index.js";

const Facts = c.object({ labelled: c.boolean(), owner: c.enum(["workspace", "application"]) });
const Outcome = c.enum(["own", "unmanaged"]);

const classify = c.behavior("classify", {
  input: Facts,
  result: Outcome,
  ensures: clause => [clause.never("an unlabelled resource is never owned", c.is({ labelled: false }), "own")],
});
const classification = c.implement(classify, {
  model: facts => c.cond<"own" | "unmanaged">([[facts.labelled.$eq(true), "own"]], "unmanaged"),
});
const given = { labelled: true, owner: "workspace" } as const;

describe("a behavior whose input is one object", () => {
  it("answers the result itself from a model written as a function", async () => {
    expect(c.performSync(classification, given)).toBe("own");
    expect(await c.perform(classification, { ...given, labelled: false })).toBe("unmanaged");
    expectTypeOf(c.performSync(classification, given)).toEqualTypeOf<"own" | "unmanaged">();
  });

  it("takes the plain object, with no discriminant, as its input", () => {
    expectTypeOf(given).toExtend<c.BehaviorInput<typeof classify>>();
    expectTypeOf<c.BehaviorInput<typeof classify>>().not.toHaveProperty("#input");
    expect(() => c.performSync(classification, { labelled: true } as never)).toThrow(/Invalid input/);
    expect(() => c.performSync(classification, { ...given, extra: 1 } as never)).toThrow(/Invalid input/);
  });

  it("holds its ensures to the answer", () => {
    const broken = c.implement(classify, { model: () => "own" });
    expect(() => c.performSync(broken, { ...given, labelled: false })).toThrow(/does not hold/);
  });

  it("keeps { result, effects } where effects are declared, written as the answer of the function", () => {
    const written = c.behavior("written", { input: Facts, result: Outcome, effects: c.variants("kind", {}) });
    const implementation = c.implement(written, { model: () => ({ result: "own", effects: [] }) });
    expect(c.performSync(implementation, given)).toStrictEqual({ result: "own", effects: [] });
  });

  it("refuses cases on it, and a model on a behavior that takes cases", () => {
    // @ts-expect-error a single input has no cases to write
    c.implement(classify, { cases: {} });
    const sum = c.behavior("sum", { input: c.variants("kind", { a: c.object({}) }), result: Outcome });
    // @ts-expect-error a sum of cases is implemented case by case
    expect(() => c.implement(sum, { model: () => "own" })).toThrow(/model/);
  });

  it("is checked against rows written as plain objects, and generates none with a discriminant", async () => {
    const rows = c.examples(classify, {
      labelled: { given, expect: "own" },
      unlabelled: { given: { ...given, labelled: false }, expect: "unmanaged" },
    });
    const report = await c.check(c.spec("classify", { examples: rows, implementation: classification }));
    expect(report.failures).toStrictEqual([]);
    expect(report.input.covered).toStrictEqual(["input"]);
    const outcome = await c.test(rows, input => c.performSync(classification, input));
    expect(outcome.failures).toStrictEqual([]);
    const generated = c.generate(c.spec("classify", { examples: rows, implementation: classification }).examples, classification);
    for (const row of generated.rows) expect(Object.keys(row.given as object)).not.toContain("#input");
    expect(Object.keys(c.generate(classify).rows[0]!.given as object).sort()).toStrictEqual(["labelled", "owner"]);
  });

  it("decodes and encodes the plain object, reading each field by its own schema", () => {
    const decoded = c.decode(classify.input, { labelled: true, owner: "workspace" });
    expect(decoded.success && decoded.value).toStrictEqual(given);
    const priced = c.behavior("priced", { input: c.object({ amount: c.decimal(2) }), result: c.decimal(2) });
    const parsed = c.decode(priced.input, { amount: "1.50" });
    expect(parsed.success && parsed.value.amount.toFixed(2)).toBe("1.50");
    const encoded = c.encode(priced.input, { amount: new Decimal("1.50") });
    expect(encoded.success && encoded.value).toStrictEqual({ amount: "1.5" });
  });

  it("is proved and verified like a case of a sum", async () => {
    const report = await c.check(c.spec("classify", { examples: c.examples(classify, { labelled: { given, expect: "own" } }), implementation: classification }));
    expect(report.measures.arms.status).not.toBe("not measured");
  });
});

describe("the same, on the lean entry", () => {
  const LeanFacts = lean.object({ labelled: lean.boolean(), owner: lean.enum(["workspace", "application"]) });
  const leanClassify = lean.behavior("classify", { input: LeanFacts, result: lean.enum(["own", "unmanaged"]) });
  const leanClassification = lean.implement(leanClassify, {
    model: facts => lean.choose(lean.eq(facts.labelled, true), "own" as const, "unmanaged" as const),
  });

  it("answers the result itself", () => {
    expect(lean.performSync(leanClassification, given)).toBe("own");
    expect(lean.performSync(leanClassification, { ...given, labelled: false })).toBe("unmanaged");
    expect(() => lean.performSync(leanClassification, { labelled: true } as never)).toThrow(/Invalid input/);
  });
});

describe("a single input through the tools", () => {
  const file = fileURLToPath(new URL("./fixtures/single-input.ts", import.meta.url));
  const run = (argv: string[]) => runCommand(cli, argv, { captureLogs: true });
  const printed = (result: Awaited<ReturnType<typeof run>>) => result.logs.entries.map(entry => entry.message).join("\n");

  it("is run from JSON by chisel run", async () => {
    const result = await run(["run", file, "--input", JSON.stringify({ quantity: 10, vip: false })]);
    expect(result.exitCode).toBe(0);
    expect(JSON.parse(printed(result))).toStrictEqual({ result: "volume", effects: [] });
  });

  it("is checked: its guard thresholds are covered, and no row names a discriminant", async () => {
    const report = await c.check(discountSpecification);
    expect(report.failures).toStrictEqual([]);
    expect(report.input.covered).toStrictEqual(["input"]);
    const generated = c.generate(discountSpecification.examples, discounting);
    expect(generated.rows.length).toBeGreaterThan(0);
    for (const row of generated.rows) expect(JSON.stringify(row.given)).not.toContain("#input");
    const text = printed(await run(["generate", file]));
    expect(text).not.toContain("#input");
  });

  it("is verified over every input", () => {
    const proof = c.verify(discounting);
    expect(proof.status).not.toBe("refuted");
  });

  it("disregards a field the answer does not turn on", async () => {
    const report = await c.check(discountSpecification);
    expect(report.failures.filter(failure => /disregard/i.test(JSON.stringify(failure)))).toStrictEqual([]);
  });

  it("is left to be decided with todo, and scaffolds so", async () => {
    const pending = c.implement(classify, { model: c.todo("decide later") });
    expect(() => c.performSync(pending, given)).toThrow(/decide later/);
    const bare = fileURLToPath(new URL("./fixtures/single-input-bare.ts", import.meta.url));
    const text = printed(await run(["generate", bare]));
    expect(text).toContain('model: c.todo("the model is yet to be decided")');
    expect(text).not.toContain("cases:");
  });
});

describe("a single input and what reads its values", () => {
  const Pair = c.object({ n: c.int().min(0).max(10), tag: c.string() });

  it("proves a model that answers the whole input, as it does for the one case of a sum", () => {
    const echo = c.behavior("echo", { input: Pair, result: Pair });
    expect(c.verify(c.implement(echo, { model: input => input })).status).toBe("verified");
  });

  it("hands a world operation the plain object, with no discriminant", async () => {
    const bump = c.behavior("bump", { input: c.object({ count: c.int().min(0).max(5), by: c.int().min(1).max(2) }), result: c.object({ count: c.int().min(0).max(5) }) });
    const counting = c.world("counting", {
      state: c.int().min(0).max(5),
      initial: [0],
      operations: [{ implementation: c.implement(bump, { model: input => ({ count: input.by }) }), state: "count" }],
      invariants: [c.invariant("below one", state => (state as unknown as { $lt(bound: number): never }).$lt(1))],
    } as never);
    const report = await c.explore(counting as never, { runs: 1, steps: 2 }) as unknown as { counterexample: { steps: { input: object }[] } };
    expect(Object.keys(report.counterexample.steps[0]!.input).sort()).toStrictEqual(["by", "count"]);
  });

  it("is implemented by cases or by a model, never both", () => {
    const sum = c.behavior("sum", { input: c.variants("kind", { a: c.object({}) }), result: Outcome });
    expect(() => c.implement(classify, { cases: { input: c.todo("x") }, model: () => "own" } as never)).toThrow(/by its cases, or by a model/);
    expect(() => c.implement(sum, { cases: { a: c.todo("x") }, model: () => "own" } as never)).toThrow(/by its cases, or by a model/);
    expect(() => lean.implement(lean.behavior("l", { input: lean.object({}), result: lean.enum(["a"]) }), { cases: { input: lean.todo("x") }, model: () => "a" } as never)).toThrow(/by its cases, or by a model/);
  });

  it("keeps #input for the one case a behavior makes of an object, and refuses a sum written with it", () => {
    expect(() => c.variants("#input", { a: c.object({}) })).toThrow(/reserved/);
    expect(() => lean.variants("#input", { a: lean.object({}) })).toThrow(/reserved/);
  });

  it("refuses an input-case clause on the lean entry, since a single input has no case to name", () => {
    expect(() => lean.behavior("g", { input: lean.object({ n: lean.int() }), result: lean.int(), ensures: () => [lean.given("c", ["input"] as never, () => lean.eq(1, 1))] as never })).toThrow(/single input/);
  });

  it("refuses an undeclared #input key like any other key", () => {
    const one = c.behavior("one", { input: c.object({ n: c.int() }), result: c.int() });
    expect(() => c.performSync(c.implement(one, { model: input => input.n }), { n: 1, "#input": "forged" } as never)).toThrow(/Unexpected key/);
    const leanOne = lean.behavior("one", { input: lean.object({ n: lean.int() }), result: lean.int() });
    expect(() => lean.performSync(lean.implement(leanOne, { model: (input: { n: number }) => input.n } as never), { n: 1, "#input": "forged" } as never)).toThrow();
  });

  it("takes a declared #input field as data, not as the case to run (lean)", () => {
    const declared = lean.behavior("declared", { input: lean.object({ "#input": lean.string() }), result: lean.string() });
    const run = lean.implement(declared, { model: (input: { "#input": string }) => input["#input"] } as never);
    expect(lean.performSync(run, { "#input": "anything" } as never)).toBe("anything");
  });

  it("draws a plain object for a single input in a world operation", () => {
    const draws: unknown[] = [];
    const one = c.behavior("one", { input: c.object({ n: c.int().min(0).max(3) }), result: c.int() });
    const counting = c.world("drawing", {
      state: c.int().min(0).max(3),
      initial: [0],
      operations: [{ implementation: c.implement(one, { model: input => input.n }), input: (_state: number, draw: { value(schema: unknown): unknown }) => { const v = draw.value(one.input); draws.push(v); return v; }, next: (state: number) => state }],
      invariants: [c.invariant("non-negative", state => (state as unknown as { $gte(bound: number): never }).$gte(0))],
    } as never);
    void c.explore(counting as never, { runs: 1, steps: 2 });
    expect(draws.length).toBeGreaterThan(0);
    for (const v of draws) expect(Object.keys(v as object)).toStrictEqual(["n"]);
  });
});
