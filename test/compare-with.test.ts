import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

const Facts = c.object({ owner: c.enum(["workspace", "application"]), labelled: c.boolean() });
const Request = c.variants("question", { desired: Facts });
const Outcome = c.variants("outcome", { own: c.object({}), unmanaged: c.object({}) });
const B = c.behavior("ownership", { input: Request, result: Outcome, effects: c.variants("type", { none: c.object({}) }) });
const model = (rule: (i: c.TermOf<{ owner: "workspace" | "application"; labelled: boolean }>) => c.Rule) =>
  c.implement(B, {
    cases: { desired: c.model("desired", i => ({ result: c.choose(rule(i as never), { outcome: "own" as const }, { outcome: "unmanaged" as const }), effects: [] })) },
    controls: {},
  });
const real = (input: { owner: string; labelled: boolean }) => (input.labelled && input.owner === "workspace" ? "own" : "unmanaged");
const project = (result: { outcome: string }) => result.outcome;

describe("compareWith", () => {
  const agreeing = model(i => c.and(i.labelled.$eq(true), i.owner.$eq("workspace")) as c.Rule);

  it("runs the model and the reference on every input of the schema and reports none that differ", () => {
    const report = c.compareWith(agreeing, { reference: real as never, project: project as never });
    expect(report.compared).toBe(4);
    expect(report.mismatches).toStrictEqual([]);
  });

  it("lists each input the two answer differently, with what each answered", () => {
    const wrong = model(i => i.labelled.$eq(true));
    const report = c.compareWith(wrong, { reference: real as never, project: project as never });
    expect(report.compared).toBe(4);
    expect(report.mismatches).toStrictEqual([{ input: { question: "desired", owner: "application", labelled: true }, expected: "unmanaged", actual: "own" }]);
  });

  it("compares the whole result when no projection is given", () => {
    const report = c.compareWith(agreeing, { reference: (input: { owner: string; labelled: boolean }) => ({ outcome: real(input) }) as never });
    expect(report.mismatches).toStrictEqual([]);
  });

  it("leaves out the inputs the predicate refuses, and counts only the rest", () => {
    const wrong = model(i => i.labelled.$eq(true));
    const report = c.compareWith(wrong, { reference: real as never, project: project as never, where: (input: { owner: string }) => input.owner === "workspace" });
    expect(report.compared).toBe(2);
    expect(report.mismatches).toStrictEqual([]);
  });

  it("refuses a schema it cannot enumerate, instead of skipping the field", () => {
    const Open = c.behavior("open", { input: c.variants("k", { r: c.object({ name: c.string() }) }), result: Outcome, effects: c.variants("type", { none: c.object({}) }) });
    const open = c.implement(Open, { cases: { r: c.model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    expect(() => c.compareWith(open, { reference: () => "own" as never, project: project as never })).toThrow("cannot enumerate");
  });

  it("counts inputs against limit (0 to 3 and -0 are five), not the candidate values the schema lists internally", () => {
    const Small = c.behavior("small", { input: c.variants("k", { r: c.object({ n: c.int().min(0).max(3) }) }), result: Outcome, effects: c.variants("type", { none: c.object({}) }) });
    const small = c.implement(Small, { cases: { r: c.model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = c.compareWith(small, { reference: () => ({ outcome: "own" as const }), limit: 5 });
    expect(report.compared).toBe(5);
    expect(() => c.compareWith(small, { reference: () => ({ outcome: "own" as const }), limit: 4 })).toThrow("cannot enumerate");
  });

  it("tries -0 where the schema takes it, so a reference told apart by it is not missed", () => {
    const Zero = c.behavior("zero", { input: c.variants("k", { r: c.object({ n: c.int().min(0).max(1) }) }), result: Outcome, effects: c.variants("type", { none: c.object({}) }) });
    const zero = c.implement(Zero, { cases: { r: c.model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = c.compareWith(zero, { reference: input => ({ outcome: Object.is(input.n, -0) ? ("unmanaged" as const) : ("own" as const) }) });
    expect(report.mismatches.map(mismatch => Object.is((mismatch.input as { n: number }).n, -0))).toStrictEqual([true]);
  });

  it("refuses a reference or projection that answers a promise instead of comparing it unresolved", () => {
    expect(() => c.compareWith(agreeing, { reference: (async () => "own") as never, project: project as never })).toThrow("answered a promise");
  });

  it("says which input a model, reference or projection threw on", () => {
    const boom = (input: { owner: string }) => { if (input.owner === "application") throw new Error("boom"); return "own"; };
    expect(() => c.compareWith(agreeing, { reference: boom as never, project: project as never })).toThrow(/boom[\s\S]*"owner":"application"|"owner":"application"[\s\S]*boom/);
  });

  it("types the input of a mismatch as the behavior's input, and takes optional, array and sum inputs", () => {
    const Rich = c.behavior("rich", {
      input: c.variants("k", { a: c.object({ flag: c.boolean().optional(), list: c.array(c.boolean()).max(1) }), b: c.object({}) }),
      result: Outcome,
      effects: c.variants("type", { none: c.object({}) }),
    });
    const rich = c.implement(Rich, { cases: { a: c.model("a", () => ({ result: { outcome: "own" as const }, effects: [] })), b: c.model("b", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = c.compareWith(rich, { reference: input => ({ outcome: input.k === "b" ? ("unmanaged" as const) : ("own" as const) }) });
    const first: { k: "a" | "b" } = report.mismatches[0]!.input;
    expect(first.k).toBe("b");
    expect(report.compared).toBe(10);
  });

  it("refuses a large schema against a small limit without listing the large schema first", () => {
    const Wide = c.behavior("wide", { input: c.variants("k", { r: c.object({ n: c.int().min(0).max(900_000) }) }), result: Outcome, effects: c.variants("type", { none: c.object({}) }) });
    const wide = c.implement(Wide, { cases: { r: c.model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const started = Date.now();
    expect(() => c.compareWith(wide, { reference: () => ({ outcome: "own" as const }), limit: 1 })).toThrow("cannot enumerate");
    expect(Date.now() - started).toBeLessThan(500);
  });
});
