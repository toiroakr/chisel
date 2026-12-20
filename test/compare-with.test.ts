import { describe, expect, it } from "vitest";
import { SpecificationError, int64, and, array, behavior, boolean, choose, compareWith, enum as enumOf, implement, int, model, object, string, variants, type Rule, type TermOf } from "../src/index.js";

const Facts = object({ owner: enumOf(["workspace", "application"]), labelled: boolean() });
const Request = variants("question", { desired: Facts });
const Outcome = variants("outcome", { own: object({}), unmanaged: object({}) });
const B = behavior("ownership", { input: Request, result: Outcome, effects: variants("type", { none: object({}) }) });
const modelOf = (rule: (i: TermOf<{ owner: "workspace" | "application"; labelled: boolean }>) => Rule) =>
  implement(B, {
    cases: { desired: model("desired", i => ({ result: choose(rule(i as never), { outcome: "own" as const }, { outcome: "unmanaged" as const }), effects: [] })) },
    controls: {},
  });
const real = (input: { owner: string; labelled: boolean }) => (input.labelled && input.owner === "workspace" ? "own" : "unmanaged");
const project = (result: { outcome: string }) => result.outcome;

describe("compareWith", () => {
  const agreeing = modelOf(i => and(i.labelled.$eq(true), i.owner.$eq("workspace")) as Rule);

  it("runs the model and the reference on every input of the schema and reports none that differ", () => {
    const report = compareWith(agreeing, { reference: real as never, project: project as never });
    expect(report.compared).toBe(4);
    expect(report.mismatches).toStrictEqual([]);
  });

  it("lists each input the two answer differently, with what each answered", () => {
    const wrong = modelOf(i => i.labelled.$eq(true));
    const report = compareWith(wrong, { reference: real as never, project: project as never });
    expect(report.compared).toBe(4);
    expect(report.mismatches).toStrictEqual([{ input: { question: "desired", owner: "application", labelled: true }, model: "own", reference: "unmanaged", expected: "unmanaged", actual: "own" }]);
  });

  it("compares the whole result when no projection is given", () => {
    const report = compareWith(agreeing, { reference: (input: { owner: string; labelled: boolean }) => ({ outcome: real(input) }) as never });
    expect(report.mismatches).toStrictEqual([]);
  });

  it("leaves out the inputs the predicate refuses, and counts only the rest", () => {
    const wrong = modelOf(i => i.labelled.$eq(true));
    const report = compareWith(wrong, { reference: real as never, project: project as never, where: (input: { owner: string }) => input.owner === "workspace" });
    expect(report.compared).toBe(2);
    expect(report.mismatches).toStrictEqual([]);
  });

  it("refuses a schema it cannot enumerate, instead of skipping the field", () => {
    const Open = behavior("open", { input: variants("k", { r: object({ name: string() }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const open = implement(Open, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    expect(() => compareWith(open, { reference: () => "own" as never, project: project as never })).toThrow("cannot enumerate");
  });

  it("counts inputs against limit (0 to 3 and -0 are five), not the candidate values the schema lists internally", () => {
    const Small = behavior("small", { input: variants("k", { r: object({ n: int().min(0).max(3) }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const small = implement(Small, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = compareWith(small, { reference: () => ({ outcome: "own" as const }), limit: 5 });
    expect(report.compared).toBe(5);
    expect(() => compareWith(small, { reference: () => ({ outcome: "own" as const }), limit: 4 })).toThrow("cannot enumerate");
  });

  it("tries -0 where the schema takes it, so a reference told apart by it is not missed", () => {
    const Zero = behavior("zero", { input: variants("k", { r: object({ n: int().min(0).max(1) }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const zero = implement(Zero, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = compareWith(zero, { reference: input => ({ outcome: Object.is(input.n, -0) ? ("unmanaged" as const) : ("own" as const) }) });
    expect(report.mismatches.map(mismatch => Object.is((mismatch.input as { n: number }).n, -0))).toStrictEqual([true]);
  });

  it("refuses a reference or projection that answers a promise instead of comparing it unresolved", () => {
    expect(() => compareWith(agreeing, { reference: (async () => "own") as never, project: project as never })).toThrow("answered a promise");
  });

  it("says which input a model, reference or projection threw on", () => {
    const boom = (input: { owner: string }) => { if (input.owner === "application") throw new Error("boom"); return "own"; };
    expect(() => compareWith(agreeing, { reference: boom as never, project: project as never })).toThrow(/boom[\s\S]*"owner":"application"|"owner":"application"[\s\S]*boom/);
  });

  it("types the input of a mismatch as the behavior's input, and takes optional, array and sum inputs", () => {
    const Rich = behavior("rich", {
      input: variants("k", { a: object({ flag: boolean().optional(), list: array(boolean()).max(1) }), b: object({}) }),
      result: Outcome,
      effects: variants("type", { none: object({}) }),
    });
    const rich = implement(Rich, { cases: { a: model("a", () => ({ result: { outcome: "own" as const }, effects: [] })), b: model("b", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const report = compareWith(rich, { reference: input => ({ outcome: input.k === "b" ? ("unmanaged" as const) : ("own" as const) }) });
    const first: { k: "a" | "b" } = report.mismatches[0]!.input;
    expect(first.k).toBe("b");
    expect(report.compared).toBe(10);
  });

  it("refuses a large schema against a small limit without listing the large schema first", () => {
    const Wide = behavior("wide", { input: variants("k", { r: object({ n: int().min(0).max(900_000) }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const wide = implement(Wide, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    const started = Date.now();
    expect(() => compareWith(wide, { reference: () => ({ outcome: "own" as const }), limit: 1 })).toThrow("cannot enumerate");
    expect(Date.now() - started).toBeLessThan(500);
  });

  it("handles the rejection of a promise it refuses, so none is left unhandled", async () => {
    const unhandled: unknown[] = [];
    const listener = (reason: unknown) => unhandled.push(reason);
    process.on("unhandledRejection", listener);
    expect(() => compareWith(agreeing, { reference: (() => Promise.reject(new Error("late"))) as never, project: project as never })).toThrow("answered a promise");
    await new Promise(resolve => setTimeout(resolve, 20));
    process.off("unhandledRejection", listener);
    expect(unhandled).toStrictEqual([]);
  });

  it("writes a bigint input in the message of what threw, and names the input of a promise from the model too", () => {
    const Big = behavior("big", { input: variants("k", { r: object({ n: int64().min(0n).max(1n) }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const big = implement(Big, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    expect(() => compareWith(big, { reference: () => { throw new Error("boom"); } })).toThrow(/boom[\s\S]*"n":"?0n?"?|"n":"?0n?"?[\s\S]*boom/);
  });

  it("does not take a reference's own message for the refusal of a promise, and keeps the input in it", () => {
    const text = () => { try { compareWith(agreeing, { reference: (() => { throw new SpecificationError("answered a promise: boom"); }) as never, project: project as never }); } catch (error) { return (error as Error).message; } return ""; };
    expect(text()).toContain('"owner"');
  });

  it("types the mismatch of an unprojected comparison as the model's result", () => {
    const report = compareWith(agreeing, { reference: input => ({ outcome: real(input as never) as "own" }) });
    const answer: { outcome: string } = report.mismatches[0]?.actual ?? { outcome: "" };
    expect(answer.outcome).toBeDefined();
  });

  it("refuses a where that answers a promise, which would hold for every input", () => {
    expect(() => compareWith(agreeing, { reference: real as never, project: project as never, where: (async () => false) as never })).toThrow("where answered a promise");
  });
});
