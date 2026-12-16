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
});
