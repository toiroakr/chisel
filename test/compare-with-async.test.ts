import { describe, expect, it } from "vitest";
import * as verification from "../src/verification.js";
import { domainOf } from "../src/domain.js";
import { SpecificationError, and, behavior, boolean, call, choose, compareWith, compareWithAsync, dependency, enum as enumOf, examples, implement, inputsOf, int, model, object, string, valuesOf, variants, type Rule, type TermOf } from "../src/index.js";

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
const later = <T>(value: T) => new Promise<T>(resolve => setTimeout(() => resolve(value), 1));
const agreeing = modelOf(i => and(i.labelled.$eq(true), i.owner.$eq("workspace")) as Rule);
const wrong = modelOf(i => i.labelled.$eq(true));
const mistaken = { input: { question: "desired", owner: "application", labelled: true }, model: "own", reference: "unmanaged", expected: "unmanaged", actual: "own" };

describe("compareWithAsync", () => {
  it("awaits a reference that answers a promise and compares every input of the schema", async () => {
    const report = await compareWithAsync(agreeing, { reference: async input => later(real(input)), project: result => result.outcome as string });
    expect(report).toStrictEqual({ compared: 4, mismatches: [] });
  });

  it("lists each input the two answer differently, as compareWith does", async () => {
    const report = await compareWithAsync(wrong, { reference: async input => real(input), project: result => result.outcome as string });
    expect(report).toStrictEqual({ compared: 4, mismatches: [mistaken] });
    expect(report).toStrictEqual(compareWith(wrong, { reference: real, project: result => result.outcome as string }));
  });

  it("takes a reference that answers a value and a projection that answers a promise", async () => {
    const report = await compareWithAsync(wrong, { reference: real, project: async result => later(result.outcome as string) });
    expect(report.mismatches).toStrictEqual([mistaken]);
  });

  it("compares the whole result when no projection is given", async () => {
    const report = await compareWithAsync(agreeing, { reference: async input => ({ outcome: real(input) as "own" | "unmanaged" }) });
    expect(report).toStrictEqual({ compared: 4, mismatches: [] });
  });

  it("runs one input at a time, in the order inputsOf lists them, leaving out those where refuses", async () => {
    const options = { where: (input: { owner: string }) => input.owner === "workspace" };
    const seen: unknown[] = [];
    let running = 0, most = 0;
    const report = await compareWithAsync(agreeing, {
      ...options,
      project: result => result.outcome as string,
      reference: async input => {
        most = Math.max(most, ++running);
        seen.push(input);
        const answer = await later(real(input));
        running--;
        return answer;
      },
    });
    expect(report.compared).toBe(2);
    expect(most).toBe(1);
    expect(seen).toStrictEqual(inputsOf(agreeing, options));
  });

  it("awaits a function dependency of the model that answers a promise", async () => {
    const Asked = behavior("asked", {
      input: variants("kind", { request: object({ flag: boolean() }) }),
      result: boolean(),
      effects: variants("kind", {}),
      dependencies: { lookup: dependency(boolean(), boolean()) },
    });
    const asked = implement(Asked, { cases: { request: model("lookup", (input, deps) => ({ result: call(deps.lookup, input.flag), effects: [] })) } });
    const report = await compareWithAsync(asked, { deps: { lookup: async flag => later(!flag) }, reference: async input => input.flag });
    expect(report.compared).toBe(2);
    expect(report.mismatches.map(({ input, model: answered, reference }) => [input.flag, answered, reference])).toStrictEqual([[false, true, false], [true, false, true]]);
  });

  it("says which input a reference that rejected failed on", async () => {
    const boom = async (input: { owner: string }) => { if (input.owner === "application") throw new Error("boom"); return "own"; };
    await expect(compareWithAsync(agreeing, { reference: boom, project: result => result.outcome as string })).rejects.toThrow(/ownership failed on .*"owner":"application".*: boom/);
  });

  it("refuses a schema it cannot enumerate before anything is run", async () => {
    const Open = behavior("open", { input: variants("k", { r: object({ name: string() }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    const open = implement(Open, { cases: { r: model("r", () => ({ result: { outcome: "own" as const }, effects: [] })) }, controls: {} });
    let ran = 0;
    await expect(compareWithAsync(open, { reference: async () => { ran++; return { outcome: "own" as const }; } })).rejects.toThrow("open has an input compareWithAsync cannot enumerate whole");
    expect(ran).toBe(0);
  });

  it("refuses a where that answers a promise, which would hold for every input", async () => {
    await expect(compareWithAsync(agreeing, { reference: async input => ({ outcome: real(input) as "own" }), where: (async () => false) as never })).rejects.toThrow("where answered a promise");
  });

  it("refuses what is not an implementation by name", async () => {
    await expect(compareWithAsync(B as never, { reference: async () => "own" as never })).rejects.toThrow("compareWithAsync takes an implementation (what implement returns), not a behavior");
    expect(() => compareWith(B as never, { reference: () => "own" as never })).toThrow("compareWith takes an implementation (what implement returns), not a behavior");
  });

  it("types the reference by the projection, and the sides of a mismatch by it", async () => {
    const report = await compareWithAsync(wrong, { reference: async input => real(input), project: result => result.outcome as string });
    const sides: readonly string[] = report.mismatches.flatMap(({ model: answered, reference }) => [answered, reference]);
    expect(sides).toStrictEqual(["own", "unmanaged"]);
    // @ts-expect-error without a projection the reference answers the behavior's result, or a promise of it
    const unprojected = compareWithAsync(agreeing, { reference: async input => real(input) });
    expect((await unprojected).mismatches).toHaveLength(4);
    // @ts-expect-error a reference that answers a promise is compared by compareWithAsync
    expect(() => compareWith(agreeing, { reference: async input => ({ outcome: real(input) as "own" }) })).toThrow("answered a promise");
  });
});

describe("compareWith", () => {
  it("names each side of a mismatch for what it is, and keeps the earlier names", () => {
    const [found] = compareWith(wrong, { reference: real, project: result => result.outcome as string }).mismatches;
    expect(found).toStrictEqual(mistaken);
    expect([found!.model, found!.reference]).toStrictEqual([found!.actual, found!.expected]);
  });

  it("sends a reference that answers a promise to compareWithAsync", () => {
    expect(() => compareWith(agreeing, { reference: (async () => "own") as never, project: result => result.outcome as string }))
      .toThrow('reference answered a promise for {"question":"desired","owner":"workspace","labelled":false}: compareWith compares values, so compare with compareWithAsync, which awaits it');
  });

  it("refuses a limit that is no positive integer", () => {
    for (const limit of [0, -1, 1.5, Number.NaN]) {
      expect(() => compareWith(agreeing, { reference: input => ({ outcome: real(input) as "own" }), limit })).toThrow(`limit must be a positive integer, but was ${limit}`);
    }
  });
});

describe("inputsOf", () => {
  it("lists the inputs compareWith runs, in its order, for a behavior or its implementation", () => {
    const run: unknown[] = [];
    compareWith(agreeing, { reference: input => { run.push(input); return { outcome: "own" as const }; } });
    expect(inputsOf(agreeing)).toStrictEqual(run);
    expect(inputsOf(B)).toStrictEqual(run);
    expect(run).toHaveLength(4);
  });

  it("takes the same where and limit", () => {
    const Small = behavior("small", { input: variants("k", { r: object({ n: int().min(0).max(3) }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    expect(inputsOf(Small, { limit: 5 }).map(input => input.n)).toStrictEqual([0, 1, 2, 3, -0]);
    expect(inputsOf(Small, { where: input => input.n > 1 })).toStrictEqual([{ k: "r", n: 2 }, { k: "r", n: 3 }]);
    expect(() => inputsOf(Small, { limit: 4 })).toThrow("small has an input inputsOf cannot enumerate whole (a string, a number without bounds, a record, or more than 4 inputs): narrow the schema, or raise limit");
    expect(() => inputsOf(Small, { where: (async () => true) as never })).toThrow('where answered a promise for {"k":"r","n":0}');
  });

  it("hands back a list of its own each time", () => {
    const first = inputsOf(B);
    first.length = 0;
    expect(inputsOf(B)).toHaveLength(4);
  });

  it("refuses a schema it cannot list whole, and what is neither a behavior nor an implementation", () => {
    const Open = behavior("open", { input: variants("k", { r: object({ name: string() }) }), result: Outcome, effects: variants("type", { none: object({}) }) });
    expect(() => inputsOf(Open)).toThrow(SpecificationError);
    expect(() => inputsOf(examples(B, {}) as never)).toThrow("inputsOf takes a behavior or an implementation (what behavior or implement returns), not an example set");
    expect(() => inputsOf(Request as never)).toThrow("inputsOf takes a behavior or an implementation");
  });
});

describe("valuesOf", () => {
  const Command = variants("type", { deploy: object({ target: enumOf(["a", "b"]), force: boolean() }), stop: object({}), scale: object({ to: int().min(0).max(2) }) });

  it("lists every value of a finite schema, as the checks list a machine's commands", () => {
    const values = valuesOf(Command);
    expect(values).toStrictEqual(domainOf(Command, 10000).values);
    expect(values).toHaveLength(8);
    expect(values.every(value => Command.parse(value).success)).toBe(true);
    const tags: readonly ("deploy" | "stop" | "scale")[] = values.map(value => value.type);
    expect(new Set(tags)).toStrictEqual(new Set(["deploy", "stop", "scale"]));
  });

  it("is exported from the verification entry too", () => {
    expect(verification.valuesOf).toBe(valuesOf);
  });

  it("keeps the values where answers true for, counting limit before it", () => {
    expect(valuesOf(Command, { where: command => command.type === "stop" })).toStrictEqual([{ type: "stop" }]);
    expect(valuesOf(Command, { limit: 8 })).toHaveLength(8);
    expect(() => valuesOf(Command, { limit: 7, where: command => command.type === "stop" })).toThrow("more than 7 values");
  });

  it("lists -0 beside 0 only when asked", () => {
    const N = int().min(0).max(1);
    expect(valuesOf(N)).toStrictEqual([0, 1]);
    expect(valuesOf(N, { negativeZero: true }).map(n => Object.is(n, -0))).toStrictEqual([false, false, true]);
  });

  it("handles large finite bounds and limits without incrementing the value indefinitely", () => {
    const n = Number.MAX_SAFE_INTEGER + 1;
    expect(valuesOf(int().min(n).max(n))).toStrictEqual([]);
    expect(valuesOf(boolean(), { limit: Number.MAX_SAFE_INTEGER })).toStrictEqual([false, true]);
    expect(() => valuesOf(boolean(), { where: (() => 1) as never })).toThrow("where must answer a boolean");
    expect(() => inputsOf(B, { where: (() => null) as never })).toThrow("where must answer a boolean");
  });

  it("refuses a schema that cannot be listed whole instead of sampling it, and what is no schema", () => {
    expect(() => valuesOf(object({ name: string() }))).toThrow("valuesOf cannot enumerate the schema whole");
    expect(() => valuesOf(int())).toThrow(SpecificationError);
    expect(() => valuesOf(B as never)).toThrow("valuesOf takes a schema, such as machine.command or behavior.input: inputsOf lists the inputs of a behavior");
    expect(() => valuesOf(Command, { limit: 0 })).toThrow("limit must be a positive integer, but was 0");
  });
});
