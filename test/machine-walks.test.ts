import { describe, expect, it } from "vitest";
import * as chisel from "../src/index.js";
import { checkMachine, invariant, reach, specifyMachine } from "../src/verification.js";
import { lawOf } from "../src/machine-step.js";
import { eitherOf, fits } from "../src/machine-types.js";
import { interpret } from "../src/model.js";
import { checks } from "../src/world.js";

// Without the types of what is built: what is asked here is how each is read.
const c: any = chisel;
// What a law or an update that walks lists is read as (`machine-step.ts`), against the general reading (`interpret`).
const Row = c.object({ id: c.int(), amount: c.rational() });
const Rows = c.array(Row);
const Source = c.variants("is", { none: c.object({}), some: c.object({ rows: Rows, note: c.string().optional() }), other: c.object({ id: c.int() }) });
const State = c.object({ rows: Rows, few: c.array(c.int()).max(2), source: Source });
type State = any;
const q = (n: number, d = 1) => new chisel.Rational(BigInt(n), BigInt(d));
const rows = (...amounts: chisel.Rational[]) => amounts.map((amount: any, id: any) => ({ id, amount }));
const states: State[] = [
  { rows: [], few: [], source: { is: "none" } },
  { rows: rows(q(1), q(-1, 2)), few: [1, 2], source: { is: "some", rows: rows(q(3)) } },
  { rows: rows(q(1, 3), q(2, 3), q(5)), few: [4], source: { is: "some", rows: [], note: "n" } },
  { rows: rows(q(0)), few: [0, 0], source: { is: "other", id: 7 } },
];
const total = (list: any) => c.fold(Row, c.rational(), list, q(0), (sum: any, row: any) => c.arithmetic("add", sum, row.amount));
const answers = (template: unknown, state: unknown) => { try { return interpret(template, state); } catch (error) { return (error as Error).message; } };

describe("walks of a compiled law", () => {
  const Small = c.object({ id: c.int().max(1), amount: c.rational() }), Capped = c.array(c.int()).max(2);
  const laws: Record<string, (state: any) => unknown> = {
    "sum of a list": (s: any) => c.bind(c.rational(), total(s.rows), (sum: any) => sum.$gte(q(1))),
    "a filter that keeps the elements it read": (s: any) => c.bind(Rows, c.fold(Row, Rows, s.rows, [], (kept: any, row: any) => c.choose(row.amount.$gt(q(0)), c.append(kept, row), kept)), (kept: any) => kept.$length().$gte(2)),
    "a walk in a walk": (s: any) => c.bind(c.rational(), c.fold(Row, c.rational(), s.rows, q(0), (sum: any, row: any) => c.fold(Row, c.rational(), s.rows, sum, (inner: any, other: any) => c.choose(other.id.$lte(row.id), c.arithmetic("add", inner, other.amount), inner))), (sum: any) => sum.$lt(q(10))),
    "a list written over with a map": (s: any) => c.bind(Rows, c.map(Row, Row, s.rows, (row: any) => ({ id: c.arithmetic("add", row.id, 1), amount: c.arithmetic("multiply", row.amount, q(2)) })), (next: any) => next.$all((row: any) => row.id.$gte(1))),
    "an element the schema of the walk refuses": (s: any) => c.bind(c.array(Small), c.map(Row, Small, s.rows, (row: any) => row), (list: any) => list.$length().$lte(5)),
    "an accumulator its schema refuses": (s: any) => c.bind(Capped, c.fold(Row, Capped, s.rows, [], (ids: any, row: any) => c.append(ids, row.id)), (ids: any) => ids.$length().$lte(5)),
    "a field of the case the sum is": (s: any) => c.matchValue(Source, s.source, { none: () => true, some: (some: any) => c.bind(c.rational(), total(some.rows), (sum: any) => sum.$gte(q(0))), other: (other: any) => other.id.$gt(3) }),
    "a field another case may hold": (s: any) => c.bind(c.int(), s.source.id, (id: any) => id.$gt(3)),
    "a field that may be left out": (s: any) => c.matchValue(Source, s.source, { none: () => true, some: (some: any) => c.bind(c.string(), some.note, (note: any) => note.$eq("n")), other: () => true }),
    "an element an index may miss": (s: any) => c.bind(c.rational(), s.rows.$at(1).amount, (amount: any) => amount.$gt(q(0))),
    "a constant list": () => c.bind(c.rational(), total(rows(q(1), q(2))), (sum: any) => sum.$eq(q(3))),
  };
  it.each(Object.entries(laws))("answer as the general reading does: %s", (_name: any, build: any) => {
    const law = invariant<any>("law", build).holds;
    const compiled = lawOf(law, {}, State)!;
    expect(compiled).toBeDefined();
    for (const state of states) {
      const general = answers(law, state);
      // One the general reading refuses is left to it, which words why.
      expect(compiled(state)).toBe(typeof general === "string" ? undefined : general);
    }
  });

  it("answer alike however often and in whatever order the states come, where one walk is written in many places", () => {
    const over = (bound: number, then: unknown) => (s: any) => c.bind(c.rational(), total(s.rows), (sum: any) => c.choose(sum.$gt(q(bound)), then, false));
    const law = invariant<any>("law", (s: any) => c.choose(s.few.$length().$eq(0), over(0, true)(s), c.bind(Rows, c.fold(Row, Rows, s.rows, [], (kept: any, row: any) => c.choose(row.amount.$eq(q(0)), kept, c.append(kept, row))),
      (kept: any) => c.bind(c.rational(), total(kept), (sum: any) => c.choose(sum.$gt(q(0)), over(0, over(-1, true)(s))(s), over(-1, true)(s)))))).holds;
    const compiled = lawOf(law, {}, State)!;
    for (const state of [0, 1, 1, 2, 1, 3, 3, 0, 2, 2, 1, 0].map(index => states[index]!)) expect(compiled(state)).toBe(answers(law, state));
  });

  it("tell apart walks that differ in a zero's sign, a schema or the walk they stand in", () => {
    const list = (seed: number, then: unknown) => (s: any) => c.bind(c.array(c.int()), c.fold(Row, c.array(c.int()), s.rows, [seed], (kept: any, row: any) => c.append(kept, row.id)), (made: any) => c.choose(made.$includes(0), then, false));
    const nested = (wanted: number) => (s: any) => c.bind(c.int(), c.fold(Row, c.int(), s.rows, 0, (n: any, row: any) => c.fold(Row, c.int(), s.rows, n, (m: any, other: any) => c.choose(other.id.$eq(row.id), c.arithmetic("add", m, 1), m))), (n: any) => n.$eq(wanted));
    const law = (wanted: number) => invariant<any>("law", (s: any) => c.choose(s.few.$length().$gt(0), list(0, nested(wanted)(s))(s), list(-0, true)(s))).holds;
    for (const wanted of [0, 2, 3]) { const compiled = lawOf(law(wanted), {}, State)!; for (const state of states) expect(compiled(state)).toBe(answers(law(wanted), state)); }
  });

  it("charge a walk worked out once as often as it is written", () => {
    const counted = (s: any, then: (n: any) => any) => c.bind(c.int(), c.fold(Row, c.int(), s.rows, 0, (n: any, row: any) => c.choose(row.id.$eq(0), n, c.choose(row.id.$eq(1), c.arithmetic("add", n, 1), n))), then);
    const law = invariant<any>("law", (s: any) => counted(s, (a: any) => counted(s, (b: any) => a.$eq(b)))).holds;
    const compiled = lawOf(law, {}, State)!, of = (length: number) => ({ ...states[0]!, rows: Array.from({ length }, () => ({ id: 0, amount: q(0) })) });
    const held = (length: number) => { try { return checks(law, of(length)); } catch { return undefined; } };
    // The longest list the budget is enough for when both walks are charged; one walk alone reaches about twice as far.
    const longest = 24_997;
    expect([held(longest), held(longest + 1)]).toStrictEqual([true, undefined]);
    expect([compiled(of(longest)), compiled(of(longest + 1))]).toStrictEqual([true, undefined]);
  });

  // The longest list of each id the budget is enough for: an id settled by a later choice takes more steps for each row.
  it.each([[0, 49997], [1, 19998], [2, 33331]])("run out of the budget on the element the general reading does, over rows of id %i", (id, longest) => {
    const law = invariant<any>("law", (s: any) => c.bind(c.int(), c.fold(Row, c.int(), s.rows, 0, (n: any, row: any) => c.choose(row.id.$eq(0), n, c.choose(row.id.$eq(1), c.arithmetic("add", n, 1), n))), (n: any) => n.$gte(0))).holds;
    const compiled = lawOf(law, {}, State)!;
    const of = (length: number) => ({ ...states[0]!, rows: Array.from({ length }, () => ({ id, amount: q(0) })) });
    const held = (length: number) => { try { return checks(law, of(length)); } catch { return undefined; } };
    expect([held(longest), held(longest + 1)]).toStrictEqual([true, undefined]);
    expect([compiled(of(longest)), compiled(of(longest + 1))]).toStrictEqual([true, undefined]);
  });

  it("report a violation and a goal a walk finds", () => {
    const machine = c.machine("rows", { state: State, command: c.int().min(1).max(2), initial: [states[0]!],
      update: (state: any, command: any) => c.choose(state.rows.$length().$gte(2), { state }, { state: { rows: c.append(state.rows, { id: command, amount: q(1) }), few: state.few, source: state.source } }) });
    const under = (most: number) => invariant<any>(`under ${most}`, (s: any) => c.bind(c.rational(), total(s.rows), (sum: any) => sum.$lt(q(most))));
    const goal = reach<any>("two", (s: any) => c.bind(c.rational(), total(s.rows), (sum: any) => sum.$eq(q(2))));
    expect(checkMachine(specifyMachine(machine, { invariants: [under(3)], reaches: [goal] }))).toMatchObject({ status: "held", states: 7, reached: [{ status: "reached", trace: { commands: [1, 1] } }] });
    expect(checkMachine(specifyMachine(machine, { invariants: [under(3), under(2)] }))).toMatchObject({ status: "broken", counterexample: { commands: [1, 1], reason: "Invariant under 2 failed" } });
  });
});

describe("a bind of a place that holds no value", () => {
  // The search read the schema of a field some case declares as that of every case, so a bind that fails on every run was `held`.
  const N = c.int(), S = c.object({ on: c.boolean(), doc: c.variants("is", { none: c.object({}), some: c.object({ n: N }) }) });
  const machine = c.machine("m", { state: S, command: c.enum(["go"]), initial: [{ on: true, doc: { is: "none" } }], update: ((state: any, _command: any) => c.bind(N, state.doc.n, () => ({ state: { on: true, doc: state.doc } }))) });
  it("breaks the machine in a search as in a run", () => {
    expect(() => c.runMachine(machine, { on: true, doc: { is: "none" } }, "go")).toThrow("Invalid local construction");
    expect(checkMachine(specifyMachine(machine, {}))).toMatchObject({ status: "broken", counterexample: { reason: "Invalid local construction: $: Expected an integer" } });
  });
});

describe("a copy of a schema given a parser of its own", () => {
  const N = c.int(), Bad = { ...N, parse: (value: any, path = "$") => value === 1 ? { success: false as const, issues: [{ path, message: "no ones" }] } : N.parse(value, path) };
  const S = c.object({ xs: c.array(N) }), Optional = c.object({ xs: c.array(Bad as any).optional() });
  it.each([
    ["after the schema it was copied from", (s: any) => c.bind(N, s.xs.$at(0), () => c.bind(Bad as any, s.xs.$at(0), () => true))],
    ["in a field that may be left out", (s: any) => c.bind(Optional, { xs: s.xs } as any, () => true)],
    ["in such a field of a whole value", (s: any) => c.bind(Optional, s, () => true)],
    ["in a field that is always there", (s: any) => c.bind(c.object({ xs: c.array(Bad as any) }), s, () => true)],
  ])("is asked %s", (_name, build) => {
    const law = invariant<any>("law", build as any).holds, compiled = lawOf(law, {}, S)!;
    expect([compiled({ xs: [2] }), compiled({ xs: [1] })]).toStrictEqual([true, undefined]);
    expect(() => checks(law, { xs: [1] })).toThrow("no ones");
  });
  it("is no proof of its kind where it is the source", () => {
    const loose = { ...N, parse: (value: unknown) => ({ success: true as const, value }) };
    expect(fits({ schema: loose } as any, c.int())).toBe(false);
  });
});

describe("what the search reads ahead of a run", () => {
  it("takes a sum for each case whose name reads the same", () => {
    // Two names a sum tells apart and a comparison does not: the first case's body is entered by a value of the second.
    const N = c.int(), S = c.object({ doc: c.variants("is", { "\u00e9": c.object({ n: N }), "e\u0301": c.object({}) }) });
    const law = invariant<any>("law", (s: any) => c.matchValue(S.shape.doc, s.doc, { "\u00e9": (value: any) => c.bind(N, value.n, () => true), "e\u0301": () => true } as any)).holds;
    const state = { doc: { is: "e\u0301" } };
    expect(() => checks(law, state)).toThrow("Invalid local construction");
    expect(lawOf(law, {}, S)!(state)).toBeUndefined();
  });

  it("leaves a state schema that throws to the run, which reports it", () => {
    const N = c.object({ n: c.int() });
    const state = { ...N, parse: (value: any) => { if (value.n === 1) throw new Error("no ones"); return N.parse(value); } };
    const machine = c.machine("m", { state, command: c.enum(["go"]), initial: [{ n: 0 }], update: ((_state: any, _command: any) => ({ state: { n: 1 } })) as any });
    const report = checkMachine(specifyMachine(machine, {}));
    expect(report).toMatchObject({ status: "broken", counterexample: { commands: ["go"] } });
    expect((report as any).counterexample.reason).toContain("no ones");
  });
});

describe("whether a schema answers every value of a type as it is", () => {
  const type = (schema: unknown) => ({ schema });
  it.each([
    ["the same schema, invariants and all", type(Capped()), "same", true],
    ["another list with a bound", type(c.array(c.int())), c.array(c.int()).max(2), false],
    ["an integer as a number", type(c.int()), c.number(), true],
    ["a number as an integer", type(c.number()), c.int(), false],
    ["a bounded integer as any", type(c.int().max(2)), c.int(), true],
    ["fewer values of an enum", type(c.enum(["a"])), c.enum(["a", "b"]), true],
    ["more values of an enum", type(c.enum(["a", "b"])), c.enum(["a"]), false],
    ["an object of the same fields", type(c.object({ a: c.int().min(0) })), c.object({ a: c.int() }), true],
    ["an object of a field more", type(c.object({ a: c.int(), b: c.int() })), c.object({ a: c.int() }), false],
    ["an object of a field less", type(c.object({})), c.object({ a: c.int() }), false],
    ["a field that may be left out", type(c.object({ a: c.int().optional() })), c.object({ a: c.int() }), false],
    ["a decimal of another scale", type(c.decimal(1)), c.decimal(2), false],
    ["a sum of fewer cases", type(c.variants("is", { a: c.object({}) })), c.variants("is", { a: c.object({}), b: c.object({}) }), true],
    ["a sum told by another field", type(c.variants("is", { a: c.object({}) })), c.variants("of", { a: c.object({}) }), false],
    ["a value as it is", { value: { a: 1 } }, c.object({ a: c.int() }), true],
    ["a text the schema normalizes", { value: "e\u0301" }, c.string(), false],
    ["a named object", type(c.object({ a: c.int() })), c.data("Named", c.object({ a: c.int() })), false],
  ] as const)("%s", (_name, given, schema, answer) => {
    const target = schema === "same" ? (given as { schema: unknown }).schema : schema;
    expect(fits(given as any, target as any)).toBe(answer);
  });
  function Capped() { return c.array(c.int()).max(2); }
});

describe("the type of one of many values", () => {
  it("keeps each distinct type once, and zero apart from negative zero", () => {
    const schema = chisel.int(), tags = ["a"];
    expect(eitherOf([{ value: 0 }, { value: -0 }, { value: 0 }, { value: "0" }, { schema }, { schema }, { schema, tags }])).toStrictEqual({ either: [{ value: 0 }, { value: -0 }, { value: "0" }, { schema }, { schema, tags }] });
    expect(eitherOf([{ value: 1 }, { either: [{ value: 1 }] }])).toStrictEqual({ value: 1 });
    expect(eitherOf([{ value: 1 }, undefined])).toBeUndefined();
  });

  // Comparing each value with every other takes minutes here.
  it("reads a long list once through", () => {
    expect((eitherOf(Array.from({ length: 200000 }, (_, value) => ({ value }))) as any).either.length).toBe(200000);
  });
});
