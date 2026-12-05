import { isDeepStrictEqual } from "node:util";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { deepEqual } from "../src/equal.js";
import { interpret } from "../src/model.js";
import { runMachineOutcomes } from "../src/machine.js";
import { holds, rootTerm } from "../src/rule.js";

// Importing the search installs the fast paths; each of them must answer as the general path does, which an observer or a callback asks for.
const general = { observe: () => undefined };

describe("deepEqual of plain data", () => {
  const hole = [1, , 3];
  const withProperty = Object.assign([1, 2], { extra: true });
  const symbol = Symbol("s");
  const hidden = Object.defineProperty({ a: 1 }, "b", { value: 2, enumerable: false });
  const cycle: Record<string, unknown> = { a: 1 };
  cycle.self = cycle;
  const otherCycle: Record<string, unknown> = { a: 1 };
  otherCycle.self = otherCycle;
  const deep = (depth: number): unknown => depth === 0 ? 1 : { next: deep(depth - 1) };
  const pairs: [string, unknown, unknown][] = [
    ["equal records", { a: 1, b: [true, "x", null] }, { b: [true, "x", null], a: 1 }],
    ["a different value", { a: 1 }, { a: 2 }],
    ["a missing key", { a: 1 }, { a: 1, b: undefined }],
    ["undefined against a missing key", { a: undefined }, { b: undefined }],
    ["an array against an object", [1], { 0: 1 }],
    ["a hole against undefined", hole, [1, undefined, 3]],
    ["two holes", hole, [1, , 3]],
    ["an array with a property", withProperty, [1, 2]],
    ["two arrays with one property", withProperty, Object.assign([1, 2], { extra: true })],
    ["an array with a symbol key", [1], Object.assign([1], { [symbol]: 2 })],
    ["a hole and an extra key against a full array", Object.assign([1, , 3], { extra: 2 }), [1, 2, 3]],
    ["a symbol key", { [symbol]: 1 }, { [symbol]: 2 }],
    ["a symbol key on one side", { [symbol]: 1 }, {}],
    ["a key that is not enumerable", hidden, { a: 1 }],
    ["a key that is not enumerable on both", hidden, Object.defineProperty({ a: 1 }, "b", { value: 2, enumerable: false })],
    ["-0 against 0", { a: -0 }, { a: 0 }],
    ["NaN against NaN", { a: NaN }, { a: NaN }],
    ["dates", { a: new Date(1) }, { a: new Date(2) }],
    ["equal dates", { a: new Date(1) }, { a: new Date(1) }],
    ["maps", new Map([[1, { a: 1 }]]), new Map([[1, { a: 1 }]])],
    ["cycles", cycle, otherCycle],
    ["a null prototype", Object.create(null), {}],
    ["nesting past the fast path's depth", deep(100), deep(100)],
    ["nesting past the fast path's depth, differing at the bottom", deep(100), deep(99)],
  ];
  for (const [name, left, right] of pairs) {
    it(`answers as node does for ${name}`, () => {
      expect(deepEqual(left, right)).toBe(isDeepStrictEqual(left, right));
    });
  }
});

describe("a comparison of text read by a compiled rule", () => {
  const state = rootTerm<{ a: string; b: string }>("state");
  const texts = ["", "a", "b", "ab", "ad", "ać", "é", "é", "e", "éa", "z", "😀", "Ab"];
  for (const operator of ["$lt", "$lte", "$gt", "$gte", "$eq", "$ne"] as const) {
    it(`orders text as the general path does under ${operator}`, () => {
      const rule = state.a[operator](state.b as never) as never;
      for (const a of texts) for (const b of texts) expect(holds(rule, { state: { a, b } }), `${JSON.stringify(a)} ${operator} ${JSON.stringify(b)}`).toBe(holds(rule, { state: { a, b } }, () => undefined));
    });
  }
});

describe("a transition compiled once", () => {
  const Row = c.object({ n: c.int().min(0).max(9), on: c.boolean() });
  const template = (limit: number) => c.model("shape", (input: any) => c.bind(c.int().min(0).max(100), input.n, (n: any) => c.choose<unknown>(n.$gt(limit), { n: n.$minus(1), on: false }, { n: n.$plus(1), on: input.on })) as never) as unknown as { expression: unknown };

  it("answers what the general path answers", () => {
    const { expression } = template(4);
    for (const n of [0, 4, 5, 9]) for (const on of [true, false]) {
      expect(interpret(expression, { n, on })).toStrictEqual(interpret(expression, { n, on }, general));
    }
  });
  it("runs out of steps at the same point, and says the same", () => {
    const { expression } = template(4);
    for (let steps = 1; steps < 12; steps++) {
      const outcome = (options: object) => { try { return { value: interpret(expression, { n: 7, on: true }, options) }; } catch (error) { return { error: (error as Error).message }; } };
      expect(outcome({ steps }), `${steps} steps`).toStrictEqual(outcome({ steps, ...general }));
    }
  });
  it("reads a hole of a list as undefined, as the general path does", () => {
    const sparse = [{ n: 1 }, , { n: 3 }];
    expect(interpret(sparse, {})).toStrictEqual(interpret(sparse, {}, general));
    expect(interpret(sparse, {})).toStrictEqual([{ n: 1 }, undefined, { n: 3 }]);
  });
  it("refuses what its schema refuses, with the general path's message", () => {
    const { expression } = template(4);
    const outcome = (options: object) => { try { return interpret(expression, { n: 101, on: true }, options); } catch (error) { return (error as Error).message; } };
    expect(outcome({})).toMatch(/^Invalid local construction/);
    expect(outcome({})).toBe(outcome(general));
  });
  void Row;
});

describe("guards shared by the leaves of a transition", () => {
  // One guard object written into every leaf, as a model that writes one value per leaf does.
  const leaves = (reads: { count: number }) => {
    const expression = (c.model("leaves", (input: any) => {
      const big = input.n.$gt(5), mid = input.n.$gt(2);
      const leaf = (high: number, middle: number, low: number) => c.choose<number>(big, high, c.choose<number>(mid, middle, low));
      const again = c.bind(c.int().min(0).max(100), input.n, (n: any) => ({ inner: leaf(1, 2, 3), n: n.$plus(0) }));
      return { a: leaf(100, 200, 300), b: leaf(10, 20, 30), c: leaf(7, 8, 9), again, other: c.choose<number>(mid, 1, c.choose<number>(big, 2, 3)) } as never;
    }) as unknown as { expression: unknown }).expression;
    const scope = (n: number) => Object.defineProperty({}, "n", { enumerable: true, get: () => { reads.count++; return n; } });
    return { expression, scope };
  };
  it("answers what the general path answers, for every side of each guard", () => {
    const { expression, scope } = leaves({ count: 0 });
    for (const n of [0, 2, 3, 5, 6, 9]) expect(interpret(expression, scope(n))).toStrictEqual(interpret(expression, scope(n), general));
  });
  it("asks each guard once of a scope, not once for every leaf", () => {
    const reads = { count: 0 };
    const { expression, scope } = leaves(reads);
    interpret(expression, scope(9));
    const compiled = reads.count;
    reads.count = 0;
    interpret(expression, scope(9), general);
    // `big` once for the three chains of the outer scope, the bind's own read of `n`, `big` once in the scope the bind makes, and `mid` once for the chain that asks it first; the general path reads them for every leaf.
    expect(compiled).toBe(4);
    expect(reads.count).toBeGreaterThan(compiled);
  });
  it("runs out of steps at the same point as the general path, chains of guards included", () => {
    const { expression, scope } = leaves({ count: 0 });
    for (let steps = 0; steps < 40; steps++) {
      const outcome = (options: object) => { try { return { value: interpret(expression, scope(4), options) }; } catch (error) { return { error: (error as Error).message }; } };
      expect(outcome({ steps }), `${steps} steps`).toStrictEqual(outcome({ steps, ...general }));
    }
  });
});

describe("a search", () => {
  const State = c.object({ n: c.int().min(0).max(5) });
  const Command = c.enum(["inc", "dec", "stay"] as const);
  const make = (count: { parses: number }) => {
    const counting = { ...State, parse: (value: unknown) => { count.parses++; return State.parse(value); } } as typeof State;
    return v.specifyMachine(c.machine("counter", { state: counting, command: Command, initial: [{ n: 0 }],
      update: (state, command) => ({ state: { n: c.choose<number>(command.$eq("inc").$and(state.n.$lt(5)), state.n.$plus(1), c.choose<number>(command.$eq("dec").$and(state.n.$gt(0)), state.n.$minus(1), state.n)) } as never }) }));
  };
  it("parses a state a transition leaves as it was no more than the one it came from", () => {
    const count = { parses: 0 };
    const report = v.checkMachine(make(count));
    expect(report).toMatchObject({ status: "held", states: 6, transitions: 18 });
    // The start once, then the states of the ten transitions that change one; the eight that leave it are the state already held.
    expect(count.parses).toBeLessThanOrEqual(1 + 10);
  });
  it("answers a copy of a date a command wrote back as it was, not the date itself", () => {
    const Dated = c.object({ at: c.jsDate() });
    const dated = c.machine("dated", { state: Dated, command: c.enum(["stay"] as const), initial: [{ at: new Date(0) }], update: state => ({ state: { at: state.at } as never }) });
    const [start] = dated.initial;
    const [outcome] = runMachineOutcomes(dated, start!, "stay", { parsed: true });
    expect(outcome!.result!.state.at).toStrictEqual(start!.at);
    expect(outcome!.result!.state.at).not.toBe(start!.at);
  });
  it("finds the counterexample it found before", () => {
    const broken = v.specifyMachine(make({ parses: 0 }).machine, { invariants: [v.invariant("below 3", (state: any) => state.n.$lt(3))] });
    expect(v.checkMachine(broken)).toMatchObject({ status: "broken", counterexample: { commands: ["inc", "inc", "inc"], reason: "Invariant below 3 failed" } });
  });
});

describe("the benchmark machine", () => {
  it("is held, with the states its flags and counters make", async () => {
    process.env.BENCH_COUNTER = "3";
    const { deploy } = await import("../bench/model-check.js");
    // 4 reachable settings of each table's flags, and each counter from 0 to 3.
    expect(v.checkMachine(deploy)).toMatchObject({ status: "held", states: 4 * 4 * 4 * 4 });
  });
});
