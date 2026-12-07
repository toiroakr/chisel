import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { mulberry32, sampler } from "../src/world.js";

const field = () => c.int().min(0).max(99);
const bigState = c.object({ a: field(), b: field(), c: field(), d: field(), e: field(), f: field(), g: field(), h: field(), i: field(), j: field() });
type Big = c.Infer<typeof bigState>;
const idle = c.enum(["noop"] as const);
const big = c.machine("deploy", { state: bigState, command: idle, initialFrom: { schema: bigState }, update: state => ({ state }) });
const notBoth = c.invariant<Big>("not both high", state => state.a.$lt(50).$or(state.b.$lt(50)));

describe("a machine whose start is a schema (initialFrom)", () => {
  it("is simulated from a drawn start that is reported in the counterexample, and the same seed repeats it", () => {
    const specification = v.specifyMachine(big, { invariants: [notBoth] });
    const report = v.simulateMachine(specification, { seed: 4, runs: 50 });
    expect(report.status).toBe("broken");
    expect(report.reason).toBe("Initial state violates not both high");
    const start = report.counterexample!.start as Big;
    expect(start.a).toBeGreaterThanOrEqual(50);
    expect(start.b).toBeGreaterThanOrEqual(50);
    expect(v.simulateMachine(specification, { seed: 4, runs: 50 })).toStrictEqual(report);
  });

  it("keeps the drawn start when the violation is found after commands", () => {
    const counting = c.machine("count", { state: c.object({ n: c.int().min(0).max(1_000_000) }), command: c.enum(["inc"] as const),
      initialFrom: { schema: c.object({ n: c.int().min(0).max(2) }) }, update: (state) => ({ state: { n: state.n.$plus(1) } }) });
    const report = v.simulateMachine(v.specifyMachine(counting, { invariants: [c.invariant<{ n: number }>("below 5", state => state.n.$lt(5))] }), { seed: 1, runs: 50, steps: 10 });
    expect(report.status).toBe("broken");
    expect([0, 1, 2]).toContain((report.counterexample!.start as { n: number }).n);
    expect(report.counterexample!.commands.length).toBe(5 - (report.counterexample!.start as { n: number }).n);
  });

  it("is checked as undetermined, naming the domain size, when the starts are too many to list", () => {
    const report = v.checkMachine(v.specifyMachine(big, { invariants: [notBoth] }));
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("100000000000000000000 candidate starts");
    expect(report.reason).toContain("domainLimit (10000)");
  });

  it("gives the other back ends the same undetermined answer", async () => {
    const specification = v.specifyMachine(big, { invariants: [notBoth] });
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("100000000000000000000 candidate starts") });
    expect(await v.proveMachine(specification)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("100000000000000000000 candidate starts") });
    expect(await v.proveMachine(specification, { backend: "lean" })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("100000000000000000000 candidate starts") });
    expect(() => v.toTla(specification)).toThrow("100000000000000000000 candidate starts");
  });

  it("answers exactly what the same machine with the starts listed answers, when the domain is small", () => {
    const state = c.int().min(0).max(5);
    const update = (s: any) => ({ state: c.choose(s.$lt(5), s.$plus(1), s) });
    const listed = c.machine("listed", { state, command: idle, initial: [0, 1, 2, 3], update });
    const from = c.machine("listed", { state, command: idle, initialFrom: { schema: c.int().min(0).max(3) }, update });
    for (const limit of [3, 4, 6]) {
      const invariants = [c.invariant<number>(`below ${limit}`, s => s.$lt(limit))];
      expect(v.checkMachine(v.specifyMachine(from, { invariants }))).toStrictEqual(v.checkMachine(v.specifyMachine(listed, { invariants })));
    }
  });

  it("keeps the starts that meet where, in the check and in the simulation", () => {
    const state = c.int().min(0).max(9);
    const from = c.machine("odd", { state, command: idle, initialFrom: { schema: state, where: s => s.$gte(7) }, update: s => ({ state: s }) });
    const atLeastSeven = v.specifyMachine(from, { invariants: [c.invariant<number>("at least 7", s => s.$gte(7))] });
    expect(v.checkMachine(atLeastSeven).status).toBe("held");
    expect(v.simulateMachine(atLeastSeven, { seed: 2, runs: 100 }).status).toBe("undetermined");
    const below8 = v.specifyMachine(from, { invariants: [c.invariant<number>("below 8", s => s.$lt(8))] });
    expect([8, 9]).toContain(v.checkMachine(below8).counterexample!.start);
  });

  it("lists a schema of exactly domainLimit values", () => {
    const state = c.int().min(0).max(1);
    const from = c.machine("two", { state, command: idle, initialFrom: { schema: state }, update: s => ({ state: s }) });
    expect(v.checkMachine(v.specifyMachine(from, { invariants: [c.invariant<number>("below 2", s => s.$lt(2))] }), { domainLimit: 2 }).status).toBe("held");
  });

  it("reads a drawn start that breaks an invariant as a goal it entered", () => {
    const specification = v.specifyMachine(big, { invariants: [notBoth], reaches: [v.reach<Big>("a high", state => state.a.$gte(50))] });
    const report = v.simulateMachine(specification, { seed: 4, runs: 50 });
    expect(report.reason).toBe("Initial state violates not both high");
    expect(report.reached![0]).toMatchObject({ status: "reached" });
    expect(report.reached![0]!.observedIn).toBeGreaterThanOrEqual(1);
  });

  it("checks drawn starts when there is no command to draw", () => {
    const state = c.int().min(0).max(9);
    const empty = c.machine("empty", { state, command: c.enum(["go"] as const), initialFrom: { schema: state }, update: s => ({ state: s }) });
    const noCommand = { ...empty, command: c.variants("t", {}) as never } as typeof empty;
    const report = v.simulateMachine(v.specifyMachine(noCommand, { invariants: [c.invariant<number>("below 8", s => s.$lt(8))] }), { seed: 3, runs: 200 });
    expect(report.status).toBe("broken");
    expect(report.reason).toBe("Initial state violates below 8");
  });

  it("rejects a where that returns nothing", () => {
    const state = c.int().min(0).max(1);
    expect(() => c.machine("w", { state, command: idle, initialFrom: { schema: state, where: () => undefined }, update: s => ({ state: s }) })).toThrow("must return a condition");
  });

  it("is declared with exactly one of initial and initialFrom", () => {
    const state = c.int().min(0).max(1);
    const update = (s: any) => ({ state: s });
    expect(() => c.machine("none", { state, command: idle, update } as never)).toThrow("exactly one of initial and initialFrom");
    expect(() => c.machine("both", { state, command: idle, initial: [0], initialFrom: { schema: state }, update })).toThrow("exactly one of initial and initialFrom");
  });
});

describe("a start made of many objects that each carry an invariant", () => {
  const Shape = c.object({ present: c.boolean(), required: c.boolean(), unique: c.boolean() })
    .refine("required only when present", s => s.required.$eq(false).$or(s.present.$eq(true)))
    .refine("unique only when present", s => s.unique.$eq(false).$or(s.present.$eq(true)));
  const slots = Object.fromEntries(Array.from({ length: 40 }, (_, index) => [`h${index}`, Shape]));
  const State = c.object(slots);
  const machine = c.machine("history", { state: State, command: idle, initialFrom: { schema: State }, update: state => ({ state }) });

  it("draws a start whose every object keeps its invariant, though a draw that keeps all forty at once is rare", () => {
    const starts = v.simulateMachine(v.specifyMachine(machine, { invariants: [] }), { seed: 3, runs: 20, steps: 1 });
    expect(starts.reason).toBe("sampled 20 runs, no violation");
  });
});

describe("the local redraw of an object that carries an invariant", () => {
  it("shares one budget across nested objects, so an unsatisfiable invariant ends instead of multiplying the retries", () => {
    const never = (v: c.TermOf<{ y: boolean }>) => c.and(v.y.$eq(true), v.y.$eq(false)) as never;
    const inner = c.object({ y: c.boolean() }).refine("never", never);
    const outer = c.object({ a: inner, z: c.boolean() }).refine("never", v => c.and(v.z.$eq(true), v.z.$eq(false)) as never);
    let parses = 0;
    const parse = inner.parse.bind(inner);
    inner.parse = (value: unknown) => { parses++; return parse(value); };
    expect(sampler(outer as never, [], mulberry32(1))()).toBeUndefined();
    expect(parses).toBeLessThan(500_000);
  });

  const Slot = c.object({ n: c.int().min(0).max(50), m: c.int().min(0).max(50) }).refine("same", v => v.n.$eq(v.m));
  const drawnOf = (schema: unknown, draws = 4) => {
    const draw = sampler(schema as never, [], mulberry32(1));
    return Array.from({ length: draws }, () => draw()).filter(value => value !== undefined);
  };

  it("still draws a schema of forty objects that each keep their invariant on one draw in fifty", () => {
    expect(drawnOf(c.object(Object.fromEntries(Array.from({ length: 40 }, (_, index) => [`s${index}`, Slot])))).length).toBeGreaterThanOrEqual(1);
  }, 30_000);

  it("counts the elements of a fixed-length array and the entries of a record too", () => {
    expect(drawnOf(c.object({ slots: c.array(Slot).min(40).max(40) }), 1)).toHaveLength(1);
    expect(drawnOf(c.object({ slots: c.record(Slot).min(40).max(40) }), 1)).toHaveLength(1);
  }, 30_000);
});
