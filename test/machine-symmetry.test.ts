import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { Decimal } from "decimal.js";

const PHASES = ["pending", "planned", "applying", "applied", "verified"] as const;
const Phase = c.enum(PHASES);
const Table = c.object({ phase: Phase, flagged: c.boolean() });

// A deploy flow of interchangeable tables: each is planned, applied (one at a time) and verified, and may be flagged for review.
function deploy(names: readonly string[], properties: Parameters<typeof v.specifyMachine>[1] = {}, special?: string) {
  const Names = c.enum(names as readonly [string, ...string[]]);
  const Tables = c.object(Object.fromEntries(names.map(name => [name, Table])));
  const State = c.object({ tables: Tables });
  const Command = c.variants("op", { advance: c.object({ table: Names }), flag: c.object({ table: Names }) });
  const initial = { tables: Object.fromEntries(names.map(name => [name, { phase: "pending", flagged: false }])) };
  const machine = c.machine("deploy", {
    state: State, command: Command, initial: [initial as never],
    update: (state: any, command: any) => {
      const phase = (name: string) => state.tables[name].phase;
      const busy = (name: string) => names.filter(other => other !== name).map(other => phase(other).$eq("applying")).reduce((all: any, next: any) => all.$or(next));
      return { state: { tables: Object.fromEntries(names.map(name => {
        const mine = command.table.$eq(name);
        // `special` is the one table that skips planning: an update that tells the tables apart.
        const next = name === special ? c.choose(phase(name).$eq("pending"), "applying", "verified") : c.choose(phase(name).$eq("pending"), "planned", c.choose(phase(name).$eq("planned"), "applying", c.choose(phase(name).$eq("applying"), "applied", c.choose(phase(name).$eq("applied"), "verified", "verified"))));
        const held = phase(name).$eq("planned").$and(busy(name));
        return [name, { phase: c.choose(command.op.$eq("advance").$and(mine), c.choose(held, phase(name), next), phase(name)), flagged: c.choose(command.op.$eq("flag").$and(mine), true, state.tables[name].flagged) }];
      })) } };
    },
  } as never);
  return v.specifyMachine(machine as never, properties as never);
}

const symmetric = (names: readonly string[]) => [{ names, keys: ["tables"], commands: ["table"] }];

// The orbits of the reachable states, counted without the machine's help: each state is the sorted list of its tables.
function orbits(names: readonly string[]): { states: number; orbits: number } {
  const machine = deploy(names).machine as any;
  const commands = names.flatMap(table => [{ op: "advance", table }, { op: "flag", table }]);
  const seen = new Map<string, unknown>();
  const orbit = new Set<string>();
  const queue = [...machine.initial];
  for (const start of queue) seen.set(JSON.stringify(start), start);
  for (let at = 0; at < queue.length; at++) {
    orbit.add(JSON.stringify(Object.values(queue[at].tables).map(table => JSON.stringify(table)).sort()));
    for (const command of commands) {
      const next = c.runMachine(machine, queue[at], command).state;
      if (!seen.has(JSON.stringify(next))) { seen.set(JSON.stringify(next), next); queue.push(next); }
    }
  }
  return { states: seen.size, orbits: orbit.size };
}

describe("a machine without symmetry", () => {
  it("explores every renaming of a state as a state of its own, as before", () => {
    // Measured before `symmetry` existed: 96 states and 384 transitions for 2 tables, 896 and 5,376 for 3.
    expect(v.checkMachine(deploy(["A", "B"]), { maxStates: 100000 })).toMatchObject({ status: "held", states: 96, transitions: 384 });
    expect(v.checkMachine(deploy(["A", "B", "C"]), { maxStates: 100000 })).toMatchObject({ status: "held", states: 896, transitions: 5376 });
    expect(v.checkMachine(deploy(["A", "B"]))).not.toHaveProperty("symmetry");
  });
});

describe("a declared symmetry", () => {
  it("explores one state of each orbit, and answers as the full search does", () => {
    for (const names of [["A", "B"], ["A", "B", "C"]]) {
      const full = v.checkMachine(deploy(names), { maxStates: 100000 });
      const reduced = v.checkMachine(deploy(names, { symmetry: symmetric(names) }), { maxStates: 100000 });
      const counted = orbits(names);
      expect(counted.states).toBe(full.states);
      expect(reduced.status).toBe(full.status);
      expect(reduced.states).toBe(counted.orbits);
      expect(reduced.symmetry).toStrictEqual({ permutations: names.length === 2 ? 2 : 6 });
    }
    // 2 tables: 96 states in 52 orbits; 3 tables: 896 states in 192 (4.7 times fewer, not 6: a state with two equal tables has an orbit of 3 states, one with three equal tables is alone in its orbit).
    expect(v.checkMachine(deploy(["A", "B"], { symmetry: symmetric(["A", "B"]) })).states).toBe(52);
    expect(v.checkMachine(deploy(["A", "B", "C"], { symmetry: symmetric(["A", "B", "C"]) }), { maxStates: 100000 }).states).toBe(192);
  });
  it("gives the same answer to a property that fails, with a counterexample of the same length on the original states", () => {
    const names = ["A", "B", "C"];
    const laws = { invariants: [c.invariant("never two verified", (state: any) => state.tables.A.phase.$ne("verified").$or(state.tables.B.phase.$ne("verified")))] };
    const symmetricLaw = { invariants: [c.invariant("at most one flagged", (state: any) => state.tables.A.flagged.$eq(true).$and(state.tables.B.flagged.$eq(true)).$not().$and(state.tables.A.flagged.$eq(true).$and(state.tables.C.flagged.$eq(true)).$not()).$and(state.tables.B.flagged.$eq(true).$and(state.tables.C.flagged.$eq(true)).$not()))] };
    void laws;
    const full = v.checkMachine(deploy(names, symmetricLaw), { maxStates: 100000 });
    const reduced = v.checkMachine(deploy(names, { ...symmetricLaw, symmetry: symmetric(names) }), { maxStates: 100000 });
    expect(full.status).toBe("broken");
    expect(reduced.status).toBe("broken");
    expect(reduced.counterexample!.commands).toHaveLength(full.counterexample!.commands.length);
    // The run is a real one: it starts at the start, and each step begins where the one before ended, with the machine's own states.
    const run = reduced.counterexample!;
    expect(run.start).toStrictEqual((deploy(names).machine as any).initial[0]);
    let state: unknown = run.start;
    const replayed: unknown[] = [];
    for (const command of run.commands) {
      const result = c.runMachine((deploy(names).machine as any), state as never, command as never);
      replayed.push(...result.steps);
      state = result.state;
    }
    expect(JSON.stringify(state)).toBe(JSON.stringify(run.steps.at(-1)!.after));
    expect(replayed).toStrictEqual(run.steps);
    expect(run.steps.every((step: any, at: number) => at === 0 ? deepEqualJson(step.before, run.start) : deepEqualJson(step.before, run.steps[at - 1]!.after))).toBe(true);
  });
  it("finds a goal as the full search does", () => {
    const names = ["A", "B", "C"];
    const goal = v.reach("all verified", (state: any) => state.tables.A.phase.$eq("verified").$and(state.tables.B.phase.$eq("verified")).$and(state.tables.C.phase.$eq("verified")));
    const full = v.checkMachine(deploy(names, { reaches: [goal] }), { maxStates: 100000 });
    const reduced = v.checkMachine(deploy(names, { reaches: [goal], symmetry: symmetric(names) }), { maxStates: 100000 });
    expect(reduced.reached![0]!.status).toBe(full.reached![0]!.status);
    expect(reduced.reached![0]!.trace!.commands).toHaveLength(full.reached![0]!.trace!.commands.length);
  });
  it("is kept with a fingerprint too", () => {
    const names = ["A", "B", "C"];
    expect(v.checkMachine(deploy(names, { symmetry: symmetric(names) }), { fingerprint: true, maxStates: 100000 })).toMatchObject({ status: "held", states: 192 });
  });

  it("checks symmetry with the selected successful-only fault mode", () => {
    const names = ["A", "B"] as const;
    const State = c.object({ done: c.object({ A: c.boolean(), B: c.boolean() }) });
    type State = c.Infer<typeof State>;
    const Command = c.object({ table: c.enum(names) });
    const machine = c.machine("effectful symmetry", {
      state: State, command: Command, initial: [{ done: { A: false, B: false } }],
      update: (state, command) => ({ effects: [c.effect<State>("write", { done: {
        A: c.choose(command.table.$eq("A"), true, state.done.A),
        B: c.choose(command.table.$eq("B"), true, state.done.B),
      } }, { failure: state })] }),
    });
    const specification = v.specifyMachine(machine, { symmetry: [{ names, keys: ["done"], commands: ["table"] }] });
    expect(v.checkMachine(specification, { faults: false, maxOutcomes: 1 })).toMatchObject({ status: "held", faults: false });
    const broken = v.specifyMachine(machine, {
      invariants: [c.invariant("some table is done", (state: any) => state.done.A.$eq(true).$or(state.done.B.$eq(true)))],
      symmetry: [{ names, keys: ["done"], commands: ["table"] }],
    });
    expect(v.checkMachine(broken, { counterexamples: "each law", maxOutcomes: 1 })).toMatchObject({
      status: "broken",
      reason: expect.stringContaining("maxOutcomes"),
      counterexamples: [{ commands: [], reason: "Initial state violates some table is done" }],
    });
  });
});

const deepEqualJson = (left: unknown, right: unknown) => JSON.stringify(left) === JSON.stringify(right);

describe("a symmetry is checked, not trusted", () => {
  it("refuses an invariant that names one table, and says which", () => {
    const names = ["A", "B", "C"];
    const law = c.invariant("A is never flagged", (state: any) => state.tables.A.flagged.$eq(false));
    expect(() => deploy(names, { invariants: [law], symmetry: symmetric(names) })).toThrow(/declares a symmetry, but Invariant A is never flagged is not symmetric under .*; it names A$/);
    // The same invariant is fine for a machine that does not claim the tables are interchangeable.
    expect(v.checkMachine(deploy(names, { invariants: [law] }), { maxStates: 100000 }).status).toBe("broken");
  });
  it("refuses a goal that names one table", () => {
    expect(() => deploy(["A", "B"], { reaches: [v.reach("B verified", (state: any) => state.tables.B.phase.$eq("verified"))], symmetry: symmetric(["A", "B"]) })).toThrow(/Reach B verified is not symmetric.*; it names B$/);
  });
  it("answers undetermined, naming the command and the permutation, for an update that tells the tables apart", () => {
    const names = ["A", "B"];
    const report = v.checkMachine(deploy(names, { symmetry: symmetric(names) }, "B"), { maxStates: 100000 });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toMatch(/The declared symmetry does not hold: Command \{"op":"advance","table":"[AB]"\} from .* under A→B B→A: the update answers/);
    // Without the declaration the same machine is just searched.
    expect(v.checkMachine(deploy(names, {}, "B"), { maxStates: 100000 }).status).toBe("held");
  });
  it("keeps the declaration as it was written, whatever the caller changes afterwards", () => {
    const written = [{ names: ["A", "B"], keys: ["tables"], commands: ["table"] }];
    const specification = deploy(["A", "B"], { symmetry: written });
    written[0]!.names.length = 0;
    expect(v.checkMachine(specification, { maxStates: 100000 })).toMatchObject({ status: "held", states: 52 });
  });
  it("refuses a declaration that is not one", () => {
    const base = (symmetry: readonly v.Symmetry[], more: Parameters<typeof v.specifyMachine>[1] = {}) => () => deploy(["A", "B", "C"], { symmetry, ...more });
    expect(base([{ names: ["A"], keys: ["tables"] }])).toThrow("at least two names");
    expect(base([{ names: ["A", "A"], keys: ["tables"] }])).toThrow("repeats a name");
    expect(base([{ names: ["A", "B"] }])).toThrow("says nowhere that its names occur");
    expect(base([{ names: ["A", "B"], keys: ["tables"] }, { names: ["B", "C"], keys: ["tables"] }])).toThrow("another symmetry exchanges too");
    expect(base([{ names: ["A", "B"], keys: ["nowhere"] }])).toThrow("path nowhere leads nowhere");
    expect(base([{ names: ["A", "B"], values: ["tables.{}.flagged"] }])).toThrow("not to a string");
    expect(base([{ names: ["A", "B"], keys: ["tables", "tables"] }])).toThrow("lists the path tables twice");
    expect(base([{ names: ["A", "B"], values: ["tables.A.phase"] }])).toThrow("steps through A, a name it exchanges");
    expect(base([{ names: ["A", "B"], keys: ["tables..x"] }])).toThrow("not field names joined");
    expect(base([{ names: ["A", "B", "C", "D", "E", "F", "G", "H"], keys: ["tables"] }])).toThrow("more than 5040");
    expect(base(symmetric(["A", "B", "C"]), { liveness: [v.always("any", (state: any) => state.tables.A.flagged.$eq(true).$or(state.tables.A.flagged.$eq(false)))] })).toThrow("cannot be checked with symmetry");
    expect(base(symmetric(["A", "B", "C"]), { columns: ["tables"] as never })).toThrow("cannot be tabulated with symmetry");
  });
  it("refuses names whose images the state schema does not take", () => {
    // `B` and `C` are tables, `A` is not declared among them: renaming a table to `A` leaves a key the state does not declare.
    expect(() => deploy(["A", "B"], { symmetry: [{ names: ["A", "B", "Z"], keys: ["tables"], commands: ["table"] }] })).toThrow(/takes a state to one the state schema refuses/);
  });
});

describe("names as values, with states that are not plain data", () => {
  // Three workers; the state says which one holds a lock (or none) and how many jobs each has done, a Decimal, so a state is not plain data.
  const Workers = ["w1", "w2", "w3"] as const;
  const Worker = c.decimal(0).min(new Decimal(0)).max(new Decimal(2));
  const workers = (symmetry: boolean, special?: string) => {
    const State = c.object({ holder: c.enum(["none", ...Workers]), done: c.object(Object.fromEntries(Workers.map(name => [name, Worker]))) });
    const Command = c.variants("op", { take: c.object({ worker: c.enum(Workers) }), work: c.object({ worker: c.enum(Workers) }), release: c.object({}) });
    const machine = c.machine("workers", { state: State, command: Command,
      initial: [{ holder: "none", done: { w1: new Decimal(0), w2: new Decimal(0), w3: new Decimal(0) } } as never],
      update: (state: any, command: any) => ({ state: {
        holder: c.choose(command.op.$eq("take").$and(state.holder.$eq("none")), command.worker, c.choose(command.op.$eq("release"), "none", state.holder)),
        done: Object.fromEntries(Workers.map(name => [name, c.choose(command.op.$eq("work").$and(command.worker.$eq(name)).$and(state.holder.$eq(name)).$and(name === special ? state.done[name].$lt(1) : state.done[name].$lt(2)), state.done[name].$plus(1), state.done[name])])) } }) } as never);
    return v.specifyMachine(machine as never, symmetry ? { symmetry: [{ names: [...Workers], keys: ["done"], values: ["holder"], commands: ["worker"] }] } as never : {});
  };
  it("is explored one orbit at a time, as the full search does", () => {
    const full = v.checkMachine(workers(false), { maxStates: 100000 });
    const reduced = v.checkMachine(workers(true), { maxStates: 100000 });
    expect(full.status).toBe("held");
    expect(reduced.status).toBe("held");
    // Holder none, or one of the three; done counts 0..2 each: the full space is 4 x 27 reachable-or-not, the orbits are the multisets.
    expect(full.states).toBe(108);
    // The orbits, counted here: a state renamed by each of the six permutations of the workers, the least text taken.
    const machine = (workers(false) as any).machine;
    const names = [...Workers];
    const perms = (items: string[]): string[][] => items.length < 2 ? [items] : items.flatMap((item, at) => perms([...items.slice(0, at), ...items.slice(at + 1)]).map(rest => [item, ...rest]));
    const text = (state: any, to: string[]) => JSON.stringify({ holder: state.holder === "none" ? "none" : to[names.indexOf(state.holder)], done: Object.fromEntries(names.map((name, at) => [to[at], String(state.done[name])]).sort()) });
    const least = (state: any) => perms(names).map(to => text(state, to)).sort()[0]!;
    const found = new Map<string, unknown>([[JSON.stringify(machine.initial[0], (_k, x) => x instanceof Decimal ? String(x) : x), machine.initial[0]]]);
    const queue: any[] = [machine.initial[0]];
    for (const state of queue) {
      for (const worker of Workers) for (const op of ["take", "work"]) {
        const next = c.runMachine(machine, state, { op, worker } as never).state as any;
        const key = JSON.stringify(next, (_k, x) => x instanceof Decimal ? String(x) : x);
        if (!found.has(key)) { found.set(key, next); queue.push(next); }
      }
      const next = c.runMachine(machine, state, { op: "release" } as never).state as any;
      const key = JSON.stringify(next, (_k, x) => x instanceof Decimal ? String(x) : x);
      if (!found.has(key)) { found.set(key, next); queue.push(next); }
    }
    expect(new Set(queue.map(least)).size).toBe(reduced.states);
    expect(reduced.states).toBe(28);
  });
  it("is told apart by the update here too", () => {
    expect(v.checkMachine(workers(true, "w2"), { maxStates: 100000 }).status).toBe("undetermined");
  });
});
