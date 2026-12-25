import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { refinementOf } from "../src/machine-refine.js";
import { runMachineOutcomes } from "../src/machine.js";

const PHASES = ["pending", "planned", "applying", "applied", "verified"] as const;
const Table = c.object({ phase: c.enum(PHASES), flagged: c.boolean() });
type Progress = "none" | "some" | "all";

// Interchangeable tables, each advanced one phase at a time (one applying at a time) and flaggable, refined onto none / some / all of them verified.
// `special` is the one table whose update differs, so the machine is not symmetric; `unsound` lets a flag undo the work, which the coarse machine never does.
function detailedOf(names: readonly string[], options: { special?: string; unsound?: boolean; startsFrom?: boolean; stuckWhenFlagged?: boolean } = {}) {
  const Names = c.enum(names as readonly [string, ...string[]]);
  const State = c.object({ tables: c.object(Object.fromEntries(names.map(name => [name, Table]))) });
  const Command = c.variants("op", { advance: c.object({ table: Names }), flag: c.object({ table: Names }) });
  const initial = { tables: Object.fromEntries(names.map(name => [name, { phase: "pending", flagged: false }])) };
  const update = (state: any, command: any) => {
    const phase = (name: string) => state.tables[name].phase;
    const busy = (name: string) => names.filter(other => other !== name).map(other => phase(other).$eq("applying")).reduce((all: any, next: any) => all.$or(next));
    return { state: { tables: Object.fromEntries(names.map(name => {
      const mine = command.table.$eq(name);
      const next = name === options.special
        ? c.choose(phase(name).$eq("pending"), "applying", "verified")
        : c.choose(phase(name).$eq("pending"), "planned", c.choose(phase(name).$eq("planned"), "applying", c.choose(phase(name).$eq("applying"), "applied", "verified")));
      const held = options.stuckWhenFlagged === true ? state.tables[name].flagged.$eq(true) : phase(name).$eq("planned").$and(busy(name));
      const flagged = c.choose(command.op.$eq("flag").$and(mine), true, state.tables[name].flagged);
      const undone = options.unsound === true
        ? c.choose(command.op.$eq("flag").$and(mine).$and(phase(name).$eq("verified")), "pending", phase(name))
        : phase(name);
      return [name, { phase: c.choose(command.op.$eq("advance").$and(mine), c.choose(held, phase(name), next), undone), flagged }];
    })) } };
  };
  const startsFrom = options.startsFrom === true
    ? { initialFrom: { schema: c.object({ tables: c.object(Object.fromEntries(names.map(name => [name, c.object({ phase: c.literal("pending"), flagged: c.boolean() })]))) }) } }
    : { initial: [initial as never] };
  return c.machine("deploy", { state: State, command: Command, ...startsFrom, update } as never);
}

const Progress = c.enum(["none", "some", "all"] as const);
const coarse = c.machine("progress", {
  state: c.object({ progress: Progress }), command: c.variants("op", { start: c.object({}), finish: c.object({}) }), initial: [{ progress: "none" }],
  update: (state: any, command: any) => ({ state: { progress:
    c.choose<Progress>(command.op.$eq("start").$and(state.progress.$eq("none")), "some",
      c.choose<Progress>(command.op.$eq("finish").$and(state.progress.$ne("all")), "all", state.progress)) } }),
} as never);

const mapOf = (names: readonly string[], favourite?: string) => (state: any) => {
  const verified = names.map(name => state.tables[name].phase.$eq("verified")).reduce((all: any, next: any) => all.$and(next));
  const started = names.map(name => state.tables[name].phase.$ne("pending")).reduce((all: any, next: any) => all.$or(next));
  const base = c.choose<Progress>(verified, "all", c.choose<Progress>(started, "some", "none"));
  return { progress: favourite === undefined ? base : c.choose<Progress>(state.tables[favourite].flagged.$eq(true).$and(verified.$not()), "some", base) };
};

const refines = (names: readonly string[], machine = detailedOf(names), map = mapOf(names)) =>
  v.abstracts("deploy refines progress", machine as never, coarse as never, { map: map as never });
const symmetric = (names: readonly string[]) => [{ names, keys: ["tables"], commands: ["table"] }];
const four = ["a", "b", "c", "d"];
const three = ["a", "b", "c"];

describe("checkRefinement with symmetry", () => {
  it("explores one state of each orbit and holds, where the exact search explores every state", () => {
    const exact = v.checkRefinement(refines(three));
    const reduced = v.checkRefinement(refines(three), { symmetry: symmetric(three) });
    expect(exact.status).toBe("held");
    expect(exact.states).toBe(896);
    expect(reduced.status).toBe("held");
    expect(reduced.states).toBeLessThan(200);
    expect(reduced.symmetry).toStrictEqual({ permutations: 6 });
    expect(reduced.coarseStates).toBe(exact.coarseStates);
  });

  it("still finds an unsound step, with a trace that is a run of the machine", () => {
    const report = v.checkRefinement(refines(three, detailedOf(three, { unsound: true })), { symmetry: symmetric(three) });
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("unsound step");
    expect(report.counterexample).toBeDefined();
    expect(report.counterexample!.commands.length).toBeGreaterThan(0);
    // Running the commands again from the start reaches the state the last step ends in.
    const machine = detailedOf(three, { unsound: true });
    let state: unknown = report.counterexample!.start;
    for (const command of report.counterexample!.commands) state = runMachineOutcomes(machine as never, state as never, command as never, { maxCommands: 1000, maxOutcomes: 1000, parsed: true })[0]!.result!.state;
    expect(state).toStrictEqual(report.counterexample!.steps.at(-1)!.after);
  });

  it("is undetermined, naming the state and its image, where the map tells the interchangeable names apart", () => {
    const report = v.checkRefinement(refines(three, detailedOf(three), mapOf(three, "a")), { symmetry: symmetric(three) });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("map is not invariant under the declared symmetry");
  });

  it("is undetermined where the machine itself tells the names apart, as checkMachine refuses a symmetry that does not hold", () => {
    const report = v.checkRefinement(refines(three, detailedOf(three, { special: "a" })), { symmetry: symmetric(three) });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("symmetry");
  });

  it("reaches the four tables that the exact search takes tens of thousands of states for", () => {
    const report = v.checkRefinement(refines(four), { symmetry: symmetric(four) });
    expect(report.status).toBe("held");
    expect(report.states).toBeLessThan(1000);
  }, 15_000);
});

describe("checkRefinement with fingerprint", () => {
  it("counts the keys it hashed, the states mapped as well as those queued, in its collision bound", () => {
    const hashed = v.checkRefinement(refines(three), { fingerprint: true });
    expect(hashed.fingerprint!.collisionBound).toBeGreaterThan((hashed.states * (hashed.states - 1)) / 2 ** 129);
  });

  it("answers as the exact search does, and says it is probabilistic", () => {
    const exact = v.checkRefinement(refines(three));
    const hashed = v.checkRefinement(refines(three), { fingerprint: true });
    expect(hashed.status).toBe("held");
    expect(hashed.states).toBe(exact.states);
    expect(hashed.transitions).toBe(exact.transitions);
    expect(hashed.fingerprint!.bits).toBe(128);
    expect(hashed.fingerprint!.collisionBound).toBeGreaterThan(0);
    expect(hashed.fingerprint!.collisionBound).toBeLessThan(1e-20);
    expect(exact.fingerprint).toBeUndefined();
  });

  it("finds an unsound step with its trace", () => {
    const report = v.checkRefinement(refines(three, detailedOf(three, { unsound: true })), { fingerprint: true });
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("unsound step");
    expect(report.counterexample).toBeDefined();
    expect(report.counterexample!.start).toStrictEqual({ tables: { a: { phase: "pending", flagged: false }, b: { phase: "pending", flagged: false }, c: { phase: "pending", flagged: false } } });
    expect(report.fingerprint).toBeDefined();
  });

  it("combines with symmetry", () => {
    const report = v.checkRefinement(refines(three), { fingerprint: true, symmetry: symmetric(three) });
    expect(report.status).toBe("held");
    expect(report.states).toBeLessThan(200);
    expect(report.fingerprint).toBeDefined();
  });
});

describe("checkRefinement with sampleStarts", () => {
  const starts = (map = mapOf(three)) => refines(three, detailedOf(three, { startsFrom: true }), map);

  it("is undetermined at once, as before, where the starts are too many to list and no sample is asked for", () => {
    const report = v.checkRefinement(starts(), { domainLimit: 4 });
    expect(report.status).toBe("undetermined");
    expect(report.sample).toBeUndefined();
  });

  it("checks the sampled starts and answers undetermined, never held, naming the sample", () => {
    const report = v.checkRefinement(starts(), { domainLimit: 4, sampleStarts: 3, seed: 1 });
    expect(report.status).toBe("undetermined");
    expect(report.sample).toMatchObject({ seed: 1 });
    expect(report.sample!.starts).toBeGreaterThan(0);
    expect(report.reason).toContain("this is not held");
    expect(report.states).toBeGreaterThan(0);
  });

  it("is broken, with a real counterexample, where a sampled start breaks the refinement", () => {
    const report = v.checkRefinement(refines(three, detailedOf(three, { startsFrom: true, unsound: true })), { domainLimit: 4, sampleStarts: 8, seed: 1 });
    expect(report.status).toBe("broken");
    expect(report.failure).toBe("unsound step");
    expect(report.counterexample).toBeDefined();
    expect(report.counterexample!.commands.length).toBeGreaterThan(0);
    expect(report.sample).toBeDefined();
  });

  it("does not call a start that misses a terminal state broken: the starts not drawn may reach it", () => {
    const coarseSpec = v.specifyMachine(coarse as never, { terminal: (state: any) => state.progress.$eq("all") } as never);
    const stuck = v.abstracts("stuck", detailedOf(three, { startsFrom: true, stuckWhenFlagged: true }) as never, coarseSpec as never, { map: mapOf(three) as never });
    const outcomes = [1, 2, 3, 4, 5, 6, 7, 8].map(seed => v.checkRefinement(stuck, { domainLimit: 7, sampleStarts: 1, seed }));
    expect(outcomes.every(report => report.status !== "broken" && report.status !== "held")).toBe(true);
    expect(outcomes.some(report => report.reason!.includes("does not reach every terminal state"))).toBe(true);
  });

  it("gives the same sample for the same seed", () => {
    const first = v.checkRefinement(starts(), { domainLimit: 4, sampleStarts: 3, seed: 7 });
    const second = v.checkRefinement(starts(), { domainLimit: 4, sampleStarts: 3, seed: 7 });
    expect(second).toStrictEqual(first);
  });

  it("refuses a seed that is no 32-bit unsigned integer", () => {
    expect(() => v.checkRefinement(starts(), { domainLimit: 4, sampleStarts: 3, seed: -1 })).toThrow(/seed must be an integer/);
  });
});

describe("the exploration options of a larger machine's check", () => {
  it("are about that machine: they leave the refinement it assumes as it was", () => {
    const abstraction = refines(three);
    const alone = refinementOf(abstraction, {});
    const within = refinementOf(abstraction, { fingerprint: true, sampleStarts: 2, symmetry: symmetric(three) } as never);
    expect(within.states).toBe(alone.states);
    expect(within.fingerprint).toBeUndefined();
    expect(within.symmetry).toBeUndefined();
  });
});
