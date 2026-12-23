import { describe, expect, it } from "vitest";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { groupStarts } from "../src/machine-groups.js";
import { cli } from "../src/cli.js";

type Start = { tag: string; a: number; b: number };
const State = c.object({ tag: c.string(), a: c.int().min(0).max(5), b: c.int().min(0).max(3) });

// `how` says how `tag` is written by the update: as the state has it (constant), through a binding the analysis does not read (the same
// values, so the same machine, with the field left variable), or changed by one command (variable).
const counters = (how: "kept" | "bound" | "changed", starts: readonly Start[], laws: Parameters<typeof v.specifyMachine>[1] = {}) => v.specifyMachine(c.machine("counters", {
  state: State, command: c.enum(["incA", "incB", "flip"] as const), initial: starts,
  update: (state, command) => ({ state: {
    tag: how === "kept" ? state.tag : how === "bound" ? c.bind(c.string(), state.tag, tag => tag) : c.choose<string>(command.$eq("flip"), "z", state.tag),
    a: c.choose<number>(command.$eq("incA").$and(state.a.$lt(5)), state.a.$plus(1), state.a),
    b: c.choose<number>(command.$eq("incB").$and(state.b.$lt(3)), state.b.$plus(1), state.b) } }),
}), laws);

const at = (tag: string, a = 0): Start => ({ tag, a, b: 0 });

describe("the fields no command changes", () => {
  it("are the fields the update writes back as the state has them", () => {
    const found = groupStarts(counters("kept", [at("x"), at("y")]).machine);
    expect(found?.constants).toStrictEqual(["tag"]);
    expect(found?.groups.map(group => group.map((start: any) => start.tag))).toStrictEqual([["x"], ["y"]]);
  });
  it("are none where a command can change the field, or the update is not read to the field", () => {
    expect(groupStarts(counters("changed", [at("x"), at("y")]).machine)).toBeUndefined();
    expect(groupStarts(counters("bound", [at("x"), at("y")]).machine)).toBeUndefined();
  });
  it("make no group where every start has the same values, or there is one start", () => {
    expect(groupStarts(counters("kept", [at("x"), at("x", 1)]).machine)).toBeUndefined();
    expect(groupStarts(counters("kept", [at("x")]).machine)).toBeUndefined();
  });
  it("are read through the effects of a command, the state each leaves and the one its failure leaves", () => {
    const flow = (failureTag: string) => c.machine("flow", {
      state: State, command: c.enum(["go"] as const), initial: [at("x"), at("y")],
      update: state => ({ effects: [c.effect("write", { tag: state.tag, a: state.a, b: state.b.$plus(1) } as never, { failure: { tag: failureTag === "kept" ? state.tag : "z", a: state.a, b: state.b } as never })] }),
    });
    // `a` is written back by every effect too; `b` is not.
    expect(groupStarts(flow("kept") as never)?.constants).toStrictEqual(["tag", "a"]);
    expect(groupStarts(flow("moved") as never)).toBeUndefined();
  });
});

describe("a machine searched one group at a time", () => {
  const starts = [at("x"), at("y"), at("x", 1)];
  it("reaches the states and transitions of the one queue, and says how many groups there were", () => {
    const together = v.checkMachine(counters("bound", starts));
    const apart = v.checkMachine(counters("kept", starts));
    expect(apart.status).toBe("held");
    expect(apart.states).toBe(together.states);
    expect(apart.transitions).toBe(together.transitions);
    expect(together.groups).toBeUndefined();
    // x: a from 0 (or 1) and b from 0, 6 x 4 states; y the same.
    expect(apart.groups).toStrictEqual({ count: 2, largest: 24 });
  });
  it("finds the counterexample the one queue finds: the shortest, and the first start's at a tie", () => {
    const law = { invariants: [c.invariant("under", (s: any) => s.a.$lt(4))] };
    for (const set of [[at("x"), at("y", 2)], [at("x", 2), at("y", 2)], [at("y", 2), at("x", 2)], [at("x", 2), at("y"), at("x", 3), at("y", 2)], [at("x", 4), at("y", 2)]]) {
      const together = v.checkMachine(counters("bound", set, law));
      const apart = v.checkMachine(counters("kept", set, law));
      expect(apart.status).toBe("broken");
      expect(apart.counterexample).toStrictEqual(together.counterexample);
      expect(apart.reached).toStrictEqual(together.reached);
    }
  });
  it("reports the goals as the one queue does, those found before a violation but not after it", () => {
    const goals = [v.reach("a is 3", (s: any) => s.a.$eq(3)), v.reach("b is 2", (s: any) => s.b.$eq(2)), v.reach("never", (s: any) => s.a.$gt(9))];
    for (const set of [[at("x"), at("y", 1)], [at("y", 2), at("x")], [at("x", 1), at("y", 1), at("x")]]) {
      for (const invariants of [[], [c.invariant("under", (s: any) => s.a.$lt(4))], [c.invariant("b under", (s: any) => s.b.$lt(2))]]) {
        const law = { invariants, reaches: goals };
        const together = v.checkMachine(counters("bound", set, law));
        const apart = v.checkMachine(counters("kept", set, law));
        expect({ ...apart, groups: undefined, states: 0, transitions: 0 }).toStrictEqual({ ...together, groups: undefined, states: 0, transitions: 0 });
        if (apart.status === "held") expect([apart.states, apart.transitions]).toStrictEqual([together.states, together.transitions]);
      }
    }
  });
  it("answers as the one queue does where a limit cuts the search", () => {
    for (const limit of [{ maxStates: 30 }, { maxDepth: 2 }, { maxStates: 48 }]) {
      const together = v.checkMachine(counters("bound", starts), limit);
      const apart = v.checkMachine(counters("kept", starts), limit);
      expect({ ...apart, groups: undefined }).toStrictEqual({ ...together, groups: undefined });
    }
  });
  it("keeps the one queue where the answer reads the whole graph: liveness and columns", () => {
    const eventually = v.checkMachine(counters("kept", starts, { liveness: [v.eventually("a is 5", (s: any) => s.a.$eq(5))], fair: ["incA"] as never }));
    expect(eventually.groups).toBeUndefined();
    const tabled = v.checkMachine(counters("kept", starts, { columns: ["a"] as never }));
    expect(tabled.groups).toBeUndefined();
  });
  it("is cut by a memory bound only where one group does not fit, as the one queue is", () => {
    const report = v.checkMachine(counters("kept", starts), { maxMemory: 1 });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toMatch(/maxMemory/);
  });
});

describe("the groups searched in parallel", () => {
  const set = [at("x", 2), at("y"), at("x", 1), at("z", 2)];
  const goals = [v.reach("b is 2", (s: any) => s.b.$eq(2))];
  const drive = (options: { jobs: number }, run: (spec: ReturnType<typeof counters>) => (index: number) => Promise<v.GroupSummary | undefined>, laws: Parameters<typeof v.specifyMachine>[1]) => {
    const spec = counters("kept", set, laws);
    return v.checkMachineParallel(spec, options, run(spec));
  };
  const law = { invariants: [c.invariant("under", (s: any) => s.a.$lt(4))], reaches: goals };
  it("gives the report the one thread gives, whatever the number of jobs and the order the groups finish in", async () => {
    const single = v.checkMachine(counters("kept", set, law));
    for (const jobs of [1, 2, 4, 8]) {
      const report = await drive({ jobs }, spec => async index => {
        await new Promise(wait => setTimeout(wait, (3 - index) * 5));
        return v.checkMachineGroup(spec, index);
      }, law);
      expect(report).toStrictEqual(single);
    }
    expect(single.status).toBe("broken");
  });
  it("gives the held report of the one thread, goals and counts", async () => {
    const held = { reaches: goals };
    const single = v.checkMachine(counters("kept", set, held));
    expect(single.status).toBe("held");
    expect(await drive({ jobs: 3 }, spec => async index => v.checkMachineGroup(spec, index), held)).toStrictEqual(single);
  });
  it("searches the machine whole where a group could not be searched alone", async () => {
    expect(await drive({ jobs: 2 }, () => async () => undefined, law)).toStrictEqual(v.checkMachine(counters("bound", set, law)));
  });
  it("refuses a number of jobs that is not a positive safe integer", async () => {
    await expect(drive({ jobs: 0 }, () => async () => undefined, law)).rejects.toThrow("jobs must be a positive safe integer");
  });
  it("refuses a non-boolean faults option before dispatching a group or worker", async () => {
    const spec = counters("kept", set, law);
    expect(() => v.checkMachineGroup(spec, 0, { faults: "none" as never })).toThrow("faults must be a boolean");
    await expect(v.checkMachineParallel(spec, { jobs: 2, faults: "none" as never }, async () => undefined)).rejects.toThrow("faults must be a boolean");
  });
});

describe("chisel model-check --jobs", () => {
  const file = resolve(import.meta.dirname, "fixtures/groups.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, "--json", ...argv], { captureLogs: true, quiet: true } as never);
  it("reports the counterexample of the one thread, searching each group in a worker", async () => {
    const one = await run();
    const four = await run("--jobs", "4");
    const read = (result: Awaited<ReturnType<typeof run>>) => JSON.parse(result.logs.entries.map(entry => entry.message).join("\n"));
    expect(read(four)[0].status).toBe("broken");
    expect(read(four)).toStrictEqual(read(one));
    expect(read(one)[0].groups.count).toBe(2);
  }, 60000);
  it("is refused with --simulate, --mutate and --engine tla", async () => {
    for (const other of ["--simulate", "--mutate", "--engine=tla"]) {
      const refused = await run("--jobs", "2", other);
      expect(refused.exitCode).toBe(1);
      expect(String(refused.error?.message)).toContain("--jobs is only used with --engine chisel");
    }
  });
});

describe("hundreds of thousands of groups", () => {
  const GROUPS = 300_000;
  // One start per id; no command changes `id`, so every start is a group of two states (done false, then true).
  const many = (laws: Parameters<typeof v.specifyMachine>[1] = {}) => v.specifyMachine(c.machine("many", {
    state: c.object({ id: c.int().min(0).max(GROUPS), done: c.boolean() }), command: c.enum(["finish"] as const),
    initial: Array.from({ length: GROUPS }, (_, id) => ({ id, done: false })),
    update: (state, command) => ({ state: { id: state.id, done: c.choose<boolean>(command.$eq("finish"), true, state.done) } }),
  }), laws);
  it("answers held with the counts of the one queue", () => {
    const report = v.checkMachine(many(), { maxStates: 10_000_000 });
    expect([report.status, report.states, report.transitions, report.groups]).toStrictEqual(["held", 2 * GROUPS, 2 * GROUPS, { count: GROUPS, largest: 2 }]);
  }, 120_000);
  it("answers broken with the counterexample of the start that violates an invariant", () => {
    const report = v.checkMachine(many({ invariants: [c.invariant("not 250000", (s: any) => s.id.$ne(250_000))] }), { maxStates: 10_000_000 });
    expect(report.status).toBe("broken");
    expect(report.counterexample?.start).toStrictEqual({ id: 250_000, done: false });
  }, 120_000);
});
