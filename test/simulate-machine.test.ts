import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const counter = c.machine("big counter", {
  state: c.int().min(0).max(1_000_000), command: c.enum(["inc", "reset"] as const), initial: [0],
  update: (state, command) => ({ state: c.choose(command.$eq("inc"), state.$plus(1), 0) }),
});
const below = (limit: number) => c.invariant<number>(`below ${limit}`, state => state.$lt(limit));
const specify = (limit: number) => v.specifyMachine(counter, { invariants: [below(limit)] });

describe("simulateMachine", () => {
  it("finds a violation three commands deep with a known seed and prints how to reproduce it", () => {
    const report = v.simulateMachine(specify(3), { seed: 1, runs: 50, steps: 10 });
    expect(report.status).toBe("broken");
    expect(report.reason).toBe("Invariant below 3 failed");
    expect(report.counterexample!.start).toBe(0);
    expect(report.counterexample!.commands).toStrictEqual(["inc", "inc", "inc"]);
    expect(report.counterexample!.commands).toHaveLength(report.counterexample!.steps.length);
    expect(report.counterexample!.steps.at(-1)).toMatchObject({ command: "inc", before: 2, after: 3 });
    expect(report.reproduce).toBe("Use seed=1 to reproduce");
    expect(report.seed).toBe(1);
  });

  it("gives the same trace for the same seed and another for another seed", () => {
    const first = v.simulateMachine(specify(6), { seed: 7, runs: 200, steps: 20, shrink: false });
    const again = v.simulateMachine(specify(6), { seed: 7, runs: 200, steps: 20, shrink: false });
    expect(first.status).toBe("broken");
    expect(again).toStrictEqual(first);
    const other = v.simulateMachine(specify(6), { seed: 8, runs: 200, steps: 20, shrink: false });
    expect(other.status).toBe("broken");
    expect(other.counterexample!.steps).not.toStrictEqual(first.counterexample!.steps);
  });

  it("answers undetermined, never held, when no sampled run violates an invariant", () => {
    const report = v.simulateMachine(specify(2_000_000), { seed: 3, runs: 20, steps: 10 });
    expect(report).toMatchObject({ status: "undetermined", runs: 20, steps: 200, seed: 3,
      reason: "sampled 20 runs, no violation", reproduce: "Use seed=3 to reproduce" });
    expect(report.counterexample).toBeUndefined();
  });

  it("reports a starting state that already breaks an invariant", () => {
    expect(v.simulateMachine(specify(0))).toMatchObject({ status: "broken", runs: 0, reason: "Initial state violates below 0" });
  });

  it("refuses a seed or limit it cannot honour", () => {
    expect(() => v.simulateMachine(specify(3), { seed: -1 })).toThrow("seed must be an integer from 0 to 4294967295");
    expect(() => v.simulateMachine(specify(3), { seed: 1.5 })).toThrow("seed must be an integer");
    expect(() => v.simulateMachine(specify(3), { runs: 0 })).toThrow("runs must be a positive safe integer");
    expect(() => v.simulateMachine(specify(3), { faultRate: 2 })).toThrow("faultRate must be from 0 to 1");
  });

  it("fails effects and kills the process at random only when asked", () => {
    const state = c.object({ reserved: c.boolean(), charged: c.boolean() });
    type S = c.Infer<typeof state>;
    const none: S = { reserved: false, charged: false };
    const checkout = c.machine("checkout", {
      state, command: c.enum(["checkout"] as const), initial: [none],
      update: current => ({ effects: [
        c.effect<S>("reserve", { reserved: true, charged: current.charged }, { failure: current }),
        c.effect<S>("charge", { reserved: true, charged: true }, { failure: current }),
      ] }),
    });
    const leak = c.invariant<S>("no unpaid reservation", s => s.reserved.$eq(false).$or(s.charged.$eq(true)));
    const safe = v.simulateMachine(v.specifyMachine(checkout, { invariants: [leak] }), { seed: 1, runs: 100, steps: 3, faultRate: 0 });
    expect(safe.status).toBe("undetermined");
    const crashing = v.simulateMachine(v.specifyMachine(checkout, { invariants: [leak], crashes: true }), { seed: 1, runs: 100, steps: 3 });
    expect(crashing.status).toBe("broken");
    expect(crashing.reason).toContain("died after effect 1 (reserve)");
  });

  describe("shrinking", () => {
    it("cuts a walk of 50 down to the three commands the violation needs, and says from what length", () => {
      const walked = v.simulateMachine(specify(3), { seed: 1, runs: 50, steps: 50, shrink: false });
      expect(walked.counterexample!.commands.length).toBeGreaterThan(3);
      expect(walked.shrunk).toBeUndefined();
      const report = v.simulateMachine(specify(3), { seed: 1, runs: 50, steps: 50 });
      expect(report.counterexample!.commands).toStrictEqual(["inc", "inc", "inc"]);
      expect(report.counterexample!.steps.map(step => [step.before, step.after])).toStrictEqual([[0, 1], [1, 2], [2, 3]]);
      expect(report.shrunk).toStrictEqual({ from: walked.counterexample!.commands.length, to: 3 });
      expect(report.reason).toBe(walked.reason);
    });

    it("never changes which invariant fails", () => {
      const both = v.specifyMachine(counter, { invariants: [below(4), c.invariant<number>("not 2", state => state.$ne(2))] });
      for (let seed = 1; seed <= 20; seed++) {
        const walked = v.simulateMachine(both, { seed, runs: 50, steps: 30, shrink: false });
        const report = v.simulateMachine(both, { seed, runs: 50, steps: 30 });
        expect(report.reason).toBe(walked.reason);
        expect(report.counterexample!.reason).toBe(walked.reason);
        expect(report.counterexample!.commands.length).toBeLessThanOrEqual(walked.counterexample!.commands.length);
      }
    });

    it("keeps a trace that is already as short as it can be and does not say it was shrunk", () => {
      const report = v.simulateMachine(specify(1), { seed: 1, runs: 50, steps: 10 });
      expect(report.counterexample!.commands).toStrictEqual(["inc"]);
      expect(report.shrunk).toBeUndefined();
    });

    it("keeps the faults a violation turns on, so the shrunk trace is a run the machine can take", () => {
      const state = c.object({ reserved: c.boolean(), charged: c.boolean() });
      type S = c.Infer<typeof state>;
      const none: S = { reserved: false, charged: false };
      const checkout = c.machine("checkout", {
        state, command: c.enum(["checkout"] as const), initial: [none],
        update: current => ({ effects: [
          c.effect<S>("reserve", { reserved: true, charged: current.charged }, { failure: current }),
          c.effect<S>("charge", { reserved: true, charged: true }, { failure: current }),
        ] }),
      });
      const leak = c.invariant<S>("no unpaid reservation", s => s.reserved.$eq(false).$or(s.charged.$eq(true)));
      const specification = v.specifyMachine(checkout, { invariants: [leak], crashes: true });
      const options = { runs: 100, steps: 12, faultRate: 0.05 };
      // A seed whose walk dies only after some commands that finished, so there is something to drop.
      const seed = Array.from({ length: 50 }, (_, index) => index + 1).find(next =>
        v.simulateMachine(specification, { ...options, seed: next, shrink: false }).counterexample!.commands.length > 1)!;
      expect(seed).toBeDefined();
      const report = v.simulateMachine(specification, { ...options, seed });
      expect(report.status).toBe("broken");
      expect(report.counterexample!.commands).toStrictEqual(["checkout"]);
      expect(report.counterexample!.steps.at(-1)).toMatchObject({ died: { after: 1 } });
      expect(report.reason).toContain("died after effect 1 (reserve)");
    });

    it("says the search stopped at the replay limit when it did", () => {
      const report = v.simulateMachine(specify(3), { seed: 1, runs: 50, steps: 50, shrinkLimit: 1 });
      expect(report.shrunk).toMatchObject({ exhausted: true });
      expect(report.shrunk!.to).toBeGreaterThan(3);
      expect(() => v.simulateMachine(specify(3), { shrinkLimit: 0 })).toThrow("shrinkLimit must be a positive safe integer");
    });

    it("does not shrink what checkMachine found, which is already the shortest", () => {
      const report = v.checkMachine(specify(3));
      expect(report.status).toBe("broken");
      expect(report).not.toHaveProperty("shrunk");
      expect(report.counterexample!.commands).toStrictEqual(["inc", "inc", "inc"]);
    });
  });

  describe("goals and stuck states", () => {
    // Climbs to 5 and stays there: from 5, neither command changes the state.
    const climber = c.machine("climber", {
      state: c.int().min(0).max(1_000_000), command: c.enum(["inc", "reset"] as const), initial: [0],
      update: (state, command) => ({ state: c.choose(state.$gte(5), state, c.choose(command.$eq("inc"), state.$plus(1), 0)) }),
    });
    const at = (value: number) => v.reach<number>(`at ${value}`, state => state.$eq(value));
    const options = { seed: 1, runs: 50, steps: 20 };

    it("reports a goal a walk entered as reached, with the commands of that walk, and never as unreached", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(3), at(999_999)] }), options);
      expect(report.status).toBe("undetermined");
      expect(report.reached).toMatchObject([
        { name: "at 3", status: "reached", trace: { start: 0, reason: "Reached at 3" } },
        { name: "at 999999", status: "undetermined" },
      ]);
      const trace = report.reached![0]!.trace!;
      expect(trace.steps.at(-1)).toMatchObject({ after: 3 });
      expect(trace.commands).toHaveLength(trace.steps.length);
      expect(report.reached![1]).not.toHaveProperty("trace");
    });

    it("collects the trace of every run that entered a goal, one per run, with collect: reached", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(3), at(999_999)] }), { ...options, collect: "reached" });
      const [three, never] = report.reached!;
      expect(three!.traces!.length).toBe(three!.observedIn);
      expect(three!.traces!.length).toBeGreaterThan(1);
      expect(three!.traces!.every(trace => trace.reason === "Reached at 3" && trace.steps.at(-1)?.after === 3)).toBe(true);
      expect(never).toMatchObject({ status: "undetermined", traces: [] });
    });

    it("counts each drawn start as a run that entered a goal when the command schema has nothing to draw", () => {
      const start = c.object({ n: c.int().min(0).max(0) });
      const idle = c.machine("idle", { state: start, command: c.int().min(1).max(0), initialFrom: { schema: start }, update: state => ({ state }) });
      const report = v.simulateMachine(v.specifyMachine(idle, { reaches: [v.reach<{ n: number }>("at zero", state => state.n.$eq(0))] }), { runs: 5, collect: "reached" });
      expect(report.reached![0]).toMatchObject({ status: "reached", observedIn: 5 });
      expect(report.reached![0]!.traces).toHaveLength(5);
    });

    it("has no traces unless asked for them", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(3)] }), options);
      expect(report.reached![0]).not.toHaveProperty("traces");
    });

    it("takes a string as the seed, the same string drawing the same runs and another string other runs", () => {
      const specification = v.specifyMachine(climber, { reaches: [at(3)] });
      const draw = (seed: string) => v.simulateMachine(specification, { ...options, seed, collect: "reached" }).reached![0]!.traces!.map(trace => trace.commands.join(","));
      expect(draw("model-a")).toStrictEqual(draw("model-a"));
      expect(draw("model-a")).not.toStrictEqual(draw("model-b"));
      expect(v.simulateMachine(specification, { ...options, seed: "model-a" }).reproduce).toContain('seed="model-a"');
    });

    it("reads a goal an initial state holds as reached with no commands", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(0)] }), options);
      expect(report.reached).toMatchObject([{ name: "at 0", status: "reached", trace: { start: 0, commands: [], steps: [] } }]);
    });

    it("counts the runs that entered each goal, so a goal every run starts in is seen in all of them and an unreachable one in none", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(0), at(5), at(999_999)] }), options);
      const [start, far, never] = report.reached!;
      expect(start!.observedIn).toBe(options.runs);
      expect(far!.observedIn).toBeGreaterThan(0);
      expect(far!.observedIn).toBeLessThan(options.runs);
      expect(never!.observedIn).toBe(0);
    });

    it("counts a run once however many of its states hold the goal", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(5), v.reach<number>("five or more", state => state.$gte(5))] }), options);
      const [exactly, orMore] = report.reached!;
      expect(exactly!.observedIn).toBeGreaterThan(0);
      expect(orMore!.observedIn).toBe(exactly!.observedIn);
    });

    it("reaches a goal in the very state that breaks an invariant", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(3)], invariants: [c.invariant<number>("below 3", state => state.$lt(3))] }), options);
      expect(report.status).toBe("broken");
      expect(report.reached).toMatchObject([{ name: "at 3", status: "reached" }]);
    });

    it("keeps the goals a violation ended the walk after", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { reaches: [at(1)], invariants: [c.invariant<number>("below 3", state => state.$lt(3))] }), options);
      expect(report.status).toBe("broken");
      expect(report.reached).toMatchObject([{ name: "at 1", status: "reached" }]);
    });

    it("reports a walk into a state that is not terminal and that no command changes as broken, with the trace", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { terminal: state => state.$eq(9) }), options);
      expect(report.status).toBe("broken");
      expect(report.reason).toBe("Stuck in a state that is not terminal: no command changes it");
      expect(report.counterexample).toMatchObject({ start: 0, commands: ["inc", "inc", "inc", "inc", "inc"], reason: report.reason });
      expect(report.counterexample!.steps.at(-1)).toMatchObject({ before: 4, after: 5 });
      expect(report).not.toHaveProperty("reached");
    });

    it("does not call a terminal state stuck, nor a state a command still changes", () => {
      const rested = v.simulateMachine(v.specifyMachine(climber, { terminal: state => state.$eq(5) }), options);
      expect(rested).toMatchObject({ status: "undetermined", reason: "sampled 50 runs, no violation" });
    });

    it("reports an initial state that is stuck, with no commands", () => {
      const idle = c.machine("idle", { state: c.int().min(0).max(1), command: c.enum(["noop"] as const), initial: [0], update: state => ({ state }) });
      expect(v.simulateMachine(v.specifyMachine(idle, { terminal: state => state.$eq(1) }), options).counterexample).toMatchObject({ start: 0, commands: [] });
    });

    it("claims no stuck state when the commands cannot all be enumerated", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, { terminal: state => state.$eq(9) }), { ...options, domainLimit: 1 });
      expect(report.status).toBe("undetermined");
      expect(report.reason).toContain("not enumerated in full");
    });

    it("shrinks a stuck trace to the five commands it takes", () => {
      const specification = v.specifyMachine(climber, { terminal: state => state.$eq(9) });
      const long = v.simulateMachine(specification, { seed: 4, runs: 50, steps: 50 });
      expect(long.counterexample!.commands).toStrictEqual(["inc", "inc", "inc", "inc", "inc"]);
      expect(long.shrunk).toMatchObject({ to: 5 });
      expect(long.shrunk).toStrictEqual({ from: 38, to: 5 });
    });

    it("answers exactly as before for a machine with neither", () => {
      const report = v.simulateMachine(v.specifyMachine(climber, {}), options);
      expect(report).toStrictEqual({ status: "undetermined", runs: 50, steps: 1000, seed: 1, reproduce: "Use seed=1 to reproduce", reason: "sampled 50 runs, no violation" });
    });
  });
});

describe("simulateMachine on a transition that chooses among many leaves", () => {
  // Each leaf is chosen by the same guards, which the compiled transition asks once per scope instead of once per leaf (`machine-fast.ts`).
  const Slots = c.object({ a: c.int().min(0).max(9), b: c.int().min(0).max(9), c: c.int().min(0).max(9), mode: c.enum(["x", "y", "z"] as const) });
  const stepper = c.machine("leaf stepper", {
    state: Slots, command: c.enum(["up", "down", "mode"] as const), initial: [{ a: 0, b: 0, c: 0, mode: "x" as const }],
    update: (state: any, command: any) => {
      const up = command.$eq("up").$and(state.a.$lt(9)), down = command.$eq("down").$and(state.a.$gt(0)), turn = command.$eq("mode");
      const leaf = (raise: any, lower: any, keep: any, turned: any) => c.choose<unknown>(up, raise, c.choose<unknown>(down, lower, c.choose<unknown>(turn, turned, keep)));
      return { state: {
        a: leaf(state.a.$plus(1), state.a.$minus(1), state.a, state.a),
        b: leaf(state.b.$plus(0), state.b, state.b, state.b),
        c: leaf(state.c, state.c, state.c, c.choose<number>(state.mode.$eq("z"), state.c.$plus(1), state.c)),
        mode: leaf(state.mode, state.mode, state.mode, c.choose<string>(state.mode.$eq("x"), "y", c.choose<string>(state.mode.$eq("y"), "z", "x"))),
      } as never };
    },
  });
  const specify = (limit: number) => v.specifyMachine(stepper, { invariants: [v.invariant("a below limit", (state: any) => state.a.$lt(limit))] });
  it("finds the counterexample it always found for a seed", () => {
    const report = v.simulateMachine(specify(4), { seed: 3, runs: 100, steps: 12 });
    expect(report.status).toBe("broken");
    expect(report.reason).toBe("Invariant a below limit failed");
    expect(report.counterexample!.start).toStrictEqual({ a: 0, b: 0, c: 0, mode: "x" });
    expect(report.counterexample!.commands).toStrictEqual(["up", "up", "up", "up"]);
    expect(report.counterexample!.steps.at(-1)).toMatchObject({ command: "up", before: { a: 3 }, after: { a: 4 } });
    expect(v.simulateMachine(specify(4), { seed: 3, runs: 100, steps: 12 })).toStrictEqual(report);
  });
  it("walks the same runs for a seed when nothing breaks", () => {
    const first = v.simulateMachine(specify(10), { seed: 5, runs: 50, steps: 12 });
    expect(first).toMatchObject({ status: "undetermined", runs: 50, steps: 600 });
    expect(v.simulateMachine(specify(10), { seed: 5, runs: 50, steps: 12 })).toStrictEqual(first);
  });
});
