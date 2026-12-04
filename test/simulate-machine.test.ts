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
    expect(report.counterexample!.commands.slice(-3)).toStrictEqual(["inc", "inc", "inc"]);
    expect(report.counterexample!.commands).toHaveLength(report.counterexample!.steps.length);
    expect(report.counterexample!.steps.at(-1)).toMatchObject({ command: "inc", before: 2, after: 3 });
    expect(report.reproduce).toBe("Use seed=1 to reproduce");
    expect(report.seed).toBe(1);
  });

  it("gives the same trace for the same seed and another for another seed", () => {
    const first = v.simulateMachine(specify(6), { seed: 7, runs: 200, steps: 20 });
    const again = v.simulateMachine(specify(6), { seed: 7, runs: 200, steps: 20 });
    expect(first.status).toBe("broken");
    expect(again).toStrictEqual(first);
    const other = v.simulateMachine(specify(6), { seed: 8, runs: 200, steps: 20 });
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
});
