import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const State = c.object({ n: c.int().min(0).max(3) });
type S = c.Infer<typeof State>;
const counter = c.machine("counter", {
  state: State, command: c.enum(["up"]), initial: [{ n: 0 }],
  update: state => ({ state: { n: c.choose(state.n.$lt(3), state.n.$plus(1), state.n) } }),
});
const below = (limit: number) => v.specifyMachine(counter, { invariants: [c.invariant<S>(`below ${limit}`, state => state.n.$lt(limit))] });

describe("a report read after its status", () => {
  it("holds the counterexample of a broken check with no second check", () => {
    const report = v.checkMachine(below(2));
    // @ts-expect-error the report is not known to be broken yet
    const unread = () => report.counterexample.commands;
    expect(unread).toBeTypeOf("function");
    if (report.status !== "broken") throw new Error(`expected a broken report, not ${report.status}`);
    expect(report.counterexample.commands).toStrictEqual(["up", "up"]);
    expect(report.counterexample.reason).toBe("Invariant below 2 failed");
  });

  it("still reads the counterexample as a field that may be absent, whatever the status", () => {
    const held = v.checkMachine(below(4));
    expect(held.status).toBe("held");
    expect(held.counterexample?.commands).toBeUndefined();
    const wide: v.MachineReport<unknown, unknown> = held;
    const shaped: { readonly status: "held" | "broken" | "undetermined"; readonly counterexample?: v.MachineTrace<S, "up"> } = held;
    const { status, counterexample } = v.checkMachine(below(1));
    expect([wide.status, shaped.status, status === "broken" ? counterexample.commands.length : -1]).toStrictEqual(["held", "held", 1]);
  });

  it("holds the failure of a failed replay", async () => {
    const stuck = { reset: (_state: S) => {}, run: async (_command: "up") => {}, read: (): S => ({ n: 0 }) };
    const report = await v.replayMachine(counter, stuck, { faults: false });
    // @ts-expect-error the report is not known to have failed yet
    const unread = () => report.failure.reason;
    expect(unread).toBeTypeOf("function");
    if (report.status !== "failed") throw new Error(`expected a failed report, not ${report.status}`);
    expect(report.failure.reason).toBe('After up the machine reaches {"n":1} but the subject reads {"n":0}');
    expect(report.failure.steps).toHaveLength(1);
  });

  it("holds the counterexample of a broken simulation", () => {
    const report = v.simulateMachine(below(2), { seed: 1, runs: 5, steps: 5 });
    if (report.status !== "broken") throw new Error(`expected a broken report, not ${report.status}`);
    expect(report.counterexample.reason).toBe("Invariant below 2 failed");
  });

  it("types the other reports the same way, and keeps a record to extend", () => {
    const interleaved = (report: v.InterleavingReport<S, "up">) => report.status === "broken" ? report.counterexample.reason : report.reason;
    const refined = (report: v.RefinementReport<S, "up", S>) => report.status === "broken" ? `${report.failure}: ${report.counterexample?.reason ?? report.reason}` : report.reason;
    const explored = (report: c.ExploreReport) => report.status === "broken" ? report.counterexample.reason : report.reason;
    const checked = <State, Command>(report: v.MachineReport<State, Command>) => report.status === "broken" ? report.counterexample.reason : report.reason;
    interface Timed extends v.MachineReportFields<S, "up"> { readonly took: number }
    const timed: Timed = { ...v.checkMachine(below(4)), took: 1 };
    expect([interleaved, refined, explored].map(read => typeof read)).toStrictEqual(["function", "function", "function"]);
    expect(checked(v.checkMachine(below(2)))).toBe("Invariant below 2 failed");
    expect(timed.status).toBe("held");
  });
});
