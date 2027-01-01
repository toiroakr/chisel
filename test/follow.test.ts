import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { machine, specify } from "../src/plain.js";
import { checkConcurrency, checkRecovery, followRuns, replayMachine, simulateMachine } from "../src/verification.js";
import type { FollowSubject } from "../src/verification.js";
import { whyNotPassed, whyNotReached, whyViolated } from "../src/matchers.js";
import "../src/vitest.js";

// A deploy that runs each pending step and then commits it. The code does all of it in one call.
const State = c.object({ target: c.int().min(1).max(3), at: c.enum(["start", "ran", "committed"]), done: c.int().min(0).max(3) });
type State = c.Infer<typeof State>;
const deploy = (commits = 1) => specify(machine("deploy", {
  state: State,
  command: c.enum(["advance"]),
  initialFrom: { schema: c.object({ target: c.int().min(1).max(3) }), state: ({ target }) => ({ target, at: "start", done: 0 }) },
  update: state => ({ state: state.at === "ran" ? { ...state, at: "committed", done: state.done + commits } : state.done < state.target ? { ...state, at: "ran" } : state }),
}), {
  invariants: { neverPastTarget: state => state.done <= state.target },
  reaches: { "three steps": state => state.target === 3, "one step": state => state.target === 1 },
});
const place = (state: State) => state.at === "ran" ? `run ${state.done + 1}` : `commit ${state.done}`;
interface Seen { table: { rows: number }; note?: string | undefined }
type Subject = FollowSubject<State, string, Seen>;
const subject = (run: Subject["run"], rest: Partial<Subject> = {}): Subject => ({ run, place, shows: state => ({ table: { rows: state.done } }), ...rest });
const faithful: Subject["run"] = async ({ start }, reached) => {
  for (let step = 1; step <= start.target; step++) {
    reached(`run ${step}`, { table: { rows: step - 1 } });
    await Promise.resolve();
    reached(`commit ${step}`, { table: { rows: step }, note: undefined });
  }
};

describe("followRuns", () => {
  it("passes code that goes through the steps of the machine in one call, each different run once", async () => {
    const report = await followRuns(deploy(), subject(faithful));

    expect(report).toMatchObject({ status: "passed", runs: 3, failed: 0 });
    expect(report.reached?.map(goal => [goal.name, goal.status])).toStrictEqual([["three steps", "reached"], ["one step", "reached"]]);
    expect(report).toHavePassed();
    expect(report).toReachEveryGoal({ atLeast: 10 });
  });

  it("names each value shown otherwise, and keeps the run of the fewest steps first", async () => {
    const report = await followRuns(deploy(), subject(async ({ start }, reached) => {
      for (let step = 1; step <= start.target; step++) {
        reached(`run ${step}`, { table: { rows: step } });
        reached(`commit ${step}`, { table: { rows: step } });
      }
    }));

    expect(report).toMatchObject({ status: "failed", runs: 3, failed: 3 });
    expect(report.failure).toMatchObject({
      start: { target: 1 }, expected: ["run 1", "commit 1"], reached: ["run 1", "commit 1"],
      reason: "At run 1, table.rows is 1 where the machine has 0",
      differences: [{ place: "run 1", at: "table.rows", expected: 0, actual: 1 }],
    });
    expect(report.failures).toHaveLength(3);
    expect(whyNotPassed(report)).toMatch(/^3 failures, the first: At run 1, table\.rows is 1/);
    expect(whyNotPassed(report)).toMatch(/at run 1, table\.rows\n {4}expected:\n {6}0\n {4}actual:\n {6}1/);
  });

  it.each<[string, Subject["run"], string]>([
    ["leaves a step out", async ({ start }, reached) => { for (let step = 1; step <= start.target; step++) reached(`commit ${step}`, { table: { rows: step } }); }, "The code reached commit 1 where the machine reaches run 1"],
    ["stops early", async (_, reached) => { reached("run 1", { table: { rows: 0 } }); }, "The code ended after run 1 where the machine goes on to commit 1"],
    ["does nothing", async () => {}, "The code ended without a step where the machine goes on to run 1"],
    ["goes on too long", async (run, reached) => { await faithful(run, reached); reached("rollback", { table: { rows: 0 } }); }, "The code reached rollback after the machine's last step"],
    ["throws", async (_, reached) => { reached("run 1", { table: { rows: 0 } }); throw new Error("refused"); }, 'The code threw "refused" after run 1'],
  ])("says where code that %s parts from the machine", async (_, run, reason) => {
    expect((await followRuns(deploy(), subject(run))).failure?.reason).toBe(reason);
  });

  it("passes over a state the code cannot be seen in", async () => {
    const quiet = subject(async ({ start }, reached) => { for (let step = 1; step <= start.target; step++) reached(`commit ${step}`, { table: { rows: step } }); },
      { place: state => state.at === "ran" ? undefined : place(state) });
    expect(await followRuns(deploy(), quiet)).toMatchObject({ status: "passed" });
  });

  it("does not blame code that goes on past a run cut short", async () => {
    const report = await followRuns(deploy(), subject(faithful), { steps: 2 });
    expect(report).toMatchObject({ status: "undetermined", failed: 0, reason: "In 2 of 3 runs the code went on past the last step drawn: raise steps" });
    expect(() => expect(report).toHavePassed()).toThrow("raise steps");
  });

  it("compares nothing with a machine that breaks its own law", async () => {
    let ran = 0;
    const report = await followRuns(deploy(2), subject(async () => { ran++; }));
    expect([report.status, ran]).toStrictEqual(["undetermined", 0]);
    expect(whyNotPassed(report)).toMatch(/breaks a law of its own[\s\S]*neverPastTarget[\s\S]*counterexample:/);
  });

  it("follows the runs it is given", async () => {
    const simulated = simulateMachine(deploy(), { runs: 20, traces: 20, draw: "accepted" });
    expect(simulated).toFindNoViolation();
    expect(await followRuns(deploy(), subject(faithful), { traces: simulated.traces! })).toMatchObject({ status: "passed", runs: 3 });
    await expect(followRuns(deploy(), subject(faithful), { traces: [], runs: 3 })).rejects.toThrow("runs is not used with traces");
    expect(await followRuns(deploy(), subject(faithful), { traces: [] })).toMatchObject({ status: "undetermined" });
  });

  it("refuses a step reached after the run had ended", async () => {
    const stray = subject(async (run, reached) => { await faithful(run, reached); void Promise.resolve().then(() => Promise.resolve()).then(() => { try { reached("run 1"); } catch { /* the code's own */ } }); });
    await expect(followRuns(deploy(), stray)).rejects.toThrow('reached("run 1") was called after the run had ended');
  });

  it("does not let the code change the run it is compared with", async () => {
    const meddling = subject(async (run, reached) => { await faithful(run, reached); (run.start as { target: number }).target = 9; (run.steps as unknown[]).length = 0; });
    expect(await followRuns(deploy(), meddling)).toMatchObject({ status: "passed" });
  });
});

describe("the matchers of reports", () => {
  it("take no report they cannot read", () => {
    expect(() => expect(Promise.resolve()).toHavePassed()).toThrow("awaited");
    expect(() => expect({ status: "passed" }).toFindNoViolation()).toThrow("takes a simulateMachine report");
    expect(() => expect({ status: "passed", reached: [{ name: "a", status: "reached" }] }).toReachEveryGoal({ atLeast: 2 })).toThrow("atLeast counts runs");
  });
  it("say what broke a simulated machine and which goals are rare", () => {
    const broken = simulateMachine(deploy(2));
    expect(whyViolated(broken)).toMatch(/neverPastTarget.*Use seed=1 to reproduce[\s\S]*commands:/);
    expect(whyNotReached(simulateMachine(deploy(), { runs: 6 }), 6)).toMatch(/^2 of 2 goals were entered by fewer than 6 runs:\n- three steps: \d runs/);
    expect(whyNotReached({ status: "held" } as never)).toMatch(/lists no goal/);
  });
});

describe("toHavePassed on the other checks of real code", () => {
  const counter = c.machine("counter", { state: c.int().min(0).max(2), command: c.enum(["add"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(2), state.$plus(1), state) }) });
  it("prints the commands of a replay that failed", async () => {
    let at = 0;
    const report = await replayMachine(counter, { reset: state => { at = state; }, run: () => { at = at === 0 ? 1 : 5; }, read: () => at });
    expect(whyNotPassed(report)).toMatch(/^After add, add [\s\S]*from:\n {4}0\n {2}step 1, command:\n {4}"add"\n {2}step 2/);
  });
  it("prints where a rerun and an overlap went wrong", async () => {
    let at = { a: false, b: false };
    const recovery = await checkRecovery({ reset: state => { at = { ...state }; }, read: () => ({ ...at }),
      run: wrote => { if (at.a) return; at.a = true; wrote("a"); at.b = true; wrote("b"); } }, { start: { a: false, b: false } });
    expect(whyNotPassed(recovery)).toMatch(/^Interrupted after a, the rerun ends in/);
    const overlap = await checkConcurrency({ open: () => { let n = 0; return { read: () => n, run: async (_: string, step) => {
      const before = await step("read", () => n); await step("write", () => { n = before + 1; }); } }; } }, { operations: { add: "add" } });
    expect(whyNotPassed(overlap)).toMatch(/step 1: first, read/);
  });
});
