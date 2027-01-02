import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

const Command = c.enum(["inc", "reset"] as const);

// Climbs to 5 and stays there: from 5, neither command changes the state.
const climber = c.machine("climber", { state: c.int().min(0).max(5), command: Command, initial: [0],
  update: (state, command) => ({ state: c.choose(state.$gte(5), state, c.choose(command.$eq("inc"), state.$plus(1), 0)) }) });
const at = (value: number) => v.reach<number>(`at ${value}`, state => state.$eq(value));
// The last state of a trace as TLC prints it: `state` is the formatted state, which for an int is its digits.
const states = (trace: readonly { readonly state: string }[] | undefined) => (trace ?? []).map(step => Number(step.state));

describe("reaches under the TLA+ engine", () => {
  it("reports a goal reached with the same path of states as the chisel engine", async () => {
    const specification = v.specifyMachine(climber, { reaches: [at(3)] });
    const native = v.checkMachine(specification).reached![0]!;
    const report = await v.checkMachineTla(specification);
    expect(report.status).toBe("held");
    expect(report.reached).toMatchObject([{ name: "at 3", status: "reached" }]);
    expect(native.trace!.steps.map(step => step.after)).toStrictEqual([1, 2, 3]);
    expect(states(report.reached![0]!.trace)).toStrictEqual([0, 1, 2, 3]);
  });
  it("reports a goal no state holds as unreached, once every state was explored", async () => {
    const report = await v.checkMachineTla(v.specifyMachine(climber, { reaches: [at(3), v.reach<number>("below zero", state => state.$lt(0))] }));
    expect(report.reached).toMatchObject([{ name: "at 3", status: "reached" }, { name: "below zero", status: "unreached" }]);
  });
  it("keeps the notes of a goal", async () => {
    const report = await v.checkMachineTla(v.specifyMachine(climber, { reaches: [v.reach<number>("at 3", state => state.$eq(3), { authority: "ticket 7" })] }));
    expect(report.reached![0]).toMatchObject({ name: "at 3", status: "reached", authority: "ticket 7" });
  });
  it("still finds a goal when an invariant is broken elsewhere", async () => {
    const report = await v.checkMachineTla(v.specifyMachine(climber, { reaches: [at(2)], invariants: [c.invariant<number>("below 4", state => state.$lt(4))] }));
    expect(report).toMatchObject({ status: "broken", reason: "below 4", reached: [{ name: "at 2", status: "reached" }] });
  });
  it("answers undetermined, not unreached, when the translation cannot be read", async () => {
    const big = c.machine("big", { state: c.int().min(0).max(1_000_000), command: Command, initial: [0], update: state => ({ state: c.arithmetic("add", state, 1) }) });
    const report = await v.checkMachineTla(v.specifyMachine(big, { reaches: [at(3)] }), { domainLimit: 10 });
    expect(report).toMatchObject({ status: "undetermined", reason: expect.stringContaining("domainLimit (10)"), reached: [{ name: "at 3", status: "undetermined" }] });
  });
  it("is undetermined, not unreached, when a command's effects may meet the goal between them", async () => {
    const Deploy = c.enum(["deploy"] as const);
    const machine = c.machine("deploy", { state: c.int().min(0).max(2), command: Deploy, initial: [0],
      update: () => ({ effects: [c.effect("first", 1, { failure: 0 }), c.effect("second", 2, { failure: 1 })] }) as never });
    const report = await v.checkMachineTla(v.specifyMachine(machine, { reaches: [at(1)] }));
    expect(report.reached![0]!.status).not.toBe("unreached");
  });
  it("rules out only the goals that no hidden intermediate write could meet", async () => {
    const deploy = c.machine("deploy", {
      state: c.int().min(0).max(3), command: c.enum(["go"] as const), initial: [0],
      update: () => ({ effects: [c.effect<number>("first", 1), c.effect<number>("second", 2, { failure: 0 })] }),
    });
    const reaches = [at(1), at(2), at(3)];
    const spec = v.specifyMachine(deploy, { reaches });
    const report = await v.checkMachineTla(spec);
    expect(report.reached).toMatchObject([{ status: "undetermined" }, { status: "reached" }, { status: "unreached" }]);
    const sampled = await v.checkMachineTla(spec, { validationLimit: 1 });
    expect(sampled.reached?.[2]?.status).toBe("undetermined");
    // With crashes, dying after the first write makes 1 directly observable.
    const crashing = await v.checkMachineTla(v.specifyMachine(deploy, { reaches, crashes: true }));
    expect(crashing.reached).toMatchObject([{ status: "reached" }, { status: "reached" }, { status: "unreached" }]);
    expect(states(crashing.reached![0]!.trace)).toStrictEqual([0, 1]);
  });
  it.each([true, false])("keeps a replayable witness even if a later state omits the field (initial flag %s)", async flag => {
    const state = c.object({ first: c.boolean(), flag: c.boolean().optional() });
    type State = c.Infer<typeof state>;
    const machine = c.machine("flag", {
      state, command: c.enum(["go"] as const), initial: [{ first: !flag, flag }],
      update: s => ({ state: c.choose<State>(s.first.$eq(true), { first: false, flag: true }, { first: false }) }),
    });
    const goal = v.reach<State>("set", s => s.flag.$eq(true));
    const report = await v.checkMachineTla(v.specifyMachine(machine, { reaches: [goal] }));
    expect(report.validation?.unread).toMatchObject([{ operator: "Goal0" }]);
    expect(report.reached?.[0]?.status).toBe("reached");
    expect(report.reached?.[0]?.trace).toHaveLength(flag ? 1 : 2);
  });

  it("answers as before for a machine with neither declaration", async () => {
    const report = await v.checkMachineTla(v.specifyMachine(climber, {}));
    expect(report.status).toBe("held");
    expect("reached" in report).toBe(false);
    expect(report.module!.goals).toBeUndefined();
  });
});

const Order = c.variants("type", { submit: c.object({}), cancel: c.object({}) });
const Phase = c.enum(["draft", "approved", "closed"] as const);
const order = (cancelApproved: boolean) => v.specifyMachine(
  c.machine("order", { state: c.object({ phase: Phase }), command: Order, initial: [{ phase: "draft" }],
    update: (state, command) => c.matchValue(Order, command, {
      submit: () => ({ state: { phase: c.choose(state.phase.$eq("draft"), "approved" as const, state.phase) }, commands: [] }),
      cancel: () => ({ state: { phase: c.choose(cancelApproved ? state.phase.$ne("closed") : state.phase.$eq("draft"), "closed" as const, state.phase) }, commands: [] }),
    }) as never }),
  { terminal: state => state.phase.$eq("closed") });

describe("terminal under the TLA+ engine", () => {
  it("reports a non-terminal state no command changes as broken, with the path to it", async () => {
    const native = v.checkMachine(order(false));
    const report = await v.checkMachineTla(order(false));
    expect(native.status).toBe("broken");
    expect(report).toMatchObject({ status: "broken", reason: "Stuck in a state that is not terminal: no command changes it" });
    expect(report.trace!.map(step => step.state)).toHaveLength(native.counterexample!.steps.length + 1);
    expect(report.trace!.at(-1)!.state).toContain("approved");
  });
  it("holds once the stuck state has a way out", async () => {
    expect(await v.checkMachineTla(order(true))).toMatchObject({ status: "held" });
  });
  it("reports a stuck initial state", async () => {
    const idle = v.specifyMachine(c.machine("idle", { state: c.int().min(0).max(1), command: c.enum(["noop"] as const), initial: [0], update: state => ({ state }) }),
      { terminal: state => state.$eq(1) });
    const report = await v.checkMachineTla(idle);
    expect(report.status).toBe("broken");
    expect(report.trace).toHaveLength(1);
  });
  it("is undetermined, never held, where a command emits commands", async () => {
    const Emit = c.variants("type", { go: c.object({}), noop: c.object({}) });
    const machine = c.machine("emitting", { state: c.int().min(0).max(1), command: Emit, initial: [0],
      update: (state, command) => c.matchValue(Emit, command, {
        go: () => ({ state, commands: [{ type: "noop" as const }] }),
        noop: () => ({ state: c.choose(state.$eq(0), 1, 1), commands: [] }),
      }) as never });
    const report = await v.checkMachineTla(v.specifyMachine(machine, { terminal: state => state.$eq(1) }));
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("emits");
  });
  it("is undetermined for a machine with effects", async () => {
    const Deploy = c.enum(["deploy"] as const);
    const machine = c.machine("deploy", { state: c.int().min(0).max(1), command: Deploy, initial: [0],
      update: () => ({ effects: [c.effect("write", 1, { failure: 0 })] }) as never });
    expect((await v.checkMachineTla(v.specifyMachine(machine, { terminal: state => state.$eq(1) }))).status).toBe("undetermined");
  });
});

describe("model-check --engine tla with goals", () => {
  it("prints the goals and the stuck state instead of refusing", async () => {
    const file = resolve("test/fixtures/tla-goals.spec.ts");
    const json = await runCommand(cli, ["model-check", file, "--engine", "tla", "--json"], { captureLogs: true });
    expect(json.exitCode).toBe(1);
    const stdout = json.logs.entries.filter(entry => entry.stream === "stdout").map(entry => entry.message).join("\n");
    expect(JSON.parse(stdout)).toMatchObject([{ name: "climber", status: "broken",
      reason: "Stuck in a state that is not terminal: no command changes it", reached: [{ name: "three", status: "reached" }, { name: "negative", status: "unreached" }] }]);
    const text = await runCommand(cli, ["model-check", file, "--engine", "tla"], { captureLogs: true });
    expect(text.logs.entries.map((entry: { message: string }) => entry.message).join("\n")).toMatch(/reach three: reached \[/);
  });
});

describe("what the translation refuses", () => {
  it("leaves a goal it cannot translate undetermined and still checks the invariants", async () => {
    const State = c.object({ name: c.enum(["a", "b"] as const), n: c.int().min(0).max(2) });
    const machine = c.machine("refusing", { state: State, command: Command, initial: [{ name: "a", n: 0 }],
      update: state => ({ state: { name: state.name, n: c.choose(state.n.$lt(2), state.n.$plus(1), state.n) } }) });
    const report = await v.checkMachineTla(v.specifyMachine(machine, {
      invariants: [c.invariant<c.Infer<typeof State>>("n small", state => state.n.$lt(2))],
      reaches: [v.reach<c.Infer<typeof State>>("a name", state => (state.name as never as { $startsWith(x: string): never }).$startsWith("a")), v.reach<c.Infer<typeof State>>("at 1", state => state.n.$eq(1))] }));
    expect(report).toMatchObject({ status: "broken", reason: "n small", reached: [{ name: "a name", status: "undetermined", reason: "TLA+ translation does not read startsWith: strings are no sequences there" }, { name: "at 1", status: "reached" }] });
  });
});
