import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

const Command = c.variants("type", { submit: c.object({}), cancel: c.object({}) });
const Phase = c.enum(["draft", "approved", "closed"] as const);

// `cancel` closes a draft, and an approved order too only where `cancelApproved`.
const order = (options: { readonly cancelApproved?: boolean; readonly terminal?: boolean } = {}) => v.specifyMachine(
  c.machine("order", { state: c.object({ phase: Phase }), command: Command, initial: [{ phase: "draft" }],
    update: (state, command) => c.matchValue(Command, command, {
      submit: () => ({ state: { phase: c.choose(state.phase.$eq("draft"), "approved" as const, state.phase) }, commands: [] }),
      cancel: () => ({ state: { phase: c.choose(options.cancelApproved ? state.phase.$ne("closed") : state.phase.$eq("draft"), "closed" as const, state.phase) }, commands: [] }),
    }) as never }),
  options.terminal === false ? {} : { terminal: state => state.phase.$eq("closed") });

describe("stuck states", () => {
  it("reports a non-terminal state no command changes, with the shortest commands to it", () => {
    const report = v.checkMachine(order());
    expect(report.status).toBe("broken");
    expect(report.counterexample).toMatchObject({ start: { phase: "draft" }, commands: [{ type: "submit" }],
      steps: [{ after: { phase: "approved" } }], reason: "Stuck in a state that is not terminal: no command changes it" });
  });
  it("holds once the stuck state has a way out", () => {
    expect(v.checkMachine(order({ cancelApproved: true })).status).toBe("held");
  });
  it("answers as before without terminal", () => {
    const report = v.checkMachine(order({ terminal: false }));
    expect(report.status).toBe("held");
    expect("counterexample" in report).toBe(false);
  });
  it("does not call a terminal state stuck", () => {
    const report = v.checkMachine(order({ cancelApproved: true }));
    expect(report).toMatchObject({ status: "held", states: 3 });
  });
  it("reports an initial state that is stuck with no commands", () => {
    const stuck = v.specifyMachine(
      c.machine("idle", { state: c.int().min(0).max(1), command: c.enum(["noop"] as const), initial: [0], update: state => ({ state }) }),
      { terminal: state => state.$eq(1) });
    expect(v.checkMachine(stuck).counterexample).toMatchObject({ start: 0, commands: [] });
  });
  it("is undetermined, never held, when the commands cannot all be enumerated", () => {
    const report = v.checkMachine(order({ cancelApproved: true }), { domainLimit: 1 });
    expect(report.status).toBe("undetermined");
  });
  it("finds a stuck state within maxDepth", () => {
    expect(v.checkMachine(order(), { maxDepth: 1 }).counterexample?.commands).toHaveLength(1);
  });
  it("does not count a failed effect as a way out", () => {
    const Deploy = c.variants("type", { deploy: c.object({}) });
    const machine = c.machine("deploy", { state: c.object({ done: c.boolean() }), command: Deploy, initial: [{ done: false }],
      update: (_state, command) => c.matchValue<typeof Deploy, never>(Deploy, command, {
        deploy: () => ({ effects: [c.effect("write", { done: true }, { failure: { done: false } })] }),
      } as never) });
    expect(v.checkMachine(v.specifyMachine(machine, { terminal: state => state.done.$eq(true) })).status).toBe("held");
    // The write succeeds in the run where nothing fails, so the state changes.
    const stuck = c.machine("stuck", { state: c.object({ done: c.boolean() }), command: Deploy, initial: [{ done: false }],
      update: (state, command) => c.matchValue<typeof Deploy, never>(Deploy, command, {
        deploy: () => ({ effects: [c.effect("write", { done: state.done }, { failure: { done: true } })] }),
      } as never) });
    expect(v.checkMachine(v.specifyMachine(stuck, { terminal: state => state.done.$eq(true) })).counterexample?.reason).toContain("Stuck");
  });
  it("is read by the TLA+ engine and sampled by simulation", async () => {
    expect(await v.checkMachineTla(order())).toMatchObject({ status: "broken", reason: "Stuck in a state that is not terminal: no command changes it" });
    expect(v.simulateMachine(order(), { seed: 1, runs: 20, steps: 5 })).toMatchObject({ status: "broken", reason: "Stuck in a state that is not terminal: no command changes it" });
  });
});

describe("model-check stuck states", () => {
  const file = resolve(import.meta.dirname, "fixtures/stuck.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, ...argv], { captureLogs: true });
  const printed = (result: Awaited<ReturnType<typeof run>>) => result.logs.entries.map(entry => String(entry.message)).join("\n");
  it("prints the stuck state's trace and fails", async () => {
    const result = await run();
    expect(printed(result)).toContain("Stuck in a state that is not terminal");
    expect(result.exitCode).toBe(1);
  });
  it("reads it with --engine tla and samples it with --simulate", async () => {
    const tla = await run("--engine", "tla");
    expect(printed(tla)).toContain("Stuck in a state that is not terminal");
    expect(tla.exitCode).toBe(1);
    expect(printed(await run("--simulate", "--seed", "1"))).toContain("Stuck in a state that is not terminal");
  });
});
