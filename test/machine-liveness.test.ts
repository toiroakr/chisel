import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

const Command = c.variants("type", { retry: c.object({}), cancel: c.object({}) });
const Phase = c.enum(["submitted", "paid", "cancelled"] as const);

// `retry` charges the card: the write may fail and leave the order submitted. `cancel` cancels a submitted order only where `cancellable`.
const checkout = (options: { readonly fair?: boolean; readonly cancellable?: boolean; readonly conclusion?: "paid" | "settled" } = {}) => v.specifyMachine(
  c.machine("checkout", { state: c.object({ phase: Phase }), command: Command, initial: [{ phase: "submitted" }],
    update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
      retry: () => ({ effects: [c.effect("charge", { phase: c.choose(state.phase.$eq("submitted"), "paid" as const, state.phase) }, { failure: { phase: state.phase } })] }),
      cancel: () => ({ state: { phase: c.choose(options.cancellable === true ? state.phase.$eq("submitted") : state.phase.$eq("paid"), "cancelled" as const, state.phase) }, commands: [] }),
    } as never) }),
  { liveness: [v.leadsTo<{ phase: string }>("a submitted order is settled", state => state.phase.$eq("submitted"),
      state => options.conclusion === "settled" ? state.phase.$ne("submitted") : state.phase.$eq("paid"))],
  ...(options.fair === true ? { fair: ["retry" as const] } : {}) });

describe("liveness", () => {
  it("reports a retry that can fail forever as a lasso", () => {
    const report = v.checkMachine(checkout());
    expect(report.status).toBe("broken");
    expect(report.counterexample).toMatchObject({ start: { phase: "submitted" }, loop: 0 });
    expect(report.counterexample?.commands.length).toBeGreaterThan(0);
    expect(report.counterexample?.reason).toContain("Liveness a submitted order is settled broken");
    expect(report.counterexample?.reason).toContain("declare the command in fair");
  });
  it("holds once the retried command is fair", () => {
    expect(v.checkMachine(checkout({ fair: true }))).toMatchObject({ status: "held" });
  });
  it("keeps a state whose cycle another command can leave from being fair-broken", () => {
    // cancel is also enabled in submitted, so the cycle of cancel-less failures stays; cancelled never reaches paid.
    const report = v.checkMachine(checkout({ fair: true, cancellable: true }));
    expect(report.status).toBe("broken");
    expect(report.counterexample?.commands.map(command => (command as { type: string }).type)).toContain("cancel");
    expect(report.counterexample?.loop).toBeGreaterThan(0);
  });
  it("holds a conclusion that either way out meets", () => {
    expect(v.checkMachine(checkout({ fair: true, cancellable: true, conclusion: "settled" })).status).toBe("held");
  });
  it("is undetermined, not held, when maxStates cuts the search", () => {
    const counter = v.specifyMachine(
      c.machine("counter", { state: c.int().min(0).max(50), command: c.enum(["up"] as const), initial: [0],
        update: state => ({ state: c.choose(state.$lt(50), state.$plus(1), state) }) }),
      { liveness: [v.leadsTo<number>("reaches the top", state => state.$eq(0), state => state.$eq(50))] });
    expect(v.checkMachine(counter)).toMatchObject({ status: "held" });
    expect(v.checkMachine(counter, { maxStates: 5 })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("maxStates") });
  });
  it("does not call a fair command disabled where maxDepth cut its transition off", () => {
    const Step = c.variants("type", { up: c.object({}), stay: c.object({}) });
    const counter = v.specifyMachine(
      c.machine("counter", { state: c.int().min(0).max(3), command: Step, initial: [0],
        update: (state, command) => c.matchValue<typeof Step, never>(Step, command, {
          up: () => ({ state: c.choose(state.$lt(3), state.$plus(1), state), commands: [] }),
          stay: () => ({ state, commands: [] }),
        } as never) }),
      { liveness: [v.leadsTo<number>("reaches the top", state => state.$eq(0), state => state.$eq(3))], fair: ["up"] });
    expect(v.checkMachine(counter).status).toBe("held");
    // At depth 1 the transition of up from 1 to 2 is dropped: 1 must not look as if up were disabled there.
    expect(v.checkMachine(counter, { maxDepth: 1 }).status).toBe("undetermined");
  });
  it("refuses fair without liveness and an unknown command", () => {
    const machine = c.machine("m", { state: c.int().min(0).max(1), command: Command, initial: [0],
      update: state => ({ state }) as never });
    expect(() => v.specifyMachine(machine, { fair: ["retry"] })).toThrow("without liveness");
    expect(() => v.specifyMachine(machine, { liveness: [v.leadsTo<number>("x", s => s.$eq(0), s => s.$eq(1))], fair: ["nope" as never] })).toThrow("declares no command nope");
  });
  it("is refused by the TLA+ engine and by simulation", async () => {
    await expect(v.checkMachineTla(checkout())).rejects.toThrow("liveness");
    expect(() => v.simulateMachine(checkout())).toThrow("liveness");
  });
});

describe("model-check liveness", () => {
  const file = resolve(import.meta.dirname, "fixtures/liveness.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, ...argv], { captureLogs: true });
  it("prints the lasso and fails", async () => {
    const result = await run();
    expect(result.logs.entries.map(entry => String(entry.message)).join("\n")).toContain("Liveness");
    expect(result.exitCode).toBe(1);
  });
  it("does not write a lasso as an ITF trace", async () => {
    const result = await run("--out-itf", resolve(import.meta.dirname, "fixtures/never-written.itf.json"));
    expect(result.exitCode).toBe(1);
    expect(String(result.error)).toContain("--out-itf does not write the liveness counterexample");
  });
  it("selects a liveness property by name", async () => {
    expect((await run("--only", "a submitted order is paid")).exitCode).toBe(1);
    expect(String((await run("--only", "nothing")).error)).toContain("Unknown property nothing");
  });
  it("is refused with --engine tla", async () => {
    expect((await run("--engine", "tla")).exitCode).toBe(1);
  });
});
