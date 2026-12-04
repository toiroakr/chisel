import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { checkout as fixture } from "./fixtures/liveness.spec.js";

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
    expect(report.counterexample?.reason).toContain("it holds if retry is declared in fair");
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

const Step = c.variants("type", { up: c.object({}), stay: c.object({}) });
// `up` counts to `top`, `stay` changes nothing: a run may stay for ever unless `up` is fair.
const counter = (top: number, formula: v.Temporal, options: { readonly fair?: boolean } = {}) => v.specifyMachine(
  c.machine("counter", { state: c.int().min(0).max(top), command: Step, initial: [0],
    update: (state, command) => c.matchValue<typeof Step, never>(Step, command, {
      up: () => ({ state: c.choose(state.$lt(top), state.$plus(1), state), commands: [] }),
      stay: () => ({ state, commands: [] }),
    } as never) }),
  { liveness: [formula], ...(options.fair === true ? { fair: ["up" as const] } : {}) });
const names = (commands: readonly unknown[] | undefined) => (commands ?? []).map(command => (command as { type: string }).type);

describe("always", () => {
  it("holds where every settled state holds it", () => {
    expect(v.checkMachine(counter(3, v.always<number>("at most 3", state => state.$lte(3)))).status).toBe("held");
  });
  it("fails with the finite run to a state that breaks it, which has no loop", () => {
    const report = v.checkMachine(counter(3, v.always<number>("below 3", state => state.$lt(3))));
    expect(report.status).toBe("broken");
    expect(names(report.counterexample?.commands)).toStrictEqual(["up", "up", "up"]);
    expect(report.counterexample?.loop).toBeUndefined();
    expect(report.counterexample?.reason).toContain("Always below 3 broken");
  });
  it("is found in an outcome that maxDepth keeps out of the queue", () => {
    const report = v.checkMachine(counter(3, v.always<number>("below 2", state => state.$lt(2))), { maxDepth: 1 });
    expect(report.status).toBe("broken");
    expect(names(report.counterexample?.commands)).toStrictEqual(["up", "up"]);
  });
  it("is checked on a specification built without strongFair", () => {
    const { strongFair: _omitted, ...legacy } = counter(3, v.eventually<number>("reaches 3", state => state.$eq(3)), { fair: true });
    expect(v.checkMachine(legacy as never).status).toBe("held");
  });
  it("refuses an unknown fair tag even when every formula is always", () => {
    const wide = c.machine("wide", { state: c.int().min(0).max(3), command: c.enum(["go"] as const), initial: [0], update: state => ({ state }) as never });
    expect(() => v.checkMachine(v.specifyMachine(wide, { liveness: [v.always<number>("x", s => s.$lte(3))], fair: ["nope" as never] }))).toThrow("declares no command nope");
  });
  it("is still found where the commands could not all be listed", () => {
    const wide = v.specifyMachine(
      c.machine("wide", { state: c.int().min(0).max(3), command: c.int().min(0).max(1000000), initial: [0], update: (_state, command) => ({ state: c.choose(command.$gt(0), 3, 0) }) as never }),
      { liveness: [v.always<number>("below 3", state => state.$lt(3))] });
    expect(v.checkMachine(wide, { domainLimit: 5 }).status).toBe("broken");
  });
});

describe("eventually", () => {
  const reaches = (options?: { readonly fair?: boolean }) => counter(3, v.eventually<number>("reaches 3", state => state.$eq(3)), options);
  it("fails when a run may stay where it is, and names the fairness that removes it", () => {
    const report = v.checkMachine(reaches());
    expect(report.status).toBe("broken");
    expect(report.counterexample).toMatchObject({ start: 0, loop: 0 });
    expect(report.counterexample?.reason).toContain("Eventually reaches 3 broken: it never holds");
    expect(report.counterexample?.reason).toContain("leave the state as it is");
    expect(report.counterexample?.reason).toContain("it holds if up is declared in fair (weak fairness)");
  });
  it("holds once the command is fair", () => {
    expect(v.checkMachine(reaches({ fair: true })).status).toBe("held");
  });
  it("reads only the initial states: a later state that never reaches it is not a counterexample", () => {
    const wanders = counter(3, v.eventually<number>("is 1 at the start", state => state.$eq(0)));
    expect(v.checkMachine(wanders).status).toBe("held");
  });
  it("fails for good where every fair run skips it, with no fairness left to name", () => {
    const skipping = v.specifyMachine(
      c.machine("skipping", { state: c.int().min(0).max(2), command: Step, initial: [0],
        update: (state, command) => c.matchValue<typeof Step, never>(Step, command, {
          up: () => ({ state: c.choose(state.$lt(2), 2, state), commands: [] }),
          stay: () => ({ state, commands: [] }),
        } as never) }),
      { liveness: [v.eventually<number>("passes 1", state => state.$eq(1))], fair: ["up"] });
    const report = v.checkMachine(skipping);
    expect(report.status).toBe("broken");
    expect(report.counterexample?.reason).not.toContain("it holds if");
  });
});

describe("infinitelyOften", () => {
  const Lamp = c.variants("type", { flip: c.object({}), smash: c.object({}) });
  const lamp = (options: { readonly absorbing?: boolean; readonly fair?: boolean }) => v.specifyMachine(
    c.machine("lamp", { state: c.object({ on: c.boolean(), broken: c.boolean() }), command: Lamp, initial: [{ on: false, broken: false }],
      update: (state, command) => c.matchValue<typeof Lamp, never>(Lamp, command, {
        flip: () => ({ state: { on: c.choose(state.broken.$eq(false), c.choose(state.on.$eq(true), false, true), state.on), broken: state.broken }, commands: [] }),
        smash: () => ({ state: options.absorbing === true ? { on: false, broken: c.choose(state.on.$eq(true), true, state.broken) } : { on: state.on, broken: state.broken }, commands: [] }),
      } as never) }),
    { liveness: [v.infinitelyOften<{ on: boolean }>("the lamp is on", state => state.on.$eq(true))], ...(options.fair === true ? { fair: ["flip" as const] } : {}) });
  it("fails without fairness, with the stuttering run named", () => {
    const report = v.checkMachine(lamp({}));
    expect(report.status).toBe("broken");
    expect(report.counterexample?.reason).toContain("InfinitelyOften the lamp is on broken: it holds only finitely often");
    expect(report.counterexample?.reason).toContain("flip is declared in fair");
  });
  it("holds when a fair flip alternates the lamp, whatever it passes through", () => {
    expect(v.checkMachine(lamp({ fair: true }))).toMatchObject({ status: "held" });
  });
  it("fails even with fairness where a lamp that is on can be smashed, the way in passing through a state that holds it", () => {
    const report = v.checkMachine(lamp({ absorbing: true, fair: true }));
    expect(report.status).toBe("broken");
    expect(names(report.counterexample?.commands)).toContain("smash");
    expect(report.counterexample?.loop).toBeGreaterThan(0);
    expect(report.counterexample?.steps.some(step => (step.after as { on: boolean }).on)).toBe(true);
  });
});

describe("strong fairness", () => {
  const Command2 = c.variants("type", { toggle: c.object({}), fire: c.object({}) });
  // `fire` is enabled only while the lamp is on, so a run that toggles for ever disables it half the time.
  const gate = (options: { readonly fair: readonly ("toggle" | "fire")[]; readonly strong: readonly ("toggle" | "fire")[] }) => v.specifyMachine(
    c.machine("gate", { state: c.object({ on: c.boolean(), done: c.boolean() }), command: Command2, initial: [{ on: false, done: false }],
      update: (state, command) => c.matchValue<typeof Command2, never>(Command2, command, {
        toggle: () => ({ state: { on: c.choose(state.on.$eq(true), false, true), done: state.done }, commands: [] }),
        fire: () => ({ state: { on: state.on, done: c.choose(state.on.$eq(true), true, state.done) }, commands: [] }),
      } as never) }),
    { liveness: [v.eventually<{ done: boolean }>("fired", state => state.done.$eq(true))], fair: options.fair, strongFair: options.strong });
  it("is not enough as weak fairness: the run toggles for ever and fire is disabled in every other state", () => {
    const report = v.checkMachine(gate({ fair: ["toggle", "fire"], strong: [] }));
    expect(report.status).toBe("broken");
    expect(names(report.counterexample?.commands.slice(report.counterexample.loop))).toContain("toggle");
    expect(report.counterexample?.reason).toContain("it holds if fire is declared in strongFair (strong fairness), weak fairness is not enough");
  });
  it("holds when fire is strongly fair", () => {
    expect(v.checkMachine(gate({ fair: ["toggle"], strong: ["fire"] })).status).toBe("held");
  });
  it("is refused for a command the machine does not have, and without a formula", () => {
    const machine = c.machine("m", { state: c.int().min(0).max(1), command: Command, initial: [0], update: state => ({ state }) as never });
    expect(() => v.specifyMachine(machine, { strongFair: ["retry"] })).toThrow("strongFair without liveness");
    expect(() => v.specifyMachine(machine, { liveness: [v.always<number>("x", s => s.$eq(0))], strongFair: ["nope" as never] })).toThrow("declares no command nope");
  });
});

describe("temporal formulas in the other engines", () => {
  it("are refused by the TLA+ engine and by simulation, each with its reason", async () => {
    for (const formula of [v.always<number>("a", s => s.$lte(3)), v.eventually<number>("b", s => s.$eq(3)), v.infinitelyOften<number>("c", s => s.$eq(3))]) {
      await expect(v.checkMachineTla(counter(3, formula))).rejects.toThrow("liveness");
      expect(() => v.simulateMachine(counter(3, formula))).toThrow("liveness");
    }
  });
});

describe("lasso of a command that emits another", () => {
  it("writes the state index, which is not the command index", () => {
    const Cmd = c.variants("type", { go: c.object({}), tick: c.object({}) });
    const machine = v.specifyMachine(c.machine("emit", { state: c.object({ n: c.int().min(0).max(2) }), command: Cmd, initial: [{ n: 0 }],
      update: (state, command) => c.matchValue<typeof Cmd, never>(Cmd, command, {
        go: () => ({ state: { n: c.choose(state.n.$eq(0), 1 as const, state.n) }, commands: [{ type: "tick" }] }),
        tick: () => ({ state: { n: c.choose(state.n.$eq(1), 2 as const, state.n) } }) } as never) }),
      { liveness: [v.eventually<{ n: number }>("never", s => s.n.$eq(9 as never))], fair: ["go" as never] });
    const trace = v.checkMachine(machine).counterexample!;
    expect([trace.loop, trace.loopState, trace.steps.length]).toStrictEqual([1, 2, 4]);
    expect(v.toItf(trace).loop).toBe(2);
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
  it("writes a lasso as an ITF trace with its loop", async () => {
    const dir = await mkdtemp(join(tmpdir(), "itf-loop-"));
    try {
      const out = join(dir, "lasso.json");
      const result = await run("--out-itf", out);
      expect(result.exitCode).toBe(1);
      expect(String(result.error)).not.toContain("--out-itf");
      const document = JSON.parse(await readFile(out, "utf8")) as { loop?: number; states: unknown[] };
      const counterexample = v.checkMachine(fixture).counterexample!;
      expect(document.loop).toBe(counterexample.loopState);
      expect(document.loop).toBe(0);
      expect(v.fromItf(document).loop).toBe(0);
      expect(v.fromItf(document).states).toHaveLength(counterexample.steps.length + 1);
    } finally { await rm(dir, { recursive: true }); }
  });
  it("selects a liveness property by name", async () => {
    expect((await run("--only", "a submitted order is paid")).exitCode).toBe(1);
    expect(String((await run("--only", "nothing")).error)).toContain("Unknown property nothing");
  });
  it("is refused with --engine tla", async () => {
    expect((await run("--engine", "tla")).exitCode).toBe(1);
  });
});
