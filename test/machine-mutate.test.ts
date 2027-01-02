import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { allowSteps } from "../src/step-limit.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

type Order = { placed: boolean; amount: number };
const Command = c.variants("type", { place: c.object({ amount: c.int().min(0).max(2) }) });

// `place` records an order only when its amount is above `threshold`.
const order = (options: { readonly threshold?: number; readonly invariants?: readonly c.Invariant[]; readonly guard?: "gt" | "none" } = {}) => v.specifyMachine(
  c.machine("order", { state: c.object({ placed: c.boolean(), amount: c.int().min(0).max(2) }), command: Command, initial: [{ placed: false, amount: 0 }],
    update: (state, command) => c.matchValue(Command, command, {
      place: placing => ({ state: c.choose(placing.amount.$gt(options.threshold ?? 0), { placed: true as const, amount: placing.amount }, state) }),
    }) as never }),
  { invariants: options.invariants ?? [v.invariant<Order>("amount is not negative", state => state.amount.$gte(0))] });

const mutant = (report: v.MachineReport<unknown, unknown>, text: string) => {
  const found = report.mutants?.filter(item => item.description.includes(text)) ?? [];
  expect(found).toHaveLength(1);
  return found[0]!;
};

describe("mutating a machine", () => {
  it("gives a changed update as many steps as the one it was made of", { timeout: 60_000 }, () => {
    const State = c.object({ xs: c.array(c.boolean()), all: c.boolean() });
    const long = c.machine("long", { state: State, command: c.variants("type", { go: c.object({}) }), initial: [{ xs: Array.from({ length: 50_000 }, () => true), all: false }],
      update: state => ({ state: { ...state, all: c.fold(c.boolean(), c.boolean(), state.xs, true, (all, x) => c.choose(all.$eq(true), x, false)) as never } }) });
    allowSteps(long.update, 10_000_000);
    const { status, mutants = [] } = v.checkMachine(v.specifyMachine(long), { mutate: true });
    expect([status, mutants.length > 0, mutants.filter(item => item.status === "undetermined")]).toStrictEqual(["held", true, []]);
  });

  it("reports a guard no invariant relies on as a gap, with the shortest commands that show it", () => {
    const report = v.checkMachine(order(), { mutate: true });
    expect(report.status).toBe("held");
    const gap = mutant(report, "> becomes >=");
    expect(gap).toMatchObject({ status: "gap", counterexample: { start: { placed: false, amount: 0 }, commands: [{ type: "place", amount: 0 }] } });
  });
  it("kills the mutant once an invariant needs the guard", () => {
    const needed = v.invariant<Order>("a placed order has an amount", state => state.placed.$eq(false).$or(state.amount.$gt(0)));
    const report = v.checkMachine(order({ invariants: [needed] }), { mutate: true });
    expect(mutant(report, "> becomes >=")).toMatchObject({ status: "killed", reason: "Invariant a placed order has an amount failed" });
  });
  it("reports a change that alters nothing reachable as equivalent, not a gap", () => {
    // No amount is above 3, so `>= 3` and `> 2` hold of none either.
    const never = v.checkMachine(order({ threshold: 3 }), { mutate: true });
    expect(mutant(never, "> becomes >=").status).toBe("equivalent");
    expect(mutant(never, "constant 3 becomes 2").status).toBe("equivalent");
    // The amount 2 is not above 2, but is at least 2.
    const edge = v.checkMachine(order({ threshold: 2 }), { mutate: true });
    expect(mutant(edge, "> becomes >=").status).toBe("gap");
    expect(mutant(edge, "constant 2 becomes 3").status).toBe("equivalent");
  });
  it("flips an equality guard", () => {
    const Toggle = c.variants("type", { toggle: c.object({}) });
    const machine = v.specifyMachine(c.machine("toggle", { state: c.object({ on: c.boolean() }), command: Toggle, initial: [{ on: false }],
      update: (state) => ({ state: c.choose(state.on.$eq(false), { on: true as const }, state) }) as never }), {});
    const report = v.checkMachine(machine, { mutate: true });
    expect(mutant(report, "== becomes !=")).toMatchObject({ status: "gap", counterexample: { commands: [{ type: "toggle" }] } });
  });
  it("samples a mutant of a machine with a terminal state instead of throwing", () => {
    const rested = v.specifyMachine(order().machine, { terminal: state => state.placed.$eq(true) });
    const report = v.checkMachine(rested, { mutate: true, maxStates: 2 });
    expect(report.mutants!.length).toBeGreaterThan(0);
  });
  it("deletes a guard and flips an equality", () => {
    const report = v.checkMachine(order(), { mutate: true });
    expect(mutant(report, "delete the guard").status).toBe("gap");
    expect(report.mutants!.map(item => item.description).some(text => text.includes("constant 0 becomes 1"))).toBe(true);
  });
  it("is undetermined, never a gap, when maxStates cuts the search", () => {
    const report = v.checkMachine(order(), { mutate: true, maxStates: 2 });
    expect(report.status).toBe("undetermined");
    expect(report.mutants!.length).toBeGreaterThan(0);
    expect(report.mutants!.some(item => item.status === "gap")).toBe(false);
    expect(report.mutants!.every(item => item.status === "undetermined" || item.status === "killed")).toBe(true);
    expect(report.mutants!.every(item => item.status === "undetermined")).toBe(true);
    expect(report.mutants!.find(item => item.status === "undetermined")!.reason).toMatch(/not killed in \d+ runs/);
  });
  it("is undetermined when the commands cannot be enumerated", () => {
    const report = v.checkMachine(order(), { mutate: true, domainLimit: 1 });
    expect(report.mutants!.some(item => item.status === "gap" || item.status === "equivalent")).toBe(false);
  });
  it("leaves the report as it was without mutate", () => {
    const plain = v.checkMachine(order());
    expect(plain).toStrictEqual({ status: "held", states: 3, transitions: 12 });
    expect("mutants" in plain).toBe(false);
  });
  it("tries no change of a broken machine", () => {
    const broken = order({ invariants: [v.invariant<Order>("never placed", state => state.placed.$eq(false))] });
    expect(v.checkMachine(broken, { mutate: true })).toMatchObject({ status: "broken", mutants: [] });
  });
  it("stops after maxMutants and says how many it left", () => {
    const report = v.checkMachine(order(), { mutate: true, maxMutants: 2 });
    expect(report.mutants).toHaveLength(2);
    expect(report.mutantsOmitted).toBeGreaterThan(0);
  });
  it("changes the guard of an effect machine", () => {
    const Deploy = c.variants("type", { deploy: c.object({ size: c.int().min(0).max(1) }) });
    const machine = v.specifyMachine(c.machine("deploy", { state: c.object({ done: c.boolean() }), command: Deploy, initial: [{ done: false }],
      update: (state, command) => c.matchValue(Deploy, command, {
        deploy: deploying => ({ effects: [c.effect("write", c.choose(deploying.size.$gt(0), { done: true }, state))] }),
      }) as never }), {});
    const report = v.checkMachine(machine, { mutate: true });
    expect(mutant(report, "> becomes >=").status).toBe("gap");
  });
});

describe("model-check --mutate", () => {
  const spec = resolve(import.meta.dirname, "../examples/order-machine.spec.ts");
  it("is refused with the TLA+ engine and with --simulate", async () => {
    const tla = await runCommand(cli, ["model-check", spec, "--engine", "tla", "--mutate"], { captureLogs: true });
    expect(tla.exitCode).toBe(1);
    expect(tla.error?.message).toMatch(/--mutate is only used with --engine chisel/);
    const sim = await runCommand(cli, ["model-check", spec, "--simulate", "--mutate"], { captureLogs: true });
    expect(sim.exitCode).toBe(1);
    expect(sim.error?.message).toMatch(/--mutate is only used with --engine chisel/);
  });
  it("prints each mutant", async () => {
    const result = await runCommand(cli, ["model-check", spec, "--mutate", "--json"], { captureLogs: true });
    const reports = JSON.parse(result.logs.entries.map(entry => entry.message).filter(text => text.startsWith("[")).join("\n"));
    expect(Array.isArray(reports[0].mutants)).toBe(true);
    expect(reports[0].mutants.length).toBeGreaterThan(0);
    expect(reports[0].mutants.every((item: { status: string; description: string }) => ["killed", "equivalent", "gap", "undetermined"].includes(item.status) && item.description.length > 0)).toBe(true);
    const hasGap = reports[0].mutants.some((item: { status: string }) => item.status === "gap");
    expect(result.exitCode).toBe(hasGap ? 1 : 0);
  });
  describe("--accepted", () => {
    const written = (content: string) => {
      const dir = mkdtempSync(join(tmpdir(), "chisel-accepted-"));
      const file = join(dir, "accepted.json");
      writeFileSync(file, content);
      return file;
    };
    const run = async (...extra: string[]) => {
      const result = await runCommand(cli, ["model-check", spec, "--mutate", "--json", ...extra], { captureLogs: true });
      const reports = JSON.parse(result.logs.entries.map(entry => entry.message).filter(text => text.startsWith("[")).join("\n"));
      return { result, mutants: reports[0].mutants as { status: string; description: string; accepted?: string }[], reports };
    };
    it("lets an accepted gap pass, still marked, and lists an entry that is no gap now", async () => {
      const gaps = (await run()).mutants.filter(item => item.status === "gap");
      expect(gaps.length).toBeGreaterThan(0);
      const file = written(JSON.stringify({ ...Object.fromEntries(gaps.map(item => [item.description, "the order is checked by the warehouse"])), "a change nobody makes": "it was a gap once" }));
      const { result, mutants, reports } = await run("--accepted", file);
      expect(result.exitCode).toBe(0);
      expect(mutants.filter(item => item.status === "gap").every(item => item.accepted === "the order is checked by the warehouse")).toBe(true);
      expect((await run("--strict", "--accepted", file)).result.exitCode).toBe(0);
      expect(reports[0].acceptedNotUsed).toStrictEqual(["a change nobody makes"]);
    });
    it("refuses a file that is no object of reasons, and the option without --mutate", async () => {
      const bad = await runCommand(cli, ["model-check", spec, "--mutate", "--accepted", written("[1]")], { captureLogs: true });
      expect(bad.error?.message).toMatch(/must be a JSON object/);
      const alone = await runCommand(cli, ["model-check", spec, "--accepted", written("{}")], { captureLogs: true });
      expect(alone.error?.message).toMatch(/--accepted is only used with --mutate/);
    });
    it("names the file when it is not valid JSON, and refuses one file for several machines", async () => {
      const malformed = written("{not json");
      const bad = await runCommand(cli, ["model-check", spec, "--mutate", "--accepted", malformed], { captureLogs: true });
      expect(bad.error?.message).toContain(`${malformed} is not valid JSON`);
      const several = resolve(import.meta.dirname, "fixtures/select-properties.spec.ts");
      const many = await runCommand(cli, ["model-check", several, "--mutate", "--accepted", written("{}")], { captureLogs: true });
      expect(many.error?.message).toMatch(/--accepted applies to one machine/);
    });
  });
});

describe("model-check --mutate --strict", () => {
  it("requires conclusive changes even when the original fits within the state budget", async () => {
    const file = join(mkdtempSync(join(tmpdir(), "strict-mutation-")), "toggle.ts");
    writeFileSync(file, `
      import * as c from "${resolve(import.meta.dirname, "../src/index.ts")}";
      import * as v from "${resolve(import.meta.dirname, "../src/verification.ts")}";
      export const toggle = v.specifyMachine(c.machine("toggle", {
        state: c.object({ on: c.boolean() }), initial: [{ on: false }],
        command: c.variants("type", { toggle: c.object({}) }),
        update: s => ({ state: c.choose(s.on.$eq(true), { on: true }, s) }),
      }), {});
    `);
    const run = (...args: string[]) => runCommand(cli, ["model-check", file, "--json", ...args], { captureLogs: true });
    expect((await run("--strict")).error?.message).toMatch(/--strict is only used with --mutate/);
    expect((await run("--mutate", "--max-states", "1")).exitCode).toBe(0);
    expect((await run("--mutate", "--strict", "--max-states", "1")).error?.message).toMatch(/incomplete mutation/i);
    expect((await run("--mutate", "--strict", "--max-states", "2")).exitCode).toBe(1);
  }, 30_000);
});
