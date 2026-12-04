import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

const Counter = c.int().min(0).max(20);
const counter = (limit: number, reaches: readonly v.Reach[], invariants: readonly c.Invariant[] = []) => v.specifyMachine(
  c.machine("counter", { state: Counter, command: c.enum(["inc"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(limit), state.$plus(1), state) }) }),
  { reaches, invariants });

describe("reach goals", () => {
  it("is reached with the shortest commands", () => {
    const report = v.checkMachine(counter(10, [v.reach<number>("five", state => state.$eq(5))]));
    expect(report.status).toBe("held");
    expect(report.reached).toMatchObject([{ name: "five", status: "reached", trace: { start: 0, commands: ["inc", "inc", "inc", "inc", "inc"] } }]);
  });
  it("is reached by an initial state with no commands", () => {
    expect(v.checkMachine(counter(3, [v.reach<number>("zero", state => state.$eq(0))])).reached)
      .toMatchObject([{ status: "reached", trace: { commands: [] } }]);
  });
  it("is unreached after an exhaustive search of a state the machine cannot hold", () => {
    expect(v.checkMachine(counter(3, [v.reach<number>("nine", state => state.$eq(9))])).reached).toStrictEqual([{ name: "nine", status: "unreached" }]);
  });
  it("is undetermined, never unreached, when maxStates cuts the search", () => {
    expect(v.checkMachine(counter(10, [v.reach<number>("nine", state => state.$eq(9))]), { maxStates: 1 }).reached).toStrictEqual([{ name: "nine", status: "undetermined" }]);
  });
  it("is undetermined, never unreached, when maxDepth cuts the search", () => {
    const goal = [v.reach<number>("nine", state => state.$eq(9))];
    expect(v.checkMachine(counter(10, goal), { maxDepth: 3 }).reached).toStrictEqual([{ name: "nine", status: "undetermined" }]);
    expect(v.checkMachine(counter(10, goal), { maxDepth: 9 }).reached).toMatchObject([{ status: "reached" }]);
  });
  it("is undetermined when a violation ends the search before the goal", () => {
    const report = v.checkMachine(counter(10, [v.reach<number>("nine", state => state.$eq(9))], [c.invariant<number>("below three", state => state.$lt(3))]));
    expect(report.status).toBe("broken");
    expect(report.reached).toStrictEqual([{ name: "nine", status: "undetermined" }]);
  });
  it("leaves the report without reached when no goal is declared", () => {
    expect("reached" in v.checkMachine(counter(3, []))).toBe(false);
  });
  it("refuses a name used twice", () => {
    expect(() => counter(3, [v.reach<number>("a", state => state.$eq(1)), v.reach<number>("a", state => state.$eq(2))])).toThrow("more than once");
  });
  it("reaches a state a command only passes through, with the commands up to it", () => {
    const report = v.checkMachine(v.specifyMachine(orderMachine, { reaches: [v.reach<{ phase: string }>("approved", state => state.phase.$eq("approved"))] }));
    expect(report.reached).toMatchObject([{ name: "approved", status: "reached", trace: { commands: [{ type: "submit" }], steps: [{ after: { phase: "approved" } }] } }]);
  });
  it("is read by the TLA+ engine", async () => {
    expect((await v.checkMachineTla(counter(3, [v.reach<number>("one", state => state.$eq(1))]))).reached).toMatchObject([{ name: "one", status: "reached" }]);
  });
});

describe("model-check goals", () => {
  const file = resolve(import.meta.dirname, "fixtures/reaches.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, ...argv], { captureLogs: true });
  it("prints each goal and fails when one is unreached", async () => {
    const result = await run();
    expect(result.logs.entries.map(entry => String(entry.message)).join("\n")).toContain("reach five: reached");
    const output = result.logs.entries.map(entry => String(entry.message)).join("\n");
    expect(output).toContain("reach five: reached");
    expect(output).toContain("reach nine: unreached");
    expect(result.exitCode).toBe(1);
  });
  it("selects a goal by name", async () => {
    const result = await run("--only", "five");
    const output = result.logs.entries.map(entry => String(entry.message)).join("\n");
    expect(result.exitCode).toBe(0);
    expect(output).toContain("reach five");
    expect(output).not.toContain("reach nine");
  });
  it("leaves a goal out with --except", async () => {
    const result = await run("--except", "nine");
    expect(result.exitCode).toBe(0);
    expect(result.logs.entries.map(entry => String(entry.message)).join("\n")).not.toContain("reach nine");
  });
  it("reads goals with --engine tla, and fails on an unreached one", async () => {
    const result = await run("--engine", "tla");
    expect(result.exitCode).toBe(1);
    expect(result.logs.entries.map(entry => String(entry.message)).join("\n")).toContain("reach nine: unreached");
  });
});
