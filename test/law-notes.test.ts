import { runCommand } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { resolve } from "node:path";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { simulateMachine } from "../src/simulate.js";

const Counter = c.int().min(0).max(20);
const counter = (properties: Parameters<typeof v.specifyMachine<number, "inc">>[1]) => v.specifyMachine(
  c.machine("counter", { state: Counter, command: c.enum(["inc"] as const), initial: [0],
    update: state => ({ state: c.choose(state.$lt(10), state.$plus(1), state) }) }),
  properties);
const notes = { authority: "ADR-12: the cap is a contract with the warehouse", limits: "says nothing about stock held elsewhere" };

describe("what a law claims and what it does not", () => {
  it("prints authority and limits with a broken invariant, and keeps them in the JSON", () => {
    const report = v.checkMachine(counter({ invariants: [v.invariant<number>("below three", state => state.$lt(3), notes)] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample).toMatchObject({ reason: "Invariant below three failed", ...notes });
    expect(JSON.parse(JSON.stringify(report)).counterexample).toMatchObject(notes);
  });
  it("carries them for a broken transition, an initial state and a reach goal", () => {
    const decreasing = v.checkMachine(counter({ transitions: [v.transition<number>("never grows", (before, after) => after.$lte(before), notes)] }));
    expect(decreasing.counterexample).toMatchObject(notes);
    const initial = v.checkMachine(counter({ invariants: [v.invariant<number>("positive", state => state.$gt(0), { authority: "ADR-1" })] }));
    expect(initial.counterexample).toMatchObject({ reason: "Initial state violates positive", authority: "ADR-1" });
    expect("limits" in initial.counterexample!).toBe(false);
    const goal = v.checkMachine(counter({ reaches: [v.reach<number>("five", state => state.$eq(5), notes)] }));
    expect(goal.reached).toMatchObject([{ name: "five", status: "reached", ...notes }]);
    const none = v.checkMachine(counter({ reaches: [v.reach<number>("twelve", state => state.$eq(12), notes)] }));
    expect(none.reached).toStrictEqual([{ name: "twelve", status: "unreached", ...notes }]);
  });
  it("carries them for a transition paired by `each`, and a sampled run", () => {
    const Item = c.object({ id: c.enum(["a"] as const), n: c.int().min(0).max(1) });
    const Board = c.object({ items: c.array(Item).max(1) });
    const board = c.machine("board", { state: Board, command: c.enum(["lower"] as const), initial: [{ items: [{ id: "a", n: 1 }] }],
      update: () => ({ effects: [c.effect<c.Infer<typeof Board>>("lower", { items: [{ id: "a" as const, n: 0 }] })] }) });
    const paired = v.specifyMachine(board, {
      transitions: [v.transition<c.Infer<typeof Item>>("an item never decreases", { each: "items", by: "id" }, (before, after) => after.n.$gte(before.n), notes)] });
    expect(v.checkMachine(paired).counterexample).toMatchObject({ reason: expect.stringContaining("an item never decreases"), ...notes });
    const initialSample = simulateMachine(counter({ invariants: [v.invariant<number>("positive", state => state.$gt(0), notes)] }), { seed: 1, runs: 1, steps: 1 });
    expect(initialSample.counterexample).toMatchObject({ reason: "Initial state violates positive", ...notes });
    const sampled = simulateMachine(counter({ invariants: [v.invariant<number>("below three", state => state.$lt(3), notes)] }), { seed: 1, runs: 5, steps: 6 });
    expect(sampled.counterexample).toMatchObject(notes);
  });
  it("leaves a report without them exactly as it was", () => {
    const plain = v.checkMachine(counter({ invariants: [v.invariant<number>("below three", state => state.$lt(3))] }));
    expect(Object.keys(plain.counterexample!)).toStrictEqual(["start", "commands", "steps", "reason"]);
    const goal = v.checkMachine(counter({ reaches: [v.reach<number>("five", state => state.$eq(5))] }));
    expect(Object.keys(goal.reached![0]!)).toStrictEqual(["name", "status", "trace"]);
    expect(v.invariant<number>("a", state => state.$lt(3))).not.toHaveProperty("authority");
  });
  it("refuses an empty or non-string note", () => {
    expect(() => v.invariant<number>("a", state => state.$lt(3), { authority: "" })).toThrow("authority");
    expect(() => v.reach<number>("a", state => state.$lt(3), { limits: 3 as never })).toThrow("limits");
    expect(() => v.invariant<number>("a", state => state.$lt(3), null as never)).toThrow("notes must be an object");
    expect(() => v.invariant<number>("a", state => state.$lt(3), { authorty: "x" } as never)).toThrow("unknown note authorty");
    expect(() => v.invariant<number>("a", () => { throw new Error("callback"); }, { authority: "" })).toThrow("authority");
  });
  it("prints them under the name in the text report of model-check", async () => {
    const result = await runCommand(cli, ["model-check", resolve(import.meta.dirname, "fixtures/law-notes.spec.ts")], { captureLogs: true });
    const text = result.logs.entries.map(entry => entry.message).join("\n");
    expect(text).toContain("  description: The counter stays below three.");
    expect(text).toContain("  authority: ADR-12: the cap is a contract with the warehouse");
    expect(text).toContain("  limits: says nothing about stock held elsewhere");
    const json = JSON.parse((await runCommand(cli, ["model-check", resolve(import.meta.dirname, "fixtures/law-notes.spec.ts"), "--json"], { captureLogs: true })).logs.entries.map(entry => entry.message).join("\n"));
    expect(json[0].counterexample).toMatchObject({ ...notes, description: "The counter stays below three." });
  });
});
