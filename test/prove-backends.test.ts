import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const noLean = { lean: "/nonexistent/lean" };

describe("induction without tla-ts", () => {
  it("proves a small finite domain without Lean", async () => {
    const machine = c.machine("finite", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: state => ({ state }) });
    const spec = v.specifyMachine(machine);
    expect(await v.proveMachine(spec, noLean)).toMatchObject({ status: "proved", engine: "manyan" });
    expect(await v.proveMachine(spec, { ...noLean, backend: "tla" })).toMatchObject({ status: "proved", engine: "manyan" });
  });

  it("proves a finite domain crossing the JavaScript safe integer limit without Lean", async () => {
    const max = 9223372036854775807n;
    const min = max - 2n;
    const machine = c.machine("wide finite", { state: c.int64().min(min).max(max), command: c.boolean(), initial: [min],
      update: state => ({ state: c.choose(state.$lt(max), c.arithmetic("add", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "manyan" });
  });

  it("proves finite tagged commands including empty payloads without Lean", async () => {
    const Command = c.variants("type", { open: c.object({}), close: c.object({}) });
    const State = c.object({ open: c.boolean() });
    const machine = c.machine("door", { state: State, command: Command, initial: [{ open: false }],
      update: (_state, command) => ({ state: { open: c.choose(command.type.$eq("open"), true, false) } }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "manyan" });
  });

  it("does not conflate signed-zero state changes when proving a forbidden command", async () => {
    const State = c.object({ a: c.int().min(0).max(0), b: c.int().min(0).max(0) });
    const Command = c.variants("type", { swap: c.object({}) });
    const machine = c.machine("signed zero", { state: State, command: Command, initial: [{ a: 0, b: 0 }],
      update: state => ({ state: { a: state.b, b: state.a } }) });
    const spec = v.specifyMachine(machine, { requires: { swap: state => state.a.$ne(0) } });
    expect(await v.proveMachine(spec, noLean)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("precondition") });
  });

  it("validates command endings rather than unobservable intermediate writes", async () => {
    const machine = c.machine("two writes", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: () => ({ effects: [c.effect<boolean>("first", true, { failure: false }), c.effect<boolean>("second", false, { failure: false })] }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<boolean>("false at boundaries", state => state.$eq(false))] });
    expect(await v.proveMachine(spec, noLean)).toMatchObject({ status: "proved", engine: "manyan" });
  });

  it("finite induction does not require the emitted-command queue to terminate", async () => {
    const machine = c.machine("emits again", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: (state, command) => ({ state, commands: [command] }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "manyan" });
  });

  it("refuses a removed or unknown backend instead of choosing another engine", async () => {
    const spec = v.specifyMachine(c.machine("backend", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: state => ({ state }) }));
    await expect(v.proveMachine(spec, { ...noLean, backend: "smt" } as never)).rejects.toThrow('proveMachine has no backend "smt". Use "auto", "tla" or "lean"');
  });

  it("does not report a proof when the open domain requires unavailable Lean", async () => {
    const machine = c.machine("open", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "undetermined" });
  });

  it("does not prove an unsafe intermediate number operation even when its mathematical result fits", async () => {
    const machine = c.machine("unsafe intermediate", { state: c.int(), command: c.boolean(), initial: [1],
      update: state => ({ state: c.arithmetic("subtract", c.arithmetic("multiply", state, 2), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine))).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("intermediate number operation"),
    });
  });

  it("does not erase null emitted-command lists, which the runtime refuses", async () => {
    const machine = c.machine("bad command list", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state, commands: null }) as never });
    const spec = v.specifyMachine(machine);
    expect((await v.proveMachine(spec)).status).toBe("undetermined");
    expect((await v.proveMachine(spec, { backend: "lean" })).status).not.toBe("proved");
  });
});
