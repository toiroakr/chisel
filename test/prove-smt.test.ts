import { describe, expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const noLean = { lean: "/nonexistent/lean" };
const min = -9223372036854775808n;
const max = 9223372036854775807n;

describe("the independent SMT induction backend", () => {
  it("proves a guarded increment over the entire signed 64-bit domain without Lean", async () => {
    const machine = c.machine("wide", { state: c.int64(), command: c.boolean(), initial: [min],
      update: state => ({ state: c.choose(state.$lt(max), c.arithmetic("add", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("does not prove an unguarded increment across the upper boundary, even if the initial value is small", async () => {
    const machine = c.machine("wide unsafe", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state: c.arithmetic("add", state, 1n) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  }, 30_000);

  it("proves the lower boundary by subtraction using exact bigint constants", async () => {
    const machine = c.machine("wide down", { state: c.int64(), command: c.boolean(), initial: [max],
      update: state => ({ state: c.choose(state.$gt(min), c.arithmetic("subtract", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("cannot prove a safe-number calculation whose intermediate product overflows, even if the final number fits", async () => {
    const machine = c.machine("unsafe intermediate", { state: c.int(), command: c.boolean(), initial: [1],
      update: state => ({ state: c.arithmetic("subtract", c.arithmetic("multiply", state, 2), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "undetermined" });
  }, 30_000);

  it("checks the validity of emitted commands, not only the next state", async () => {
    const machine = c.machine("bad emitted", { state: c.int64(), command: c.int64().min(0n), initial: [0n],
      update: state => ({ state, commands: [-1n] }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("emitted commands") });
  }, 30_000);

  it("the explicit SMT backend refuses constructs outside its fragment rather than silently switching engines", async () => {
    const State = c.array(c.int().min(0).max(2)).max(2);
    const machine = c.machine("array", { state: State, command: c.boolean(), initial: [[]], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(machine), { backend: "smt" })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("outside the typed SMT fragment") });
  });

  it("does not accept a missing native solver or Lean as a proof", async () => {
    vi.stubEnv("CHISEL_Z3", "/nonexistent/z3");
    try {
      const machine = c.machine("open", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
      expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("Z3 could not complete") });
    } finally { vi.unstubAllEnvs(); }
  }, 30_000);

  it("does not require either symbolic executable for a small, finite proof", async () => {
    vi.stubEnv("CHISEL_Z3", "/nonexistent/z3");
    try {
      const machine = c.machine("finite", { state: c.boolean(), command: c.boolean(), initial: [false],
        update: state => ({ state }) });
      expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "manyan" });
    } finally { vi.unstubAllEnvs(); }
  });
});
