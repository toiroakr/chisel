import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

import { proveMachineSmt, executeZ3 } from "../src/smt-machine.js";
import { mkdtemp, readFile, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { runIsolated } from "../src/isolated.js";

const z3 = process.env.CHISEL_TEST_Z3;
const smt = { backend: "smt", z3: z3 ?? "/nonexistent/z3" } as const;
const noLean = { lean: "/nonexistent/lean" };
const min = -9223372036854775808n;
const max = 9223372036854775807n;

describe.skipIf(!z3)("the independent SMT induction backend", () => {
  it("proves a guarded increment over the entire signed 64-bit domain without Lean", async () => {
    const machine = c.machine("wide", { state: c.int64(), command: c.boolean(), initial: [min],
      update: state => ({ state: c.choose(state.$lt(max), c.arithmetic("add", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("does not prove an unguarded increment across the upper boundary, even if the initial value is small", async () => {
    const machine = c.machine("wide unsafe", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state: c.arithmetic("add", state, 1n) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  }, 30_000);

  it("proves the lower boundary by subtraction using exact bigint constants", async () => {
    const machine = c.machine("wide down", { state: c.int64(), command: c.boolean(), initial: [max],
      update: state => ({ state: c.choose(state.$gt(min), c.arithmetic("subtract", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("cannot prove a safe-number calculation whose intermediate product overflows, even if the final number fits", async () => {
    const machine = c.machine("unsafe intermediate", { state: c.int(), command: c.boolean(), initial: [1],
      update: state => ({ state: c.arithmetic("subtract", c.arithmetic("multiply", state, 2), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined" });
  }, 30_000);

  it("checks the validity of emitted commands, not only the next state", async () => {
    const machine = c.machine("bad emitted", { state: c.int64(), command: c.int64().min(0n), initial: [0n],
      update: state => ({ state, commands: [-1n] }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("emitted commands") });
  }, 30_000);

  it("uses command and nested state schema refinements and checks enum equality in the SMT encoding", async () => {
    const State = c.object({ stock: c.object({ cap: c.int64(), used: c.int64() }).refine("within capacity", s => s.used.$lte(s.cap)), phase: c.enum(["open", "closed"]) });
    const machine = c.machine("nested contract", { state: State, command: c.enum(["add", "close"]), initial: [{ stock: { cap: 10n, used: 0n }, phase: "open" }],
      update: (state, command) => ({ state: {
        phase: c.choose(command.$eq("close"), "closed", state.phase),
        stock: { cap: state.stock.cap, used: c.choose(state.stock.used.$lt(state.stock.cap).$and(state.phase.$eq("open")).$and(command.$eq("add")), c.arithmetic("add", state.stock.used, 1n), state.stock.used) },
      } }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("does not erase null emitted-command lists, which the runtime refuses", async () => {
    const machine = c.machine("bad command list", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state, commands: null }) as never });
    const spec = v.specifyMachine(machine);
    expect((await v.proveMachine(spec, smt)).status).toBe("undetermined");
    expect((await v.proveMachine(spec, noLean)).status).toBe("undetermined");
  });

  it("the explicit SMT backend refuses constructs outside its fragment rather than silently switching engines", async () => {
    const State = c.array(c.int().min(0).max(2)).max(2);
    const machine = c.machine("array", { state: State, command: c.boolean(), initial: [[]], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("outside the typed SMT fragment") });
  });

  it("does not narrow the hypotheses with arithmetic in a short-circuited rule", async () => {
    const atMax = Number.MAX_SAFE_INTEGER;
    const machine = c.machine("short circuit", { state: c.int(), command: c.boolean(), initial: [0],
      update: state => ({ state: state.$plus(1) }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<number>("guarded", state => state.$eq(atMax).$or(state.$plus(1).$gt(0)))] });
    // Avoid the dispatcher's preliminary search: test the symbolic lowering itself.
    expect(await proveMachineSmt(spec, 30000, z3)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  });

  it("selects native Z3 through the isolated CLI", async () => {
    const path = fileURLToPath(new URL("../examples/open-machine.spec.ts", import.meta.url));
    const result = await runIsolated(["prove-machine", path, "--backend", "smt", "--z3", z3!, "--json"], 15000);
    expect(result.exitCode).toBe(0);
    const stdout = result.logs.filter(log => log.stream === "stdout").map(log => log.message).join("\n");
    expect(JSON.parse(stdout)).toMatchObject([{ name: "open counter", status: "proved", engine: "smt" }]);
  }, 20000);

  it("refuses transitions whose structural equality could distinguish signed zero", async () => {
    const machine = c.machine("zero", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
    const spec = v.specifyMachine(machine, { transitions: [c.transition<number>("unchanged", (before, after) => before.$eq(after))] });
    expect(await proveMachineSmt(spec, 30000, z3)).toBeUndefined();
  });
});

describe("SMT opt-in and fail-closed execution", () => {
  it("reports missing native Z3 as undetermined and never falls back to Lean", async () => {
    const machine = c.machine("open", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(machine), { backend: "smt", z3: "/nonexistent/z3" }))
      .toMatchObject({ status: "undetermined", reason: expect.stringContaining("Z3 could not complete") });
  });
  it("does not require Z3 for the default finite proof", async () => {
    const machine = c.machine("finite", { state: c.boolean(), command: c.boolean(), initial: [false], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(machine), noLean)).toMatchObject({ status: "proved", engine: "manyan" });
  });
  it.skipIf(process.platform === "win32")("rejects malformed solver output, nonzero exit and timeout", async () => {
    const dir = await mkdtemp(join(tmpdir(), "chisel-z3-test-"));
    try {
      const binary = join(dir, "z3");
      for (const body of ["printf 'unsat\\nextra\\n'", "printf 'unsat\\n'; echo error >&2", "printf 'unsat\\n'; exit 1", "while true; do :; done"]) {
        await writeFile(binary, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
        await expect(executeZ3({ binary, query: "(assert true)", timeout: 80 })).rejects.toThrow();
      }
    } finally { await rm(dir, { recursive: true, force: true }); }
  });
  it.skipIf(process.platform === "win32")("kills the native solver when the isolated CLI is cancelled", async () => {
    const dir = await mkdtemp(join(tmpdir(), "chisel-z3-isolation-"));
    try {
      const binary = join(dir, "z3");
      const marker = join(dir, "pid");
      await writeFile(binary, `#!/bin/sh\nprintf '%s' "$$" > "${marker}"\nwhile true; do :; done\n`, { mode: 0o755 });
      const path = fileURLToPath(new URL("../examples/open-machine.spec.ts", import.meta.url));
      const result = await runIsolated(["prove-machine", path, "--backend", "smt", "--z3", binary, "--timeout", "30000"], 5000);
      expect(result.error).toContain("worker was terminated");
      const pid = Number(await readFile(marker, "utf8"));
      expect(() => process.kill(pid, 0)).toThrow();
    } finally { await rm(dir, { recursive: true, force: true }); }
  }, 15000);

});
