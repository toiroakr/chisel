import { describe, expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

import { proveMachineSmt, executeZ3 } from "../src/smt-machine.js";
import * as smtModule from "../src/smt-machine.js";
import * as z3Download from "../src/z3-download.js";
import { mkdtemp, readFile, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { checks } from "../src/world.js";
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

  it("uses CHISEL_Z3 for optional rows and still refuses an unsafe intermediate number", async () => {
    vi.stubEnv("CHISEL_Z3", z3);
    try {
      const state = c.object({ rows: c.array(c.object({ n: c.int().optional() })).max(3) });
      const copy = c.machine("optional rows", { state, command: c.boolean(), initial: [{ rows: [{}] }],
        update: s => ({ state: { rows: s.rows } }) });
      expect(await v.proveMachine(v.specifyMachine(copy), noLean)).toMatchObject({ status: "proved", engine: "smt" });
      const unsafe = c.machine("unsafe intermediate", { state: c.int(), command: c.boolean(), initial: [1],
        update: s => ({ state: c.arithmetic("subtract", c.arithmetic("multiply", s, 2), s) }) });
      expect(await v.proveMachine(v.specifyMachine(unsafe), noLean)).toMatchObject({
        status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat"),
      });
    } finally { vi.unstubAllEnvs(); }
  }, 30_000);

  it("auto selects configured Z3 only after finite Manyan", async () => {
    const machine = c.machine("open auto", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state: c.choose(state.$lt(max), c.arithmetic("add", state, 1n), state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), { backend: "auto", z3: z3!, ...noLean })).toMatchObject({ status: "proved", engine: "smt" });
    const finite = c.machine("finite auto", { state: c.boolean(), command: c.boolean(), initial: [false], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(finite), { backend: "auto", z3: z3!, ...noLean })).toMatchObject({ status: "proved", engine: "manyan" });
  }, 30_000);

  it("auto does not override a configured SMT counterexample with another engine", async () => {
    const machine = c.machine("wide auto unsafe", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state: c.arithmetic("add", state, 1n) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), { backend: "auto", z3: z3!, ...noLean })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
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

  it("proves bounded arrays over the full int64 element domain and array quantifiers", async () => {
    const Items = c.array(c.int64().min(0n)).max(3);
    const machine = c.machine("bounded array", { state: c.object({ xs: Items }), command: c.object({ ys: Items }), initial: [{ xs: [0n] }],
      update: (state, command) => ({ state: { xs: c.choose(command.ys.$length().$gt(0), command.ys, state.xs) } }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<{ xs: readonly bigint[] }>("nonnegative", state => state.xs.$all(item => item.$gte(0n)))] });
    expect(await v.proveMachine(spec, smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("rejects a too-long array or an invalid element", async () => {
    const Items = c.array(c.int64().min(0n)).max(2);
    for (const xs of [[0n, 1n, 2n], [-1n]]) {
      const machine = c.machine("bad array", { state: Items, command: c.boolean(), initial: [[0n]], update: () => ({ state: xs }) });
      expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
    }
  }, 30_000);

  it("does not narrow array hypotheses by evaluating absent elements", async () => {
    const Items = c.array(c.int()).max(2);
    const machine = c.machine("array empty", { state: Items, command: c.boolean(), initial: [[]],
      update: () => ({ state: [Number.MAX_SAFE_INTEGER] }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<readonly number[]>("safe sums", state => state.$all(n => n.$plus(1).$gt(0)))] });
    expect(await v.proveMachine(spec, smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("safe sums: Z3 returned sat") });
  }, 30_000);

  it("proves tagged commands with shared payload keys and tag-specific contracts", async () => {
    const Command = c.variants("type", { add: c.object({ n: c.int64().min(1n) }), stop: c.object({ n: c.int64().min(0n) }) });
    const machine = c.machine("tagged", { state: c.int64().min(0n), command: Command, initial: [0n],
      update: (state, command) => ({ state: c.choose(command.type.$eq("add"), command.n, state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("refuses shared variant arrays whose first alternative could underapproximate another", async () => {
    const Command = c.variants("type", { a: c.object({ xs: c.array(c.int64()).max(1) }), b: c.object({ xs: c.array(c.int64()).max(3) }) });
    const machine = c.machine("mixed capacities", { state: c.array(c.int64()).max(1), command: Command, initial: [[]], update: (_state, command) => ({ state: command.xs }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("outside the typed SMT fragment") });
  }, 30_000);

  it("the explicit SMT backend refuses constructs outside its fragment rather than silently switching engines", async () => {
    const State = c.array(c.int().min(0).max(2));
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

  it("checks a transition on changed steps and both sides of a tagged precondition", async () => {
    const Command = c.variants("type", { raise: c.object({ to: c.int64() }), idle: c.object({}) });
    const machine = c.machine("raise", { state: c.int64(), command: Command, initial: [min],
      update: (state, command) => c.matchValue(Command, command, {
        raise: input => ({ state: c.choose(state.$lt(input.to), input.to, state) }),
        idle: () => ({ state }),
      }) });
    const spec = v.specifyMachine(machine, {
      transitions: [c.transition<bigint>("increases", (before, after) => after.$gt(before))],
      requires: { raise: (state, command) => state.$lt(command.to), idle: () => false },
    });
    const proof = await v.proveMachine(spec, smt);
    expect(proof).toMatchObject({ status: "proved", engine: "smt" });
    expect(proof.obligations.map(item => item.name)).toContain("increases");
    expect(proof.obligations.map(item => item.name)).toContain("raise precondition allows the change");
    expect(proof.obligations.map(item => item.name)).toContain("raise precondition forces the change");
  }, 30_000);

  it("distinguishes forbidden changes from missing required changes", async () => {
    const Command = c.variants("type", { reset: c.object({}) });
    const machine = c.machine("reset", { state: c.int64(), command: Command, initial: [0n], update: () => ({ state: 0n }) });
    for (const direction of ["allows", "forces"]) {
      const spec = v.specifyMachine(machine, { requires: { reset: state => direction === "allows" ? state.$ne(1n).$and(state.$ne(0n)) : state.$gte(min) } });
      const proof = await v.proveMachine(spec, smt);
      expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining(`reset precondition ${direction} the change: Z3 returned sat`) });
    }
  }, 30_000);

  it("detects removal of an optional field while the other fields stay unchanged", async () => {
    const State = c.object({ marker: c.boolean(), value: c.int64().optional() });
    const machine = c.machine("drop", { state: State, command: c.boolean(), initial: [{ marker: false }],
      update: state => ({ state: { marker: state.marker } }) });
    const spec = v.specifyMachine(machine, { transitions: [
      c.transition<c.Infer<typeof State>>("marker changes", (before, after) => before.marker.$ne(after.marker)),
    ] });
    expect(await v.proveMachine(spec, smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("marker changes: Z3 returned sat") });
  }, 30_000);

  it("treats an out-of-range selection as absent and validates every present optional field", async () => {
    const State = c.object({ value: c.int64().min(0n).optional() });
    const command = c.object({ items: c.array(c.int64().min(0n)).max(3), index: c.int() });
    const pick = c.machine("pick", { state: State, command, initial: [{}],
      update: (_state, input) => ({ state: { value: input.items.$at(input.index) } }) });
    expect(await v.proveMachine(v.specifyMachine(pick), smt)).toMatchObject({ status: "proved", engine: "smt" });
    const required = c.machine("required", { state: c.int64(), command, initial: [0n],
      update: (_state, input) => ({ state: input.items.$at(input.index) }) });
    const invalid = c.machine("invalid", { state: State, command, initial: [{}],
      update: (state, input) => ({ state: c.choose(input.index.$eq(0), { value: -1n }, state) }) });
    const failure = { status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") };
    expect(await v.proveMachine(v.specifyMachine(required), smt)).toMatchObject(failure);
    expect(await v.proveMachine(v.specifyMachine(invalid), smt)).toMatchObject(failure);
  }, 30_000);

  it("retains exact wide intermediates and checks divisibility, nonzero divisors and destination bounds", async () => {
    const exact = c.machine("exact", { state: c.int64(), command: c.boolean(), initial: [min],
      update: state => ({ state: c.arithmetic("divide", c.arithmetic("multiply", state, -2n), -2n) }) });
    expect(await v.proveMachine(v.specifyMachine(exact), smt)).toMatchObject({ status: "proved", engine: "smt" });
    for (const divisor of [2n, 0n, -1n]) {
      const invalid = c.machine("divide", { state: c.int64(), command: c.boolean(), initial: [0n],
        update: state => ({ state: c.arithmetic("divide", state, divisor) }) });
      expect(await v.proveMachine(v.specifyMachine(invalid), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
    }
  }, 30_000);

  it("checks local contracts even when the body ignores the binding", async () => {
    const machine = c.machine("local", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: state => ({ state: c.bind<bigint, bigint>(c.int64().min(0n), state, () => state) }) });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  }, 30_000);

  it("distinguishes an unexpected undefined key from an omitted variant field", async () => {
    const Command = c.variants("type", { put: c.object({ n: c.int64() }), clear: c.object({}) });
    const machine = c.machine("extra field", { state: c.int64(), command: Command, initial: [0n],
      update: state => ({ state, commands: [{ type: "clear", n: undefined }] }) as never });
    expect(await v.proveMachine(v.specifyMachine(machine), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("emitted commands: Z3 returned sat") });
  }, 30_000);

  it("guards arithmetic by tag and requires safe evaluation even on a stuttering command", async () => {
    const limit = Number.MAX_SAFE_INTEGER;
    for (const bound of [limit - 1, limit]) {
      const Command = c.variants("type", { raise: c.object({ n: c.int().min(0).max(bound) }), idle: c.object({ n: c.literal(limit) }) });
      const machine = c.machine("guarded precondition", { state: c.boolean(), command: Command, initial: [false],
        update: (state, command) => ({ state: c.choose(command.type.$eq("raise"), true, state) }) });
      const spec = v.specifyMachine(machine, { requires: { raise: (state, command) => command.n.$plus(1).$gt(0).$and(state.$eq(false)) } });
      const proof = await v.proveMachine(spec, smt);
      if (bound < limit) expect(proof).toMatchObject({ status: "proved", engine: "smt" });
      else expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("raise precondition allows the change: Z3 returned sat") });
    }
  }, 30_000);

  it("guards division and refuses to round a negative, nonintegral bigint quotient", async () => {
    const guarded = c.machine("guarded division", { state: c.int64(), command: c.int64().min(0n).max(1n), initial: [min],
      update: (state, command) => ({ state: c.choose(command.$eq(0n), state, c.arithmetic("divide", state, command)) }) });
    expect(await v.proveMachine(v.specifyMachine(guarded), smt)).toMatchObject({ status: "proved", engine: "smt" });
    const rounded = c.machine("no rounding", { state: c.int64(), command: c.boolean(), initial: [0n],
      update: () => ({ state: c.arithmetic<bigint>("divide", -3n, 2n) }) });
    expect(await v.proveMachine(v.specifyMachine(rounded), smt)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  }, 30_000);

  it("checks every failure and crash endpoint while allowing transient writes", async () => {
    const safe = c.invariant<bigint>("nonnegative", n => n.$gte(0n));
    for (const [rollback, crashes] of [[true, false], [false, false], [true, true]] as const) {
      const machine = c.machine("rollback", { state: c.int64(), command: c.boolean(), initial: [0n],
        update: () => ({ effects: [
          c.effect<bigint>("open", -1n),
          c.effect<bigint>("close", 0n, rollback ? { failure: 0n } : {}),
        ] }) });
      const spec = v.specifyMachine(machine, { invariants: [safe], crashes });
      const proof = await v.proveMachine(spec, smt);
      if (rollback && !crashes) expect(proof).toMatchObject({ status: "proved", engine: "smt" });
      else expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("nonnegative: Z3 returned sat") });
    }
  }, 30_000);

  it("validates the full plan including transient writes, failure states and emitted commands", async () => {
    for (const invalid of ["transient", "failure", "emitted"]) {
      const machine = c.machine("preflight", { state: c.int64().min(0n), command: c.int64().min(0n), initial: [0n],
        update: () => ({ effects: [
          c.effect<bigint>("open", invalid === "transient" ? -1n : 0n),
          c.effect<bigint>("close", 0n, { failure: invalid === "failure" ? -1n : 0n }),
        ], commands: invalid === "emitted" ? [-1n] : [] }) });
      const goal = invalid === "emitted" ? "emitted commands" : "state contract";
      const proof = await v.proveMachine(v.specifyMachine(machine), smt);
      expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining(`${goal}: Z3 returned sat`) });
    }
  }, 30_000);

  it("allows interruption before a required write but still forbids unauthorized failure writes", async () => {
    const Command = c.variants("type", { enable: c.object({}) });
    for (const forbidden of [false, true]) {
      const machine = c.machine("enable", { state: c.boolean(), command: Command, initial: [false],
        update: () => ({ effects: [c.effect<boolean>("enable", true, forbidden ? { failure: false } : {})] }) });
      const spec = v.specifyMachine(machine, { crashes: true, requires: { enable: state => state.$eq(false) } });
      const proof = await v.proveMachine(spec, smt);
      if (forbidden) expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("enable precondition allows the change: Z3 returned sat") });
      else expect(proof).toMatchObject({ status: "proved", engine: "smt" });
    }
  }, 30_000);

  it("checks each map output contract even when the destination schema is wider", async () => {
    const machine = c.machine("map contract", { state: c.array(c.int64()).max(2), command: c.boolean(), initial: [[]],
      update: state => ({ state: c.map(c.int64(), c.int64().min(0n), state, () => -1n) }) });
    const proof = await v.proveMachine(v.specifyMachine(machine), smt);
    expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("state contract: Z3 returned sat") });
  }, 30_000);

  it("checks the selected effect list and skips unsafe writes in unselected branches", async () => {
    const machine = c.machine("effect choice", { state: c.int64(), command: c.boolean(), initial: [max],
      update: state => ({ effects: c.choose(state.$lt(max), [
        c.effect<bigint>("increment", c.arithmetic("add", state, 1n)),
      ], []) }) });
    const proof = await v.proveMachine(v.specifyMachine(machine), smt);
    expect(proof).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("checks a keyed transition over every mapped row at all command endings", async () => {
    const Item = c.object({ id: c.int64(), n: c.int64() });
    const State = c.object({ items: c.array(Item).max(2) });
    const machine = c.machine("bump", { state: State, command: c.boolean(), initial: [{ items: [{ id: 1n, n: 0n }] }],
      update: state => ({ effects: [c.effect<c.Infer<typeof State>>("write", {
        items: c.map(Item, Item, state.items, row => ({
          id: row.id, n: c.choose(row.n.$lt(max), c.arithmetic("add", row.n, 1n), row.n),
        })),
      })] }) });
    const law = c.transition<c.Infer<typeof Item>>("increases", { each: "items", by: "id" }, (before, after) => after.n.$gt(before.n));
    const spec = v.specifyMachine(machine, { transitions: [law], crashes: true });
    expect(await v.proveMachine(spec, smt)).toMatchObject({ status: "proved", engine: "smt" });
  }, 30_000);

  it("checks uniqueness at starts and endpoints, and matches by key across reordered rows", async () => {
    const Item = c.object({ id: c.int64(), n: c.int64() });
    const State = c.object({ items: c.array(Item).max(2) });
    const rows = [{ id: 0n, n: 1n }, { id: 1n, n: 2n }];
    // The duplicate writes never decrease any payload, so only the
    // uniqueness check can reject them.
    const duplicates = [{ id: 0n, n: max }, { id: 0n, n: max }];
    const reordered = [{ id: 1n, n: 1n }, { id: 0n, n: 2n }];
    const law = c.transition<c.Infer<typeof Item>>("never drops", { each: "items", by: "id" }, (before, after) => after.n.$gte(before.n));
    for (const invalid of ["initial", "write", "failure", "reordered"]) {
      const machine = c.machine("keyed", { state: State, command: c.boolean(), initial: [{ items: invalid === "initial" ? duplicates : rows }],
        update: state => ({ effects: [c.effect<c.Infer<typeof State>>("replace",
          invalid === "write" ? { items: duplicates } : invalid === "reordered" ? { items: reordered } : state,
          invalid === "failure" ? { failure: { items: duplicates } } : {})] }) });
      const goal = invalid === "initial" ? "initial" : "never drops";
      // On the reordered step both positions keep their old quantities.
      // Only pairing by id detects that id 1 lost one unit.
      const positions = c.invariant<c.Infer<typeof State>>("positions", s =>
        s.items.$at(0).n.$eq(1n).$and(s.items.$at(1).n.$eq(2n)));
      const spec = v.specifyMachine(machine, { transitions: [law], invariants: invalid === "reordered" ? [positions] : [] });
      const proof = await v.proveMachine(spec, smt);
      expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining(`${goal}: Z3 returned sat`) });
    }
  }, 30_000);
});

describe("SMT opt-in and fail-closed execution", () => {
  it("cannot use a local parse of an optional field to erase all induction hypotheses", async () => {
    const State = c.object({ ok: c.boolean(), x: c.int64().optional() });
    const narrow = c.object({ ok: c.boolean() });
    const machine = c.machine("optional input", { state: State, command: c.boolean(), initial: [{ ok: true }],
      update: () => ({ state: { ok: true, x: 1n } }) });
    const law = c.invariant<c.Infer<typeof State>>("valid", state => c.bind(narrow, state, () => true));
    const spec = v.specifyMachine(machine, { invariants: [law] });
    expect(checks(law.holds, machine.initial[0])).toBe(true);
    const next = c.runMachine(machine, machine.initial[0]!, true).state;
    expect(() => checks(law.holds, next)).toThrow(/Unexpected key/);
    expect(await proveMachineSmt(spec, 1000, smt.z3)).toBeUndefined();
  });

  it("refuses unsupported pairing keys, malformed effects and nested signed-zero distinctions", async () => {
    const Item = c.object({ id: c.int() });
    const grouped = c.machine("groups", { state: c.object({ items: c.array(Item).max(2) }), command: c.boolean(),
      initial: [{ items: [] }], update: state => ({ state }) });
    const pairs = c.transition<c.Infer<typeof Item>>("pair", { each: "items", by: "id" }, (before, after) => before.id.$eq(after.id));
    expect(await proveMachineSmt(v.specifyMachine(grouped, { transitions: [pairs] }), 1000, smt.z3)).toBeUndefined();
    const effects = c.machine("stopped", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: () => ({ effects: [{ kind: "effect", name: "first", state: true, ifUnchanged: "yes" }] }) as never });
    expect(await proveMachineSmt(v.specifyMachine(effects), 1000, smt.z3)).toBeUndefined();
    const Command = c.variants("type", { swap: c.object({}) });
    const swap = c.machine("signed zero", { state: c.object({ a: c.int(), b: c.int() }), command: Command, initial: [{ a: 0, b: -0 }],
      update: state => ({ state: { a: state.b, b: state.a } }) });
    expect(await proveMachineSmt(v.specifyMachine(swap, { requires: { swap: state => state.a.$ne(0) } }), 1000, smt.z3)).toBeUndefined();
  });

  it("refuses transitions whose structural equality could distinguish signed zero", async () => {
    const machine = c.machine("zero", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
    const spec = v.specifyMachine(machine, { transitions: [c.transition<number>("unchanged", (before, after) => before.$eq(after))] });
    expect(await proveMachineSmt(spec, 30000, z3)).toBeUndefined();
  });

  it("caps the auto SMT timeout even for invalid requested values", async () => {
    const machine = c.machine("auto timeout", { state: c.int64(), command: c.boolean(), initial: [0n], update: state => ({ state }) });
    const spec = v.specifyMachine(machine);
    const mock = vi.spyOn(smtModule, "proveMachineSmt").mockResolvedValue({ status: "proved" });
    try {
      for (const [timeoutMs, expected] of [[0, 5000], [-1, 5000], [NaN, 5000], [Infinity, 5000], [1.5, 5000], [6000, 5000], [250, 250]] as const) {
        expect(await v.proveMachine(spec, { backend: "auto", z3: "/mock/z3", timeoutMs })).toMatchObject({ status: "proved", engine: "smt" });
        expect(mock).toHaveBeenLastCalledWith(expect.anything(), expected, "/mock/z3");
      }
    } finally { mock.mockRestore(); }
  });

  it("returns on cancellation even if managed cache I/O never settles", async () => {
    const local = vi.spyOn(z3Download, "localZ3").mockResolvedValue(undefined);
    const prepare = vi.spyOn(z3Download, "prepareZ3").mockImplementation(() => new Promise(() => {}));
    try {
      const abort = new AbortController();
      const pending = executeZ3({ query: "(assert true)", timeout: 30000 }, abort.signal);
      await vi.waitFor(() => expect(prepare).toHaveBeenCalled());
      abort.abort();
      await expect(pending).rejects.toThrow();
    } finally { local.mockRestore(); prepare.mockRestore(); }
  });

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
  }, 15_000);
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
