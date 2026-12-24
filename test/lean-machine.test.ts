import { spawnSync } from "node:child_process";
import { chmodSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { beforeAll, describe, expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";

beforeAll(() => {
  vi.stubEnv("CHISEL_Z3", undefined);
  return () => { vi.unstubAllEnvs(); };
});

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 120_000);
const nowhere = { lean: "/nonexistent/lean" };

// Ten trillion values: past every `domainLimit` (so `checkMachine` cannot enumerate the state space) and past the old proof backend’s 32-bit literal limit.
const LIMIT = 10_000_000_000_000;
const stock = (guard: number) => c.machine("stock", {
  state: c.int().min(0).max(LIMIT), command: c.boolean(), initial: [0],
  update: state => ({ state: c.choose(state.$lt(guard), state.$plus(1), state) }),
});
const below = (bound: number) => c.invariant<number>(`at most ${bound}`, state => state.$lte(bound));

describe("proveMachine with the Lean backend", () => {
  withLean("proves an invariant for all signed 64-bit states, without enumeration", async () => {
    const min = -9223372036854775808n, max = 9223372036854775807n;
    const State = c.object({ n: c.int64().min(min).max(max) });
    const machine = c.machine("wide counter", { state: State, command: c.boolean(), initial: [{ n: min }],
      update: s => ({ state: { n: c.choose(s.n.$lt(max), c.arithmetic("add", s.n, 1n), s.n) } }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("bounded", s => s.n.$lte(max))] });
    expect((await v.proveMachine(spec, { backend: "lean", lean })).status).toBe("proved");
    expect(await v.proveMachine(spec, { lean })).toMatchObject({ status: "proved", engine: "lean" });
  });

  withLean("proves an initial sum case with omitted fields", async () => {
    const State = c.object({ count: c.int().min(0), payment: c.variants("kind", {
      none: c.object({}), card: c.object({ limit: c.int().min(0), used: c.int().min(0) }),
    }) });
    const machine = c.machine("sum written", { state: State, command: c.enum(["go"] as const),
      initial: [{ count: 0, payment: { kind: "none" as const } }],
      update: s => ({ state: { count: s.count, payment: { kind: "card" as const, limit: 5, used: 2 } } }) });
    expect(await v.proveMachine(v.specifyMachine(machine, {
      invariants: [c.invariant<c.Infer<typeof State>>("nonnegative", s => s.count.$gte(0))],
    }), { backend: "lean", lean })).toMatchObject({ status: "proved" });
  });

  withLean("proves an initial state with an omitted optional field", async () => {
    const State = c.object({ phase: c.enum(["open", "closed"] as const), note: c.enum(["a"] as const).optional() });
    const machine = c.machine("optional dropped", { state: State, command: c.enum(["close"] as const),
      initial: [{ phase: "open" as const, note: "a" as const }, { phase: "open" as const }],
      update: () => ({ state: { phase: "closed" as const } }) });
    expect(await v.proveMachine(v.specifyMachine(machine, {
      invariants: [c.invariant<c.Infer<typeof State>>("phase", s => s.phase.$eq("open").$or(s.phase.$eq("closed")))],
    }), { backend: "lean", lean })).toMatchObject({ status: "proved" });
  });

  withLean("proves a record inequality with all optional fields", async () => {
    const State = c.object({ a: c.int().min(0).max(1).optional(), b: c.boolean().optional() });
    type Value = c.Infer<typeof State>;
    const machine = c.machine("all optional", { state: State, command: c.boolean(),
      initial: [{}, { a: 0 }], update: (_s, command) => ({
        state: c.choose((command as never as { $eq(value: boolean): never }).$eq(true), { b: true }, {}),
      }) as never });
    const spec = v.specifyMachine(machine, { invariants: [
      c.invariant<Value>("not a", s => (s as never as { $ne(value: unknown): never }).$ne({ a: 1 })),
    ] });
    expect(await v.proveMachine(spec, { backend: "lean", lean })).toMatchObject({ status: "proved" });
  });

  withLean("proves an invariant of an int field over ten trillion values without enumerating them", async () => {
    const specification = v.specifyMachine(stock(LIMIT), { invariants: [below(LIMIT)] });
    expect(v.checkMachine(specification).status).toBe("undetermined");
    expect(await v.proveMachine(specification, nowhere)).toMatchObject({ status: "undetermined" });
    expect(await v.proveMachine(specification, { lean })).toMatchObject({ status: "proved", engine: "lean" });
    const proof = await v.proveMachine(specification, { backend: "lean", lean });
    expect(proof).toMatchObject({ status: "proved", backend: "lean" });
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands", `at most ${LIMIT}`]);
    expect(proof.obligations.every(item => item.status === "proved")).toBe(true);
    if (proof.status === "proved") expect(proof.axioms.every(axiom => ["propext", "Classical.choice", "Quot.sound"].includes(axiom))).toBe(true);
  });

  it("is broken, with the trace, where the invariant is violated, and asks Lean nothing", async () => {
    const proof = await v.proveMachine(v.specifyMachine(stock(LIMIT), { invariants: [below(10)] }), { backend: "lean", ...nowhere });
    expect(proof.status).toBe("broken");
    if (proof.status !== "broken") return;
    expect(proof.counterexample.commands).toHaveLength(11);
    expect(proof.reason).toBe("Invariant at most 10 failed");
  });

  withLean("proves the order machine's invariant, a transition and the preconditions", async () => {
    const approved = (state: c.TermOf<c.Infer<typeof orderMachine.state>>) => state.phase.$eq("approved");
    const specification = v.specifyMachine(orderMachine, {
      invariants: [c.invariant<c.Infer<typeof orderMachine.state>>("received within ordered", state => state.received.$lte(state.ordered))],
      transitions: [c.transition<c.Infer<typeof orderMachine.state>>("received never drops", (before, after) => after.received.$gte(before.received))],
      requires: { allocate: approved },
    });
    const proof = await v.proveMachine(specification, { backend: "lean", lean });
    expect(proof.obligations.map(item => `${item.name}: ${item.status}`)).toStrictEqual([
      "initial: proved", "state contract: proved", "emitted commands: proved", "received within ordered: proved", "received never drops: proved",
      "allocate precondition allows the change: proved", "allocate precondition forces the change: proved",
    ]);
    expect(proof.status).toBe("proved");
  });

  withLean("is undetermined, naming the obligation, where the state contract cannot be kept", async () => {
    const Account = c.object({ balance: c.int().min(0) });
    const declaration = c.machine("account", { state: Account, command: c.int().min(1), initial: [{ balance: 0 }],
      update: (state, amount) => ({ state: { balance: state.balance.$plus(amount) } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof Account>>("non-negative", state => state.balance.$gte(0))] }), { backend: "lean", lean, search: false });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.find(item => item.name === "state contract")).toMatchObject({ status: "undetermined" });
    expect(proof.obligations.find(item => item.name === "non-negative")).toMatchObject({ status: "proved" });
    if (proof.status === "undetermined") expect(proof.reason).toMatch(/^state contract: /);
  });

  withLean("is undetermined at an invariant that is true of every reachable state but not inductive, naming it", async () => {
    // From 0 in steps of 2 the state is never 3, but 1 (which satisfies "not 3") steps to 3.
    const declaration = c.machine("evens", { state: c.int().min(0).max(10), command: c.boolean(), initial: [0],
      update: state => ({ state: c.choose(state.$lte(8), state.$plus(2), state) }) });
    const specification = v.specifyMachine(declaration, { invariants: [c.invariant<number>("never three", state => state.$ne(3))] });
    expect(v.checkMachine(specification).status).toBe("held");
    const proof = await v.proveMachine(specification, { backend: "lean", lean });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.filter(item => item.status === "undetermined").map(item => item.name)).toStrictEqual(["never three"]);
  });

  describe("the counterexample to induction", () => {
    // From 0 in steps of 2 the state is never 3, but 1 (which satisfies "not 3") steps to 3.
    const evens = () => c.machine("evens", { state: c.int().min(0).max(10), command: c.boolean(), initial: [0],
      update: state => ({ state: c.choose(state.$lte(8), state.$plus(2), state) }) });
    const notThree = c.invariant<number>("never three", state => state.$ne(3));

    it("carries a state that satisfies every invariant, a command, and the state it ends in, marked not reached", async () => {
      const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree] }), { backend: "lean", ...nowhere });
      expect(proof.status).toBe("undetermined");
      if (proof.status !== "undetermined") return;
      expect(proof.induction).toMatchObject({ invariant: "never three", state: 1, next: 3, reached: false });
      expect(proof.induction?.reason).toMatch(/strengthening|strengthen/);
    });

    it("is not given where the invariant is already inductive", async () => {
      const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree, c.invariant<number>("never one", state => state.$ne(1))] }), { backend: "lean", ...nowhere });
      expect(proof.status).toBe("undetermined");
      if (proof.status === "undetermined") expect(proof.induction).toBeUndefined();
    });

    it("says the state is not known to be reached where the bounded search was skipped", async () => {
      const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree] }), { backend: "lean", search: false, ...nowhere });
      if (proof.status !== "undetermined") throw new Error(proof.status);
      expect(proof.induction).toMatchObject({ state: 1, reached: "unknown" });
    });

    withLean("is proved once the invariant is strengthened by one more", async () => {
      const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree, c.invariant<number>("never one", state => state.$ne(1))] }), { backend: "lean", lean });
      expect(proof.status).toBe("proved");
    });
  });

  withLean("reads emitted commands written as a choice between lists", async () => {
    const Command = c.variants("type", { tick: c.object({}), tock: c.object({}) });
    const declaration = c.machine("ticker", { state: c.int().min(0).max(5), command: Command, initial: [0],
      update: (state: c.TermOf<number>) => ({ state: c.choose(state.$lt(5), state.$plus(1), state), commands: c.choose(state.$lt(5), [{ type: "tock" as const }], []) }) } as never);
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<number>("small", state => state.$lte(5))] }), { backend: "lean", lean });
    expect(proof.obligations.find(item => item.name === "emitted commands")?.status).toBe("proved");
    expect(proof.status).toBe("proved");
  });

  it("falls back to four parallel runs for a concurrency that is not a positive integer", async () => {
    const proof = await v.proveMachine(v.specifyMachine(stock(LIMIT), { invariants: [below(LIMIT)] }), { backend: "lean", concurrency: Number.NaN, ...nowhere });
    expect(proof.obligations).toHaveLength(4);
  });

  it("is undetermined, never proved, where there is no lean", async () => {
    const proof = await v.proveMachine(v.specifyMachine(stock(LIMIT), { invariants: [below(LIMIT)] }), { backend: "lean", ...nowhere });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands", `at most ${LIMIT}`]);
    expect(proof.obligations.every(item => item.status === "undetermined" && /no lean executable/.test(item.reason ?? ""))).toBe(true);
  });

  it("never reports proved on a sorry or on an axiom beyond Lean's standard ones", async () => {
    const dir = mkdtempSync(join(tmpdir(), "chisel-lean-"));
    const fake = (name: string, axioms: string) => {
      const path = join(dir, name);
      writeFileSync(path, `#!/bin/sh\ncat >/dev/null\necho "'t' depends on axioms: [${axioms}]"\n`);
      chmodSync(path, 0o755);
      return path;
    };
    const specification = v.specifyMachine(stock(LIMIT), { invariants: [below(LIMIT)] });
    const sorry = await v.proveMachine(specification, { backend: "lean", lean: fake("sorry", "propext, sorryAx") });
    expect(sorry.status).toBe("undetermined");
    expect(sorry.obligations.every(item => /sorry/.test(item.reason ?? ""))).toBe(true);
    const native = await v.proveMachine(specification, { backend: "lean", lean: fake("native", "propext, Lean.ofReduceBool") });
    expect(native.status).toBe("undetermined");
    expect(native.obligations.every(item => /Lean.ofReduceBool/.test(item.reason ?? ""))).toBe(true);
    const standard = await v.proveMachine(specification, { backend: "lean", lean: fake("standard", "propext, Classical.choice, Quot.sound") });
    expect(standard.status).toBe("proved");
  });

  it("names what the translation does not read, per obligation, instead of proving it", async () => {
    // A command with effects is read now: with no `lean` the obligation is undetermined for that, not for want of a translation.
    const declaration = c.machine("effectful", { state: c.int().min(0).max(3), command: c.boolean(), initial: [0],
      update: (state: c.TermOf<number>) => ({ effects: [c.effect("write", state.$plus(1))] }) } as never);
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<number>("small", state => state.$lte(3))] }), { backend: "lean", ...nowhere, search: false });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.find(item => item.name === "small")?.reason).toMatch(/no lean executable was found/);
  });

  it("states each obligation as a theorem over the schema's values", async () => {
    const proof = await v.proveMachine(v.specifyMachine(stock(LIMIT), { invariants: [below(LIMIT)] }), { backend: "lean", ...nowhere });
    const source = proof.obligations.find(item => item.name === `at most ${LIMIT}`)?.source ?? "";
    expect(source).toContain("(«v_state» : Int)");
    expect(source).toContain("(h0 : («v_state» ≥ 0))");
    expect(source).toContain(`(h1 : («v_state» ≤ ${LIMIT}))`);
    expect(source).toContain(`(if («v_state» < ${LIMIT}) then (1 * «v_state» + 1) else «v_state»))`);
    expect(source).toContain("theorem invariant ");
    expect(source).toContain("#print axioms");
    expect(source).not.toContain("sorry");
  });
});
