import { describe, expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { collisionBound, fingerprint, stateKeys } from "../src/state-key.js";
import { deepEqual } from "../src/equal.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

const Counter = c.int().min(0).max(40);
const counter = (limit: number, invariants: readonly c.Invariant[] = [], extra: Parameters<typeof v.specifyMachine>[1] = {}) => v.specifyMachine(
  c.machine("counter", { state: Counter, command: c.enum(["inc", "reset"] as const), initial: [0],
    update: (state, command) => ({ state: c.choose<number>(command.$eq("reset"), 0, c.choose<number>(state.$lt(limit), state.$plus(1), state)) }) }),
  { invariants, ...extra });

// A deploy flow: a table of flags, one step sets one flag.
const Flags = c.object({ created: c.boolean(), seeded: c.boolean(), deployed: c.boolean() });
const Tables = c.object({ users: Flags, orders: Flags });
const flagMachine = () => c.machine("deploy", {
  state: Tables, command: c.object({ table: c.enum(["users", "orders"] as const), flag: c.enum(["created", "seeded", "deployed"] as const) }),
  initial: [{ users: { created: false, seeded: false, deployed: false }, orders: { created: false, seeded: false, deployed: false } }],
  update: (state, command) => ({ state: Object.fromEntries((["users", "orders"] as const).map(table => [table, Object.fromEntries((["created", "seeded", "deployed"] as const).map(flag =>
    [flag, c.choose<boolean>(command.table.$eq(table).$and(command.flag.$eq(flag)), true, state[table][flag])]))])) as never }),
});

describe("the key of a state", () => {
  const plain = [true, false, null, 0, 1, -3.5, 1e21, "", "a\"b\\c", "5n", [], [1, [2, "x"]], {}, { a: true }, { a: { b: [] } }, { a: 1, b: "x" }, { b: "x", a: 1 }, [{ a: true }, { a: false }], { "a.b": 1 }, { a: { b: 1 } }];
  it("reads back to a state deepEqual to it, for plain data", () => {
    const keys = stateKeys();
    for (const value of plain) {
      const made = keys.of(value);
      expect(made.plain).toBe(true);
      expect(deepEqual(keys.decode(made.key), value)).toBe(true);
    }
  });
  it("is one for two plain states exactly when deepEqual takes them as equal (key order aside)", () => {
    const keys = stateKeys();
    for (const left of plain) for (const right of plain) {
      const same = keys.of(left).key === keys.of(right).key;
      expect(same).toBe(JSON.stringify(left) === JSON.stringify(right));
      if (same) expect(deepEqual(left, right)).toBe(true);
    }
  });
  it("keeps what JSON cannot tell apart apart, by leaving it to deepEqual", () => {
    const keys = stateKeys();
    for (const value of [5n, "5n", -0, 0, NaN, null, undefined, new Date(0), [undefined], { a: undefined }, Object.create(null), new Map()]) {
      expect(keys.of(value).plain).toBe(value === "5n" || Object.is(value, 0) || value === null);
    }
    expect(keys.of("5n").key).not.toBe(keys.of(5n).key);
    // What JSON writes alike but deepEqual tells apart keeps different texts, as a search that hashes only the text needs.
    const texts = [{ n: 0n, xs: [undefined] }, { n: 0n, xs: ["\u0001undefined"] }, { a: undefined }, { b: undefined }, {}, [undefined], [null], { n: 5n }, { n: "5n" }, { n: NaN }, { n: null }, { n: Infinity }, { n: -Infinity }, { n: -0 }];
    expect(new Set(texts.map(value => keys.of(value).key)).size).toBe(texts.length);
  });
  it("restores a field named __proto__ as an own property", () => {
    const keys = stateKeys();
    const record = JSON.parse('{"__proto__":1,"a":2}');
    const read = keys.decode(keys.of(record).key) as Record<string, unknown>;
    expect(Object.keys(read)).toStrictEqual(["__proto__", "a"]);
    expect(deepEqual(read, record)).toBe(true);
  });
  it("writes the key names once", () => {
    const keys = stateKeys();
    const one = keys.of({ users: { created: true, seeded: false }, orders: { created: true, seeded: false } }).key;
    expect(one.length).toBeLessThan(JSON.stringify({ users: { created: true, seeded: false }, orders: { created: true, seeded: false } }).length / 3);
  });
  it("stays exact past the table of shapes", () => {
    const keys = stateKeys();
    const records = Array.from({ length: 5000 }, (_, index) => ({ [`k${index}`]: index }));
    for (const record of records) expect(deepEqual(keys.decode(keys.of(record).key), record)).toBe(true);
    expect(new Set(records.map(record => keys.of(record).key)).size).toBe(5000);
  });
  it("fingerprints to 128 bits that differ with the text", () => {
    expect(fingerprint("a")).toHaveLength(8);
    expect(fingerprint("a")).not.toBe(fingerprint("b"));
    expect(fingerprint("a")).toBe(fingerprint("a"));
    expect(collisionBound(1e9)).toBeLessThan(1e-20);
  });
});

describe("maxMemory", () => {
  it("answers undetermined with the states reached instead of running on, once the heap is past it", () => {
    const report = v.checkMachine(counter(40), { maxMemory: 1 });
    expect(report.status).toBe("undetermined");
    expect(report.states).toBe(1);
    expect(report.reason).toMatch(/^Reached maxMemory \(1 bytes, \d+ in use\) after reaching 1 states, 1 of them not yet expanded$/);
  });
  it("reads the bound in the middle of a state with many commands, not only between states", () => {
    const wide = v.specifyMachine(c.machine("wide", { state: c.int().min(0).max(5), command: c.int().min(0).max(1500), initial: [0],
      update: state => ({ state: c.choose<number>(state.$lt(5), state.$plus(1), state) }) }));
    let calls = 0;
    const spy = vi.spyOn(process, "memoryUsage").mockImplementation((() => ({ heapUsed: ++calls < 3 ? 0 : 1e12 })) as never);
    try {
      const report = v.checkMachine(wide, { maxMemory: 1000 });
      expect(report).toMatchObject({ status: "undetermined", states: 2, transitions: 1024 });
      expect(report.reason).toContain("Reached maxMemory (1000 bytes");
    } finally { spy.mockRestore(); }
  });
  it("leaves the answer as it was while the heap stays under it", () => {
    const plain = v.checkMachine(counter(40));
    expect(v.checkMachine(counter(40), { maxMemory: 2 ** 40 })).toStrictEqual(plain);
    expect(plain).toMatchObject({ status: "held", states: 41 });
  });
  it("does not hide a violation found before it", () => {
    const broken = counter(40, [c.invariant<number>("below three", state => state.$lt(3))]);
    expect(v.checkMachine(broken, { maxMemory: 2 ** 40 })).toStrictEqual(v.checkMachine(broken));
  });
  it("refuses a bound that is no positive safe integer", () => {
    expect(() => v.checkMachine(counter(3), { maxMemory: 0 })).toThrow("maxMemory must be a positive safe integer");
  });
});

describe("a counterexample, rebuilt from the commands", () => {
  it("is the shortest run with every step, as it was when each state kept its own", () => {
    const report = v.checkMachine(counter(40, [c.invariant<number>("below 25", state => state.$lt(25))]));
    expect(report.status).toBe("broken");
    const trace = report.counterexample!;
    expect(trace.commands).toStrictEqual(Array.from({ length: 25 }, () => "inc"));
    expect(trace.steps.map(step => [step.before, step.after])).toStrictEqual(Array.from({ length: 25 }, (_, index) => [index, index + 1]));
    expect(trace.reason).toBe("Invariant below 25 failed");
  });
  it("names the outcome a failing effect took, which only the same tape reaches again", () => {
    const Shop = c.object({ reserved: c.boolean(), charged: c.boolean() });
    const shop = c.machine("shop", { state: Shop, command: c.enum(["go"] as const), initial: [{ reserved: false, charged: false }],
      update: state => ({ effects: [
        c.effect<{ reserved: boolean; charged: boolean }>("reserve", { reserved: true, charged: state.charged }, { failure: state }),
        c.effect<{ reserved: boolean; charged: boolean }>("charge", { reserved: true, charged: true }, { failure: { reserved: true, charged: false } }),
      ] }) });
    const report = v.checkMachine(v.specifyMachine(shop, { crashes: true, invariants: [c.invariant<{ reserved: boolean; charged: boolean }>("paid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)))] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual(["go"]);
    expect(report.counterexample!.steps).toHaveLength(1);
    expect(report.counterexample!.reason).toMatch(/^Invariant paid failed after/);
  });
  it("is the same through two steps of a machine that emits commands", () => {
    const report = v.checkMachine(v.specifyMachine(flagMachine(), { invariants: [c.invariant<c.Infer<typeof Tables>>("not both", state => state.users.deployed.$eq(true).$and(state.orders.deployed.$eq(true)).$not())] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toHaveLength(2);
    expect(report.counterexample!.steps.map(step => step.after).at(-1)).toMatchObject({ users: { deployed: true }, orders: { deployed: true } });
  });
});

describe("fingerprint", () => {
  const specification = () => v.specifyMachine(flagMachine(), { invariants: [c.invariant<c.Infer<typeof Tables>>("fine", state => state.users.created.$eq(true).$or(state.users.created.$eq(false)))] });
  it("visits the same states and says the answer is probabilistic", () => {
    const exact = v.checkMachine(specification());
    const hashed = v.checkMachine(specification(), { fingerprint: true });
    expect(exact).toMatchObject({ status: "held", states: 64 });
    expect(hashed).toMatchObject({ status: "held", states: 64, transitions: exact.transitions, fingerprint: { bits: 128 } });
    expect(hashed.fingerprint!.collisionBound).toBe(collisionBound(hashed.states + hashed.transitions));
    expect("fingerprint" in exact).toBe(false);
  });
  it("finds the same counterexample", () => {
    const broken = v.specifyMachine(flagMachine(), { invariants: [c.invariant<c.Infer<typeof Tables>>("not both", state => state.users.deployed.$eq(true).$and(state.orders.deployed.$eq(true)).$not())] });
    const { fingerprint: _note, ...hashed } = v.checkMachine(broken, { fingerprint: true });
    expect(hashed).toStrictEqual(v.checkMachine(broken));
  });
  it("keeps a reach goal's shortest trace", () => {
    const goal = [v.reach<c.Infer<typeof Tables>>("both", state => state.users.deployed.$eq(true).$and(state.orders.deployed.$eq(true)))];
    const hashed = v.checkMachine(v.specifyMachine(flagMachine(), { reaches: goal }), { fingerprint: true });
    expect(hashed.reached).toMatchObject([{ status: "reached", trace: { commands: [{}, {}] } }]);
  });
  it("is refused with liveness, whose graph needs the states", () => {
    const live = counter(3, [], { liveness: [v.eventually<number>("three", state => state.$eq(3))] });
    expect(() => v.checkMachine(live, { fingerprint: true })).toThrow("cannot be checked with fingerprint");
  });
});

describe("model-check --max-memory and --fingerprint", () => {
  const file = resolve(import.meta.dirname, "fixtures/stuck.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, ...argv], { captureLogs: true });
  const output = (result: Awaited<ReturnType<typeof run>>) => result.logs.entries.map(entry => String(entry.message)).join("\n");
  it("stops past the memory bound with undetermined and the states reached", async () => {
    const plain = await run("--max-memory", "0.000001");
    expect(output(plain)).toMatch(/undetermined \(\d+ states, \d+ transitions\)/);
    expect(output(plain)).toContain("Reached maxMemory");
    expect(plain.exitCode).toBe(1);
  });
  it("prints that a fingerprint answer is probabilistic and carries the bound in the JSON", async () => {
    const result = await run("--fingerprint", "--json");
    expect(JSON.parse(output(result))).toMatchObject([{ fingerprint: { bits: 128 } }]);
    expect(output(await run("--fingerprint"))).toContain("probabilistic: states are kept as 128-bit hashes");
  });
  it("refuses both with the TLA+ engine and with --simulate", async () => {
    expect((await run("--fingerprint", "--engine", "tla")).exitCode).toBe(1);
    expect((await run("--max-memory", "10", "--simulate")).exitCode).toBe(1);
  });
});
