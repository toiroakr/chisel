import { existsSync } from "node:fs";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { mutants, terms } from "../src/lift.js";
import { effect, keep, machine, set, specify } from "../src/plain.js";
import { mutationsOf } from "../src/mutate.js";
import { attach, source } from "../src/source.js";
import { Decimal } from "decimal.js";
import { checks } from "../src/world.js";

const State = c.object({ status: c.enum(["open", "paid", "shipped"]), count: c.int().min(0).max(3), note: c.object({ by: c.enum(["a", "b"]) }).optional() });
const Command = c.variants("type", { add: c.object({}), pay: c.object({ by: c.enum(["a", "b"]) }), ship: c.object({}) });
const LIMIT = 3;
const order = () => specify(machine("order", {
  state: State, command: Command, initial: [{ status: "open", count: 0 }],
  update: (state, command) => {
    switch (command.type) {
      case "add": return state.status === "open" && state.count < LIMIT ? { state: { ...state, count: state.count + 1 } } : { refused: "not open, or full" };
      case "pay": return state.status === "open" && state.count > 0 ? { state: { ...state, status: "paid", note: { by: command.by } } } : { state };
      case "ship": return state.status === "paid" ? { effects: [effect("send", { ...state, status: "shipped" })] } : { state };
    }
  },
}), {
  invariants: { "paid has items": state => state.status === "open" || state.count > 0 },
  transitions: { "a note is not dropped": (before, after) => !before.note || !!after.note },
});

// Amounts no list holds: only a proof over every value settles these.
const Account = c.object({ balance: c.int().min(0), hold: c.object({ amount: c.int().min(1) }).optional() });
const Amount = c.object({ amount: c.int().min(1).max(1_000_000) });
const account = (fee: number, odd = -1) => specify(machine("account", {
  state: Account, command: c.variants("type", { deposit: Amount, hold: Amount, capture: c.object({}) }), initial: [{ balance: 0 }],
  update: (state, command) => {
    const { hold, balance } = state;
    if (command.type === "deposit") return balance <= 1_000_000_000 ? { state: { ...state, balance: command.amount === odd ? 0 : balance + command.amount } } : { refused: "full" };
    if (command.type === "hold") return !hold && balance >= command.amount ? { state: { ...state, hold: { amount: command.amount } } } : { refused: "not enough" };
    if (!hold) return { refused: "nothing held" };
    const { hold: _, ...free } = state;
    return { state: { ...free, balance: balance - hold.amount - fee } };
  },
}), {
  invariants: { "what is held is there": state => !state.hold || state.hold.amount <= state.balance },
});

describe("a machine written with values, read as terms", () => {
  it("answers every state and command as the functions do", () => {
    const plain = order(), read = terms(plain).specification;
    for (const state of c.valuesOf(State)) {
      for (const command of c.valuesOf(Command)) expect(v.runMachineOutcomes(read.machine, state, command)).toStrictEqual(v.runMachineOutcomes(plain.machine, state, command));
      expect(checks(read.invariants[0]!.holds, state)).toBe(checks(plain.invariants[0]!.holds, state));
      for (const after of c.valuesOf(State)) expect(checks(read.transitions[0]!.holds, { before: state, after })).toBe(checks(plain.transitions[0]!.holds, { before: state, after }));
    }
  });

  it("is translated to TLA+, and checked by its model checker", async () => {
    const { specification } = terms(order());
    expect(v.toTla(specification).source).toContain(String.raw`Inv0 == ((state.status = "open") \/ (state.count > 0))`);
    const report = await v.checkMachineTla(specification);
    expect([report.status, report.validation?.status]).toStrictEqual(["held", "validated"]);
  }, 60000);

  it("is proved over values that are too many to list", async () => {
    const proof = await v.proveMachine(terms(account(0)).specification, { backend: "smt" });
    expect(proof.obligations.map(({ name, status }) => [name, status])).toStrictEqual([["initial", "proved"], ["state contract", "proved"], ["emitted commands", "proved"], ["what is held is there", "proved"]]);
    expect((await v.proveMachine(terms(account(1)).specification, { backend: "smt" })).status).not.toBe("proved");
  }, 60000);

  it.skipIf(!existsSync(process.env.CHISEL_LEAN ?? ""))("is proved by Lean", async () => {
    const proof = await v.proveMachine(terms(order()).specification, { backend: "lean" });
    expect(proof.obligations.every(item => item.status === "proved")).toBe(true);
  }, 120000);

  it("has its constants drawn", () => {
    const status = (spec: ReturnType<typeof account>) => ["1", "2", "3", "4", "5"].map(seed => v.simulateMachine(spec, { runs: 200, steps: 10, seed }).status);
    const wrong = account(0, 123_457);
    expect(status(terms(wrong).specification)).toStrictEqual(Array(5).fill("broken"));
    expect(status(wrong)).not.toContain("broken");
  });

  it("is mutated, by its terms and by its source", () => {
    expect(mutationsOf(terms(order()).specification.machine.update).length).toBeGreaterThan(10);
    const found = [...mutants(order())].map(({ description, specification }) => [description.replace(/.*\//, ""), v.checkMachine(specification).status]);
    expect(found).toContainEqual([expect.stringMatching(/^lift\.test\.ts:\d+: > becomes >= in `state\.count > 0`$/), "broken"]);
    expect(found.length).toBeGreaterThan(8);
  });

  it("refuses what it does not read, saying where", () => {
    const sum = (list: readonly number[]) => { let total = 0; do total += list.length; while (total < 3); return total; };
    const spec = specify(machine("list", { state: c.object({ items: c.array(c.int()).max(3) }), command: c.enum(["go"]), initial: [{ items: [] }],
      update: state => ({ state: { items: sum(state.items) > 3 ? [] : [...state.items, 1] } }) }), {});
    expect(() => terms(spec)).toThrow(/lift\.test\.ts:\d+: a loop whose end turns on the state, which nothing says comes within 64 turns/);
  });

  it("never runs code whose source it does not see on a value of the state", () => {
    const State = c.object({ at: c.enum(["x", "y"]) });
    const written = (at: (at: "x" | "y") => boolean) => specify(machine("unseen", { state: State, command: c.enum(["go"]), initial: [{ at: "x" }], update: state => ({ state: { at: at(state.at) ? "x" : "y" } }) }), {});
    const seen = new Set(["x"]), table = { x: true, y: false };
    for (const at of [(value: string) => JSON.stringify(value) === '"x"', (value: string) => encodeURIComponent(value) === "x", (value: string) => /x/g.test(value), (value: string) => value.replace("x", () => "y") === "y", (value: string) => new Intl.Collator().compare(value, "x") === 0]) {
      expect(() => terms(written(at))).toThrow(/lift\.test\.ts:\d+/);
    }
    for (const at of [(value: "x" | "y") => table[value], (value: string) => ["x"].includes(value), (value: string) => value in table && value !== "y",
      (value: string) => seen.has(value), (value: string) => [value].join() === "x", (value: string) => String(value) === "x", (value: string) => /x/.test(value), (value: string) => [value, "y"].indexOf("x") === 0]) {
      expect(v.checkMachine(terms(written(at)).specification).states).toBe(v.checkMachine(written(at)).states);
    }
  });

  it("refuses what would be run once for both sides of a choice, or compares by identity", () => {
    const S = c.object({ on: c.boolean(), n: c.int().min(0).max(3), price: c.decimal(2), note: c.object({ by: c.string() }).optional() });
    const reading = (update: (state: any) => unknown) => () => terms(specify(machine("odd", { state: S, command: c.enum(["go"]), initial: [{ on: true, n: 0, price: new Decimal("1") }], update: update as never }), {}));
    expect(reading(state => { const out: number[] = [], same = out; if (state.on) out.push(1); return { state: { ...state, n: same.length } }; })).toThrow("out changed in place, after or while something else holds it");
    expect(reading(state => ({ state: { ...state, n: [1, 2].flatMap(n => state.on ? [n] : []).length } }))).not.toThrow();
    expect(reading(state => ({ state: { ...state, on: state.price === new Decimal("1") } }))).toThrow(/NewExpression|compares two objects by identity/);
    expect(reading(state => ({ state: { ...state, on: state.price === state.price } }))).toThrow("compares two objects by identity");
    expect(reading(state => ({ state: { ...state, n: Math.random() > 2 ? 1 : 0 } }))).toThrow("random, which answers otherwise each time");
    expect(reading(state => ({ state: { ...state, ...{ note: state.on ? undefined : { by: "a" } } } }))).toThrow("a field that may be undefined spread over one that has the field");
    expect(reading(state => { let n = 0; for (const one of [1, 2]) n += one; return { state: { ...state, n } }; })).not.toThrow();
  });

  it("reads goals, preconditions and terminal states, and what none of the functions may throw for", () => {
    const spec = specify(order().machine, {
      reaches: { "is shipped": state => state.status === "shipped" },
      terminal: state => state.status === "shipped",
      requires: { pay: (state, command) => { if (state.count > LIMIT) throw new Error("never"); return state.status === "open" && state.count > 0 && command.by !== undefined; } },
    });
    const read = terms(spec), [a, b] = [v.checkMachine(spec, { faults: false }), v.checkMachine(read.specification, { faults: false })];
    expect(b).toStrictEqual(a);
    expect(read.assumes.map(item => item.in)).toStrictEqual(["the precondition of pay"]);
    expect(read.assumes[0]!.condition).toContain("$.state.count > 3");
  });

  it("makes its mistakes although a goal cannot be read, and keeps the goal as it was written", () => {
    const spec = specify(order().machine, { invariants: { counted: state => state.count >= 0 }, reaches: { "is open": state => JSON.stringify(state.status) === "\"open\"" } });
    expect(() => terms(spec)).toThrow();
    const found = [...mutants(spec)];
    expect(found.length).toBe([...mutants(specify(order().machine, { invariants: { counted: state => state.count >= 0 } }))].length);
    expect(v.checkMachine(found[0]!.specification).reached).toMatchObject([{ name: "is open", status: "reached" }]);
  });

  it("notes a function without changing what stands in it", () => {
    const written = "#!/usr/bin/env node\nexport const f = (a) => (a ?? 0);\nexport function g() { return f; }\n";
    const out = attach(written, "f.ts");
    expect(out.startsWith("#!/usr/bin/env node\n")).toBe(true);
    expect(out).toContain(JSON.stringify("(a) => (a ?? 0)"));
    expect(out.split("\n").length).toBe(written.split("\n").length);
  });

  it("keeps the name of a function, and the function itself where the store does not stand yet", () => {
    const written = `"use strict"; const a = () => 1, { b = () => 2 } = {}, o = { c: function () { return 3; }, "d e": () => 4, f: () => new.target }; return [a, b, o.c, o["d e"], o.f].map(fn => fn.name);`;
    const wrapped = attach(`function all() { ${written.slice(13)} }`, "f.js");
    const key = Symbol.for("chisel.source"), kept = (globalThis as never as Record<symbol, unknown>)[key];
    // `new.target` is refused in an arrow outside a function, so it stands inside one.
    expect((new Function(`${wrapped}return all();`) as () => unknown)()).toStrictEqual(["a", "b", "c", "d e", "f"]);
    const withoutStore = wrapped.slice(wrapped.indexOf("function all"));
    try {
      (globalThis as never as Record<symbol, unknown>)[key] = undefined;
      expect(((new Function(`${withoutStore}return all();`) as () => unknown[])()).length).toBe(5);
    } finally { (globalThis as never as Record<symbol, unknown>)[key] = kept; }
    expect(attach("const here = () => import.meta.url;", "f.ts")).not.toContain("get import");
  });

  it("reads the same files whatever the pattern keeps of its last match, and those with JSX", () => {
    const plugin = source({ include: [/helpers/g, "view.tsx"] }), code = "export const f = () => 1;";
    for (const id of ["/a/helpers.ts", "/a/helpers.ts", "C:\\a\\helpers.ts", "/a/view.tsx"]) expect(plugin.transform(code, id)).toBeDefined();
    expect(plugin.transform(code, "/a/other.ts")).toBeUndefined();
  });

  it("says how to write an update written as a method", () => {
    const method = machine("m", { state: c.object({ n: c.int() }), command: c.variants("type", { go: c.object({}) }), initial: [{ n: 0 }], update(state) { return { state }; } });
    expect(() => terms(specify(method, {}))).toThrow("not as a method");
  });

  it("reads sets, keep, lists and switches", () => {
    const Tags = set(["x", "y"]);
    const S = c.object({ tags: Tags, on: c.boolean(), log: c.array(c.enum(["x", "y"])).max(4), step: c.variants("at", { idle: c.object({}), busy: c.object({ n: c.int().min(0).max(2) }) }) });
    const plain = machine("sets", { state: S, command: c.variants("type", { put: c.object({ tag: c.enum(["x", "y"]) }), next: c.object({}) }), initial: [{ tags: Tags.of(), on: false, log: [], step: { at: "idle" } }],
      update: (state, command) => {
        if (command.type === "put") return state.log.length < 3 && !state.log.includes(command.tag) ? { state: { ...keep(state, ["on", "step"]), tags: Tags.union(state.tags, Tags.of(command.tag)), log: [...state.log, command.tag] } } : { refused: "full" };
        switch (state.step.at) {
          case "idle": return { state: { ...state, step: { at: "busy", n: 0 }, on: Tags.isEmpty(state.tags) || state.log.some(tag => tag === "y") } };
          case "busy": return { state: { ...state, step: state.step.n < 2 ? { at: "busy", n: state.step.n + 1 } : { at: "idle" } } };
        }
      } });
    const [a, b] = [specify(plain, {}), terms(specify(plain, {})).specification].map(spec => v.checkMachine(spec, { stateSpace: true }));
    expect([b!.status, b!.states, b!.transitions]).toStrictEqual([a!.status, a!.states, a!.transitions]);
    expect(a!.states).toBeGreaterThan(20);
  });
});
