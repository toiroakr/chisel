import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { sliceOf } from "../src/machine-slice.js";

const Command = c.variants("kind", { add: c.object({}), pay: c.object({}), log: c.object({ text: c.enum(["a", "b", "c"] as const) }) });
type Cmd = { kind: "add" } | { kind: "pay" } | { kind: "log"; text: "a" | "b" | "c" };
interface Cart { items: number; paid: boolean; stamp: "x" | "y"; note: "a" | "b" | "c" | "none" }

// A purchase part (items, paid) and a log part (stamp marks that an add command ran, note keeps the last text) that no law reads.
const shop = (laws: Parameters<typeof v.specifyMachine>[1], bug = false) => v.specifyMachine(c.machine("shop", {
  state: c.object({ items: c.int().min(0).max(3), paid: c.boolean(), stamp: c.enum(["x", "y"] as const), note: c.enum(["a", "b", "c", "none"] as const) }),
  command: Command, initial: [{ items: 0, paid: false, stamp: "x", note: "none" }],
  update: (state: any, command: any) => ({ state: {
    items: c.choose<number>(command.kind.$eq("add").$and(state.items.$lt(bug ? 3 : 2)), state.items.$plus(1), state.items),
    paid: c.choose<boolean>(command.kind.$eq("pay").$and(state.items.$gte(1)), true, state.paid),
    stamp: c.choose<"x" | "y">(command.kind.$eq("add"), "y", state.stamp),
    note: c.choose<"a" | "b" | "c" | "none">(command.kind.$eq("log"), command.text, state.note) } }),
}) as never, laws);

const unpaidEmpty = v.invariant<Cart>("paid has items", state => state.paid.$eq(true).$not().$or(state.items.$gte(1)));
const atMostTwo = v.invariant<Cart>("two at most", state => state.items.$lte(2));

describe("slicing by cone of influence", () => {
  it("changes nothing without the option", () => {
    const plain = v.checkMachine(shop({ invariants: [unpaidEmpty] }));
    expect(plain.slice).toBeUndefined();
  });
  it("drops a log that varies and no law reads, with the same answer and fewer states", () => {
    const laws = { invariants: [unpaidEmpty] };
    const full = v.checkMachine(shop(laws));
    const sliced = v.checkMachine(shop(laws), { slice: true });
    expect(sliced.status).toBe(full.status);
    expect(full.status).toBe("held");
    expect(sliced.slice).toStrictEqual({ kept: ["items", "paid"], dropped: ["stamp", "note"] });
    expect(full.states).toBe(20);
    expect(sliced.states).toBe(5);
  });
  it("finds the same shortest counterexample, as a run of the full machine", () => {
    const laws = { invariants: [atMostTwo] };
    const full = v.checkMachine(shop(laws, true));
    const sliced = v.checkMachine(shop(laws, true), { slice: true });
    expect(full.status).toBe("broken");
    expect(sliced.status).toBe("broken");
    expect(sliced.counterexample!.commands).toStrictEqual(full.counterexample!.commands);
    expect(sliced.counterexample!.steps).toStrictEqual(full.counterexample!.steps);
    expect(sliced.counterexample!.reason).toBe(full.counterexample!.reason);
    expect(sliced.states).toBeLessThan(full.states);
  });
  it("keeps a field a kept field's update reads, and drops what only a dropped field reads", () => {
    const chain = (law: boolean) => v.specifyMachine(c.machine("chain", {
      state: c.object({ a: c.boolean(), b: c.boolean(), z: c.boolean() }), command: c.enum(["go"] as const), initial: [{ a: false, b: false, z: false }],
      update: (state: any) => ({ state: { a: c.choose<boolean>(state.b.$eq(true), true, state.a), b: true, z: c.choose<boolean>(state.z.$eq(true), false, true) } }),
    }) as never, { invariants: law ? [v.invariant<{ a: boolean }>("a", state => state.a.$eq(true).$or(state.a.$eq(false)))] : [] });
    expect(v.checkMachine(chain(true), { slice: true }).slice).toStrictEqual({ kept: ["a", "b"], dropped: ["z"] });
  });
  it("keeps a bounded field, which could fail to parse at a value its representative never takes", () => {
    const report = v.checkMachine(shop({ invariants: [unpaidEmpty] }), { slice: true });
    expect(report.slice!.kept).toContain("items");
    const bounded = v.checkMachine(v.specifyMachine(c.machine("bounded", {
      state: c.object({ a: c.boolean(), n: c.int().max(2) }), command: c.enum(["go"] as const), initial: [{ a: false, n: 0 }],
      update: (state: any) => ({ state: { a: true, n: state.n.$plus(1) } }),
    }) as never, { invariants: [v.invariant<{ a: boolean }>("a", state => state.a.$eq(true).$or(state.a.$eq(false)))] }), { slice: true });
    expect(bounded.status).toBe("broken");
    expect(bounded.slice).toStrictEqual({ kept: ["a", "n"], dropped: [], reason: expect.stringContaining("bounded") });
  });
  it("keeps a counter, since a sum can pass the safe integers `int()` refuses", () => {
    const counted = v.checkMachine(v.specifyMachine(c.machine("counted", {
      state: c.object({ a: c.boolean(), n: c.int() }), command: c.enum(["go"] as const), initial: [{ a: false, n: 1 }],
      update: (state: any) => ({ state: { a: true, n: state.n.$plus(state.n) } }),
    }) as never, { invariants: [v.invariant<{ a: boolean }>("a", state => state.a.$eq(true).$or(state.a.$eq(false)))] }), { slice: true, maxStates: 100 });
    expect(counted.slice).toMatchObject({ kept: ["a", "n"], dropped: [] });
  });
  it("answers as before, with the reason, where a law takes the whole state or the update cannot be read", () => {
    const whole = shop({ invariants: [v.invariant<unknown>("whole", state => (state as any).$ne({ items: 9, paid: true, stamp: "x", note: "none" }))] });
    const { slice, ...rest } = v.checkMachine(whole, { slice: true });
    expect(rest).toStrictEqual(v.checkMachine(whole));
    expect(slice).toMatchObject({ kept: ["items", "paid", "stamp", "note"], dropped: [], reason: "a law takes the state as a whole" });
    const readable = shop({ invariants: [unpaidEmpty] });
    const opaque = sliceOf({ ...readable, machine: { ...readable.machine, update: (() => ({})) as never } });
    expect(opaque).toMatchObject({ off: expect.stringContaining("update") });
  });
  it("is off with requires, whose check reads whether a field changed", () => {
    const report = v.checkMachine(v.specifyMachine(c.machine("gated", {
      state: c.object({ a: c.boolean(), z: c.boolean() }), command: c.variants("kind", { go: c.object({}) }), initial: [{ a: false, z: false }],
      update: (state: any) => ({ state: { a: true, z: c.choose<boolean>(state.z.$eq(true), false, true) } }),
    }) as never, { requires: { go: () => true } as never }), { slice: true });
    expect(report.slice).toMatchObject({ dropped: [], reason: expect.stringContaining("requires") });
  });
});
