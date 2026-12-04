import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { leanInternals } from "../src/lean-prove.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 170_000);

// The sku and the quantity are not keys of the record (a model writes a record by constant keys), so a sale writes the stock left of "a".
const State = c.object({ stock: c.record(c.int().min(0).max(8)) });
type S = c.Infer<typeof State>;
const Command = c.object({ qty: c.int().min(0).max(5), onHand: c.int().min(0).max(8) });
type Cmd = c.TermOf<c.Infer<typeof Command>>;
const stockOf = (name: string, left: (command: Cmd) => unknown) => c.machine(name, {
  state: State, command: Command, initial: [{ stock: { a: 3 } }],
  update: (state, command) => ({ state: { stock: c.choose<S["stock"]>(command.qty.$lte(command.onHand), { a: left(command as Cmd) as never }, state.stock) } }),
});
const guarded = stockOf("guarded sale", command => command.onHand.$minus(command.qty));
const unguarded = c.machine("unguarded sale", {
  state: State, command: Command, initial: [{ stock: { a: 3 } }],
  update: (_state, command) => ({ state: { stock: { a: command.onHand.$minus(command.qty) } } }),
});
const invariants = [c.invariant<S>("one entry at most", state => state.stock.$length().$lte(1))];

describe("the Lean backend on a state with a record field", () => {
  withLean("proves a guarded decrement keeps every stock non-negative", async () => {
    const proof = await v.proveMachine(v.specifyMachine(guarded, { invariants }), { backend: "lean", lean });
    expect(proof, JSON.stringify(proof).slice(0, 600)).toMatchObject({ status: "proved", backend: "lean" });
  });

  it("answers broken with the trace of checkMachine for an unguarded decrement", async () => {
    const proof = await v.proveMachine(v.specifyMachine(unguarded, { invariants }), { backend: "lean", lean });
    expect(proof).toMatchObject({ status: "broken", backend: "lean" });
    const found = v.checkMachine(v.specifyMachine(unguarded, { invariants }));
    expect(found.status).toBe("broken");
    expect((proof as { counterexample: unknown }).counterexample).toStrictEqual((found as { counterexample: unknown }).counterexample);
  });
});

describe("hasKey and length of a record on the Lean backend", () => {
  const keyed = (name: string, update: unknown) => c.machine(name, { state: State, command: Command, initial: [{ stock: { a: 3 } }], update: update as never });
  const hasA = c.invariant<S>("a is stocked", state => (state.stock as never as { $hasKey(key: string): c.Rule }).$hasKey("a") as never);
  withLean("proves a key every written record holds", async () => {
    const proof = await v.proveMachine(v.specifyMachine(keyed("keeps a", () => ({ state: { stock: { a: 1, b: 2 } } })), { invariants: [hasA, ...invariants.slice(0, 0)] }), { backend: "lean", lean });
    expect(proof, JSON.stringify(proof).slice(0, 600)).toMatchObject({ status: "proved" });
  });
  withLean("does not prove a key a choice may leave out, and does not call it proved", async () => {
    const proof = await v.proveMachine(
      v.specifyMachine(keyed("may drop a", (state: c.TermOf<S>, command: Cmd) => ({ state: { stock: c.choose<S["stock"]>(command.qty.$lte(2), { a: 1 }, { b: 1 }) } })), { invariants: [hasA] }), { backend: "lean", lean, search: false });
    expect(proof.status).toBe("undetermined");
  });
  withLean("is broken, with the trace, where the choice leaves the key out and the search runs", async () => {
    const proof = await v.proveMachine(
      v.specifyMachine(keyed("drops a", () => ({ state: { stock: { b: 1 } } })), { invariants: [hasA] }), { backend: "lean", lean });
    expect(proof).toMatchObject({ status: "broken" });
  });
});

describe("checkMachine reads a relation as an invariant", () => {
  it("holds a machine whose record keeps a key and breaks one whose record drops it", () => {
    const hasA = c.invariant<S>("a is stocked", state => (state.stock as never as { $hasKey(key: string): c.Rule }).$hasKey("a") as never);
    const of = (name: string, stock: unknown) => v.checkMachine(v.specifyMachine(c.machine(name, { state: State, command: Command, initial: [{ stock: { a: 3 } }], update: (() => ({ state: { stock } })) as never }), { invariants: [hasA] }));
    expect(of("keeps", { a: 1 }).status).toBe("held");
    expect(of("drops", { b: 1 }).status).toBe("broken");
  });
});

describe("what the Lean translation of a record refuses", () => {
  const refused = (invariant: (state: c.TermOf<S>) => unknown) => v.proveMachine(
    v.specifyMachine(c.machine("refused", { state: State, command: Command, initial: [{ stock: { a: 3 } }], update: (state: c.TermOf<S>) => ({ state }) as never }), { invariants: [c.invariant<S>("refused", invariant as never)] }),
    { backend: "lean", lean, search: false });
  it("refuses to compare a record, whose entries have no order a list of them has", async () => {
    const proof = await refused(state => (state.stock as never as { $eq(other: unknown): c.Rule }).$eq(state.stock));
    expect(proof.obligations.find(item => item.name === "refused")).toMatchObject({ status: "undetermined", reason: expect.stringContaining("a comparison of a record") });
  });
});

describe("the Lean translation of a record", () => {
  const scope = (schema: c.AnySchema) => leanInternals.newScope(c.object({ r: schema }) as never);
  it("is a list of key and value pairs", () => {
    expect(leanInternals.tyText(c.record(c.int()) as never)).toBe("(List (String × Int))");
  });
  it("writes a record as its entries", () => {
    const schema = c.record(c.int());
    expect(leanInternals.constructed(schema as never, { a: 1, b: -2 }, scope(schema) as never)).toBe('([("a", 1), ("b", (-2))] : (List (String × Int)))');
  });
  it("refuses an entry written as undefined", () => {
    const schema = c.record(c.int());
    expect(() => leanInternals.constructed(schema as never, { a: undefined }, scope(schema) as never)).toThrow(/undefined/);
  });
});
