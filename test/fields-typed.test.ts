import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

type Equal<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false;
const same = <A, B>(_: Equal<A, B>) => undefined;

const Table = c.object({ here: c.boolean(), steps: c.array(c.int().min(0).max(3)) });
const State = c.object({ tables: c.fields(["A", "B"], Table), i: c.int().min(0).max(1) });

describe("c.fields with the keys named", () => {
  it("types the state by key, so a trace's states need no hand-written type", () => {
    same<c.Infer<typeof State>["tables"], Record<"A" | "B", { here: boolean; steps: readonly number[] }>>(true);
    expect(State.parse({ tables: { A: { here: true, steps: [] }, B: { here: false, steps: [1] } }, i: 0 }).success).toBe(true);
  });

  it("reads a key as a typed term, with no at() and no cast", () => {
    const rule = State.refine(state => state.tables.A.here.$eq(true));
    expect(rule.parse({ tables: { A: { here: false, steps: [] }, B: { here: false, steps: [] } }, i: 0 }).success).toBe(false);
  });

  it("reads an element of a list by an index the state holds, in a machine over the typed state", () => {
    const tables = c.machine("tables", { state: State, command: c.enum(["next"] as const), initial: [{ tables: { A: { here: false, steps: [] }, B: { here: false, steps: [0, 2] } }, i: 0 }],
      update: state => ({ state: { tables: state.tables, i: c.choose(state.tables.B.steps.$at(state.i).$eq(2), state.i, c.choose(state.i.$lt(1), state.i.$plus(1), state.i)) } }) });
    const report = v.checkMachine(v.specifyMachine(tables, { invariants: [c.invariant<c.Infer<typeof State>>("the position never goes below 0", state => state.i.$gte(0))] }));
    expect(report.status).toBe("held");
  });

  it("refuses a key the shape does not declare and a value missing a key", () => {
    expect(State.parse({ tables: { A: { here: true, steps: [] } }, i: 0 }).success).toBe(false);
    expect(State.parse({ tables: { A: { here: true, steps: [] }, B: { here: true, steps: [] }, C: { here: true, steps: [] } }, i: 0 }).success).toBe(false);
  });

  it("refuses a key named __proto__ or a repeated key", () => {
    expect(() => c.fields(["__proto__"], Table)).toThrow("fields: __proto__ cannot be the name of a field");
    expect(() => c.fields(["A", "A"], Table)).toThrow("fields: A is named twice");
  });

  it("makes the entries optional when the names are a list typed as an array, which may hold only some of them", () => {
    const names: ("A" | "B")[] = ["A"];
    const loose = c.fields(names, Table);
    same<c.Infer<typeof loose>, Partial<Record<"A" | "B", c.Infer<typeof Table>>>>(true);
    expect(loose.parse({ A: { here: true, steps: [] } }).success).toBe(true);
  });

  it("refuses a name that a term reads as its operator", () => {
    expect(() => c.fields(["$length"], Table)).toThrow("fields: $length is an operator of a term, not a field name");
    expect(c.fields(["$id"], Table).parse({ $id: { here: true, steps: [] } }).success).toBe(true);
  });

  it("keeps the form that takes a shape of different schemas", () => {
    expect(c.fields({ x: c.int(), y: c.boolean() }).parse({ x: 1, y: true }).success).toBe(true);
  });
});
