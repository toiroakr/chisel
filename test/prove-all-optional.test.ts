import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state or a command whose fields may all be left out", () => {
  const State = c.object({ a: c.int().min(0).max(1).optional(), b: c.boolean().optional() });
  type StateValue = c.Infer<typeof State>;
  const notA = (value: number) => c.invariant<StateValue>("not a", state => (state as never as { $ne(v: unknown): never }).$ne({ a: value }));
  const choosing = (to: Record<string, unknown>, initial: StateValue[]) => c.machine("all optional", {
    state: State, command: c.boolean(), initial,
    update: (_state, command) => ({ state: c.choose((command as never as { $eq(v: boolean): never }).$eq(true), to, {}) }) as never,
  });

  it("proves a write that keeps the invariant, from the state with no field and from one with fields", async () => {
    const proof = await v.proveMachine(v.specifyMachine(choosing({ b: true }, [{}, { a: 0 }]), { invariants: [notA(1)] }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim a proof of an invariant a write breaks", async () => {
    const specification = v.specifyMachine(choosing({ a: 1 }, [{}]), { invariants: [notA(1)] });
    expect(v.checkMachine(specification)).toMatchObject({ status: "broken" });
    expect((await v.proveMachine(specification)).status).not.toBe("proved");
  }, 180_000);

  it("proves a machine whose command may hold no field", async () => {
    const declaration = c.machine("all optional command", { state: c.boolean(), command: c.object({ n: c.int().min(0).max(1).optional() }), initial: [false], update: state => ({ state }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<boolean>("false", state => state.$eq(false))] }));
    expect(proof).toMatchObject({ status: "proved" });
    expect((proof as { source?: string }).source ?? "").toContain("<<>>");
  }, 60_000);

  it("refuses to compare a record, which may be the empty function, with an array", async () => {
    const Items = c.array(c.int().min(0).max(1)).max(1);
    const Boxed = c.object({ table: c.record(Items), items: Items });
    const declaration = c.machine("record against array", { state: Boxed, command: c.boolean(), initial: [{ table: {}, items: [] }], update: state => ({ state }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof Boxed>>("differ", state => (state.table as never as { $ne(v: unknown): never }).$ne(state.items))] }));
    expect(proof.status).toBe("undetermined");
    expect(proof.reason).toContain("an object whose fields may all be left out with an array");
  }, 60_000);
});
