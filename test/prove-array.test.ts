import { beforeAll, describe, expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

beforeAll(() => {
  vi.stubEnv("CHISEL_Z3", undefined);
  return () => { vi.unstubAllEnvs(); };
});

const refused = (proof: v.InductiveProof) => {
  expect(proof.status).toBe("undetermined");
  expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands"]);
  for (const item of proof.obligations) {
    expect(item.status).toBe("undetermined");
    expect(item.reason).toEqual(expect.any(String));
    expect(item.reason).not.toBe("");
  }
};

describe("an inductive proof of a state with an array field", () => {
  const Items = c.array(c.int().min(0)).max(3);
  const State = c.object({ items: Items });
  const Command = c.object({ xs: c.array(c.int().min(0)).max(3) });
  const initial = [{ items: [1, 2] }];
  const invariants: never[] = [];
  const prove = (name: string, command: c.AnySchema, update: never) =>
    v.proveMachine(v.specifyMachine(c.machine(name, { state: State, command: command as never, initial, update }), { invariants }));

  it("proves a step that copies an array the command schema bounds as the state schema does", async () => {
    const proof = await prove("array copied", Command, ((_state: unknown, command: { xs: unknown }) => ({ state: { items: command.xs } })) as never);
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("proves a step that writes an array within the length and element bounds of the field", async () => {
    const proof = await prove("array written", Command, (() => ({ state: { items: [1, 2, 3] } })) as never);
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  // Each broken machine differs from a proved one above only in what it writes or copies, which tells a refuted step from an unrelated failure.
  it("does not claim a proof of a step that writes more elements than the field allows", async () => {
    const proof = await prove("array too long", Command, (() => ({ state: { items: [1, 2, 3, 4] } })) as never);
    refused(proof);
  }, 180_000);

  it("does not claim a proof of a step that writes an element the element schema refuses", async () => {
    const proof = await prove("array element", Command, (() => ({ state: { items: [-1] } })) as never);
    refused(proof);
  }, 180_000);

  it("does not claim a proof of a step that copies an array whose elements the command may leave negative", async () => {
    const Loose = c.object({ xs: c.array(c.int()).max(3) });
    const proof = await prove("array loose", Loose, ((_state: unknown, command: { xs: unknown }) => ({ state: { items: command.xs } })) as never);
    refused(proof);
  }, 180_000);

  it("proves an invariant on the length and on every element of an array field", async () => {
    const Bounded = c.object({ items: c.array(c.int()).max(3) })
      .refine("short", state => state.items.$length().$lte(2))
      .refine("non-negative", state => state.items.$all(item => item.$gte(0)));
    const declaration = c.machine("array invariant", { state: Bounded, command: Command, initial: [{ items: [1] }],
      update: state => ({ state: { items: state.items } }) });
    expect(await v.proveMachine(v.specifyMachine(declaration, { invariants }))).toMatchObject({ status: "proved" });
  }, 60_000);
});

describe("an inductive proof of a state with an array of objects", () => {
  const Row = c.object({ n: c.int().min(0).max(5), tag: c.enum(["a", "b"]) });
  const Rows = c.object({ rows: c.array(Row).max(3) });
  const Command = c.object({ rows: c.array(Row).max(3) });
  const invariants: never[] = [];
  const prove = (name: string, update: never, state: c.AnySchema = Rows, initial: unknown[] = [{ rows: [{ n: 1, tag: "a" }] }]) =>
    v.proveMachine(v.specifyMachine(c.machine(name, { state: state as never, command: Command as never, initial: initial as never, update }), { invariants }));

  it("proves a step that copies the array and one that writes rows within the element bounds", async () => {
    expect(await prove("rows copied", ((_s: unknown, command: { rows: unknown }) => ({ state: { rows: command.rows } })) as never)).toMatchObject({ status: "proved" });
    expect(await prove("rows written", (() => ({ state: { rows: [{ n: 2, tag: "b" }, { n: 0, tag: "a" }] } })) as never)).toMatchObject({ status: "proved" });
  }, 240_000);

  it("proves an empty array of objects and an invariant on every element", async () => {
    expect(await prove("rows empty", (() => ({ state: { rows: [] } })) as never, Rows, [{ rows: [] }])).toMatchObject({ status: "proved" });
    const Bounded = c.object({ rows: c.array(c.object({ n: c.int() })).max(3) }).refine("small", state => state.rows.$all(row => row.n.$lte(5)));
    expect(await prove("rows invariant", ((state: { rows: unknown }) => ({ state: { rows: state.rows } })) as never, Bounded, [{ rows: [{ n: 1 }] }])).toMatchObject({ status: "proved" });
  }, 120_000);

  it("does not claim a proof of a step that writes a row the element schema refuses", async () => {
    for (const rows of [[{ n: 9, tag: "a" }], [{ n: 1, tag: "z" }], [{ n: 1, tag: "a" }, { n: 1, tag: "a" }, { n: 1, tag: "a" }, { n: 1, tag: "a" }]]) {
      refused(await prove("rows refused", (() => ({ state: { rows } })) as never));
    }
  }, 300_000);

  it("proves rows that are empty objects", async () => {
    const Empty = c.object({ rows: c.array(c.object({})).max(2) });
    expect(await prove("rows of nothing", (() => ({ state: { rows: [{}, {}] } })) as never, Empty, [{ rows: [] }])).toMatchObject({ status: "proved" });
  }, 120_000);

  it("proves rows that hold a nested object, an array and a sum", async () => {
    const Deep = c.object({ rows: c.array(c.object({ at: c.object({ x: c.int().min(0).max(3) }), ids: c.array(c.int().min(0).max(3)).max(2),
      pay: c.variants("kind", { cash: c.object({ n: c.int().min(0).max(3) }), card: c.object({ last: c.string() }) }) })).max(2) });
    expect(await prove("rows deep", (() => ({ state: { rows: [{ at: { x: 1 }, ids: [1], pay: { kind: "cash", n: 2 } }] } })) as never, Deep, [{ rows: [] }])).toMatchObject({ status: "proved" });
    expect((await prove("rows deep bad", (() => ({ state: { rows: [{ at: { x: 7 }, ids: [], pay: { kind: "cash", n: 2 } }] } })) as never, Deep, [{ rows: [] }])).status).toBe("undetermined");
  }, 300_000);

  it("reports the unsupported optional row field without a configured SMT solver", async () => {
    const Loose = c.object({ rows: c.array(c.object({ n: c.int().optional() })).max(3) });
    const proof = await prove("rows optional", ((state: { rows: unknown }) => ({ state: { rows: state.rows } })) as never, Loose, [{ rows: [] }]);
    expect(proof.status).toBe("undetermined");
    expect(proof.reason).toMatch(/may be left out/);
  }, 60_000);
});
