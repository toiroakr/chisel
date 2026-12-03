import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

describe("an inductive proof of a state with an array field", () => {
  const Items = c.array(c.int().min(0)).max(3);
  const State = c.object({ items: Items });
  const Command = c.object({ xs: c.array(c.int().min(0)).max(3) });
  const initial = [{ items: [1, 2] }];
  const invariants: never[] = [];
  const refused = (proof: c.InductiveProof) => {
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands"]);
    for (const item of proof.obligations) {
      expect(item.status).toBe("undetermined");
      expect(item.reason).toEqual(expect.any(String));
      expect(item.reason).not.toBe("");
    }
  };
  const prove = (name: string, command: c.AnySchema, update: never) =>
    c.proveMachine(c.specifyMachine(c.machine(name, { state: State, command: command as never, initial, update }), { invariants }));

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
    expect(await c.proveMachine(c.specifyMachine(declaration, { invariants }))).toMatchObject({ status: "proved" });
  }, 60_000);

  it("names an array of objects as outside what the proof reads", async () => {
    const Rows = c.object({ rows: c.array(c.object({ n: c.int() })).max(3) });
    const declaration = c.machine("array of objects", { state: Rows, command: Command, initial: [{ rows: [] }],
      update: state => ({ state: { rows: state.rows } }) });
    const proof = await c.proveMachine(c.specifyMachine(declaration, { invariants }));
    expect(proof.status).toBe("undetermined");
    expect(proof.reason).toBe("Inductive proof cannot quantify an array of object");
  }, 60_000);
});
