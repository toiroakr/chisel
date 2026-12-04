import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of an update that writes a new nested record", () => {
  const State = c.object({
    phase: c.enum(["open", "closed"] as const),
    stock: c.object({ onHand: c.int().min(0).max(10), reserved: c.int().min(0).max(10) }),
  });
  type S = c.Infer<typeof State>;
  const Command = c.object({ by: c.int().min(0).max(5) });
  const invariants = [c.invariant<S>("reserved within on hand", state => state.stock.reserved.$lte(state.stock.onHand))];

  it("proves a record whose fields are written from the command and the state", async () => {
    const declaration = c.machine("constructed", { state: State, command: Command,
      initial: [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }],
      // the fields are written in another order than the schema lists them: a record is compared by field name
      update: (state, command) => ({ state: { phase: "closed" as const, stock: { reserved: command.by, onHand: command.by.$plus(5) } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
    expect(proof.source).toContain("stock |-> [reserved |-> c.by, onHand |-> (c.by + 5)]");
  }, 60_000);

  it("proves a choice between a record written afresh and one built from the state", async () => {
    const declaration = c.machine("constructed choice", { state: State, command: Command,
      initial: [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }],
      update: (state, command) => ({
        state: {
          phase: "closed" as const,
          stock: c.choose<S["stock"]>(command.by.$gt(2), { onHand: command.by, reserved: command.by }, { onHand: state.stock.onHand, reserved: 0 }),
        },
      }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim a proof of an invariant a record written from the command breaks", async () => {
    const declaration = c.machine("constructed broken", { state: State, command: Command,
      initial: [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }],
      // reserved is one more than on hand, within the bounds of both fields: only the invariant of the record is broken
      update: (state, command) => ({ state: { phase: "closed" as const, stock: { onHand: command.by, reserved: command.by.$plus(1) } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({
      status: "undetermined",
      obligations: expect.arrayContaining([expect.objectContaining({ name: "reserved within on hand", status: "undetermined", reason: expect.any(String) })]),
    });
  }, 180_000);
});
