import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state with an invariant on a whole nested object", () => {
  const Stock = c.object({ onHand: c.int().min(0), reserved: c.int().min(0) })
    .refine("reserved within on hand", stock => stock.reserved.$lte(stock.onHand));
  const State = c.object({ phase: c.enum(["open", "closed"] as const), stock: Stock });
  const initial = [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }];
  const invariants: never[] = [];

  it("proves a step that carries the object the invariant is written on", async () => {
    const declaration = c.machine("object carried", { state: State, command: c.enum(["close"] as const), initial,
      update: state => ({ state: { phase: "closed" as const, stock: state.stock } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("proves a step that writes an object the invariant keeps", async () => {
    const declaration = c.machine("object kept", { state: State, command: c.enum(["close"] as const), initial,
      update: () => ({ state: { phase: "closed" as const, stock: { onHand: 4, reserved: 4 } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  // The same machine as the one above with only the written object changed is "proved", which is what tells a refuted step from an unrelated failure.
  it("does not claim a proof of a step that writes an object the invariant refuses", async () => {
    const declaration = c.machine("object broken", { state: State, command: c.enum(["close"] as const), initial,
      update: () => ({ state: { phase: "closed" as const, stock: { onHand: 4, reserved: 5 } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands"]);
    for (const item of proof.obligations) {
      expect(item.status).toBe("undetermined");
      expect(item.reason).toEqual(expect.any(String));
      expect(item.reason).not.toBe("");
    }
  }, 180_000);
});
