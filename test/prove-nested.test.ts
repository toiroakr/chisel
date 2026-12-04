import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state with a nested object", () => {
  const State = c.object({
    phase: c.enum(["open", "closed"] as const),
    stock: c.object({ onHand: c.int().min(0), reserved: c.int().min(0) }),
  });
  type S = c.Infer<typeof State>;
  const invariants = [c.invariant<S>("reserved within on hand", state => state.stock.reserved.$lte(state.stock.onHand))];

  it("proves a transition that carries the nested object as it is", async () => {
    const declaration = c.machine("nested carried", { state: State, command: c.enum(["close"] as const),
      initial: [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }],
      update: state => ({ state: { phase: "closed" as const, stock: state.stock } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim a proof of an invariant a nested write breaks", async () => {
    const declaration = c.machine("nested broken", { state: State, command: c.enum(["close"] as const),
      initial: [{ phase: "open" as const, stock: { onHand: 5, reserved: 2 } }],
      update: () => ({ state: { phase: "closed" as const, stock: { onHand: 0, reserved: 1 } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "undetermined", obligations: expect.arrayContaining([expect.objectContaining({ name: "reserved within on hand", status: "undetermined", reason: expect.any(String) })]) });
  }, 180_000);
});
