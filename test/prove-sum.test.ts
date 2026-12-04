import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state with a sum field", () => {
  const State = c.object({
    count: c.int().min(0),
    payment: c.variants("kind", {
      none: c.object({}),
      card: c.object({ limit: c.int().min(0), used: c.int().min(0) }),
    }),
  });
  type S = c.Infer<typeof State>;
  const invariants = [c.invariant<S>("count is not negative", state => state.count.$gte(0))];
  const card = { kind: "card" as const, limit: 5, used: 2 };

  it("proves a transition that carries the sum as it is", async () => {
    const declaration = c.machine("sum carried", { state: State, command: c.enum(["go"] as const),
      initial: [{ count: 0, payment: card }],
      update: state => ({ state: { count: state.count, payment: state.payment } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
    expect(proof.source).toContain('s.payment.kind = "card"');
  }, 60_000);

  it("proves a transition that writes one case of the sum as a literal", async () => {
    const declaration = c.machine("sum written", { state: State, command: c.enum(["go"] as const),
      initial: [{ count: 0, payment: { kind: "none" as const } }],
      update: state => ({ state: { count: state.count, payment: card } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim a proof of a write that leaves the sum's cases", async () => {
    const declaration = c.machine("sum broken", { state: State, command: c.enum(["go"] as const),
      initial: [{ count: 0, payment: card }],
      update: state => ({ state: { count: state.count, payment: { kind: "none" as const, limit: 1 } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "undetermined", obligations: expect.arrayContaining([expect.objectContaining({ name: "state contract", status: "undetermined", reason: expect.any(String) })]) });
  }, 180_000);

  it("does not claim a proof of a case whose own field breaks its bound", async () => {
    const declaration = c.machine("sum bound", { state: State, command: c.enum(["go"] as const),
      initial: [{ count: 0, payment: card }],
      update: state => ({ state: { count: state.count, payment: { kind: "card" as const, limit: -1, used: 0 } } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "undetermined", obligations: expect.arrayContaining([expect.objectContaining({ name: "state contract", status: "undetermined", reason: expect.any(String) })]) });
  }, 180_000);
});
