import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state with a literal and an int64 field", () => {
  const State = c.object({
    kind: c.literal("order"),
    version: c.int64(),
    count: c.int().min(0),
  });
  type S = c.Infer<typeof State>;
  const invariants = [c.invariant<S>("count is not negative", state => state.count.$gte(0))];
  const initial = [{ kind: "order" as const, version: 5n, count: 0 }];

  it("proves a step that writes the literal again and carries the int64 field", async () => {
    const declaration = c.machine("literal kept", { state: State, command: c.enum(["add"] as const), initial,
      update: state => ({ state: { kind: "order" as const, version: state.version, count: state.count } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 60_000);

  // tla-ts answers a false theorem with "Invalid string length" for every obligation (it also does for the nested-object test), so the reason
  // is not asserted; what tells a refuted step from an unrelated failure is that the same machine with only the write changed is "proved" above.
  it.each(["a constant", "a computed decrement"])("does not claim a proof of a step that writes a count below zero as %s", async kind => {
    const declaration = c.machine("count broken", { state: State, command: c.enum(["add"] as const), initial,
      update: state => ({ state: { kind: "order" as const, version: state.version, count: kind === "a constant" ? -1 : state.count.$minus(1) } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "undetermined", obligations: expect.arrayContaining([expect.objectContaining({ name: "count is not negative", status: "undetermined", reason: expect.any(String) })]) });
  }, 180_000);

  it("does not claim a proof of a step that writes another value than the literal", async () => {
    const declaration = c.machine("literal broken", { state: State, command: c.enum(["add"] as const), initial,
      update: state => ({ state: { kind: "cart" as unknown as "order", version: state.version, count: state.count } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "undetermined", obligations: expect.arrayContaining([expect.objectContaining({ name: "state contract", status: "undetermined", reason: expect.any(String) })]) });
  }, 180_000);
});
