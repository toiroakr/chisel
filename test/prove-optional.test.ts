import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a state with a field that may be left out", () => {
  const State = c.object({ phase: c.enum(["open", "closed"] as const), note: c.enum(["a"] as const).optional() });
  const invariants = [c.invariant<c.Infer<typeof State>>("a phase", state => state.phase.$eq("open").$or(state.phase.$eq("closed")))];

  it("proves a transition that leaves the field out", async () => {
    const declaration = c.machine("optional dropped", { state: State, command: c.enum(["close"] as const),
      initial: [{ phase: "open" as const, note: "a" as const }, { phase: "open" as const }], update: () => ({ state: { phase: "closed" as const } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 30_000);

  it("proves a transition that carries the whole state, with the field or without it", async () => {
    const declaration = c.machine("optional carried", { state: State, command: c.enum(["go"] as const),
      initial: [{ phase: "open" as const, note: "a" as const }, { phase: "open" as const }], update: state => ({ state }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof State>>("open", state => state.phase.$eq("open"))] }));
    expect(proof).toMatchObject({ status: "proved" });
  }, 30_000);

  it("does not claim a proof of an invariant the transition breaks", async () => {
    const declaration = c.machine("optional broken", { state: State, command: c.enum(["close"] as const),
      initial: [{ phase: "open" as const }], update: () => ({ state: { phase: "closed" as const } }) });
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof State>>("open", state => state.phase.$eq("open"))] }));
    expect(proof.status).toBe("undetermined");
  }, 180_000);
});
