import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { explainMachine, renderExplanation } from "../src/explain.js";
import { orderMachine } from "../examples/order-machine.js";

type Order = typeof orderMachine.initial[number];

const spec = () => v.specifyMachine(orderMachine, {
  invariants: [c.invariant<Order>("received within ordered", state => state.received.$lte(state.ordered))],
  requires: {
    allocate: state => state.phase.$eq("approved"),
    receive: (state, command) => state.phase.$eq("issued").$and(state.received.$plus(command.units).$lte(state.ordered)),
  },
});

describe("explainMachine with examples", () => {
  it("adds no examples unless asked", () => {
    const specification = spec();
    const explanation = explainMachine(specification, v.checkMachine(specification));
    expect(explanation.claims.every(claim => claim.examples === undefined)).toBe(true);
  });

  it("shows an allowed state of an invariant with the commands that reach it", () => {
    const specification = spec();
    const explanation = explainMachine(specification, v.checkMachine(specification), { examples: true });
    const invariant = explanation.claims.find(claim => claim.kind === "invariant")!;
    expect(invariant.examples).toHaveLength(1);
    const [example] = invariant.examples!;
    expect(example!.kind).toBe("allowed");
    expect(example!.state).toMatchObject({ received: expect.any(Number), ordered: expect.any(Number) });
    expect((example!.state as Order).received).toBeLessThanOrEqual((example!.state as Order).ordered);
    expect(example!.commands.length).toBeGreaterThan(0);
  });

  it("shows a command a precondition accepts and one it refuses, each with the state before and after", () => {
    const specification = spec();
    const explanation = explainMachine(specification, v.checkMachine(specification), { examples: true });
    const receive = explanation.claims.find(claim => claim.name === "receive")!;
    const accepted = receive.examples!.find(example => example.kind === "accepted")!;
    const refused = receive.examples!.find(example => example.kind === "refused")!;
    expect(accepted.state).toMatchObject({ phase: "issued" });
    expect(accepted.after).not.toStrictEqual(accepted.state);
    expect(refused.after).toStrictEqual(refused.state);
    expect(accepted.command).toMatchObject({ type: "receive" });
  });

  it("says when a precondition was never accepted in the states reached, since nothing shows it can hold", () => {
    const specification = spec();
    const explanation = explainMachine(specification, v.checkMachine(specification), { examples: true });
    const allocate = explanation.claims.find(claim => claim.name === "allocate")!;
    expect(allocate.examples!.some(example => example.kind === "accepted")).toBe(false);
    expect(allocate.examples!.some(example => example.kind === "refused")).toBe(true);
    expect(explanation.vacuity).toContain("allocate was never accepted in any of the 4 states reached, so nothing shows its precondition can hold");
  });

  it("does not claim vacuity when the examples were searched only up to a limit", () => {
    const specification = spec();
    const explanation = explainMachine(specification, v.checkMachine(specification), { examples: { maxStates: 1 } });
    expect(explanation.vacuity.join("\n")).not.toContain("never accepted");
    expect(explanation.scope.join("\n")).toContain("examples were taken from the first 1 states");
  });

  it("prints the examples in the text", () => {
    const specification = spec();
    const text = renderExplanation(explainMachine(specification, v.checkMachine(specification), { examples: true }));
    expect(text).toContain("  - allowed: ");
    expect(text).toContain("  - accepted: ");
    expect(text).toContain("  - refused: ");
  });
});
