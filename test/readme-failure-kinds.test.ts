import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { checkMachine, invariant, replayMachine, specifyMachine } from "../src/verification.js";
import { interpret, model } from "../src/model.js";

const State = c.object({ status: c.enum(["new", "paid", "shipped"] as const), paid: c.boolean() });
type OrderState = { status: string; paid: boolean };
const Command = c.variants("type", { pay: c.object({}), ship: c.object({}) });
const flow = c.machine("order", {
  state: State, command: Command, initial: [{ status: "new", paid: false }],
  update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
    pay: () => ({ state: { status: "paid" as const, paid: true } }),
    ship: () => ({ effects: [c.effect("ship", { status: "shipped" as const, paid: state.paid }, { failure: state })] }),
  } as never),
});

function service(refusesUnpaid: boolean, throws = false) {
  let state: OrderState = { status: "new", paid: false };
  return {
    reset: (start: OrderState) => { state = { ...start }; },
    run: async (command: { type: "pay" | "ship" }) => {
      if (throws) throw new Error("boom");
      if (refusesUnpaid && command.type === "ship" && !state.paid) return;
      state = command.type === "pay" ? { status: "paid", paid: true } : { status: "shipped", paid: state.paid };
    },
    read: () => state,
  };
}

describe("README: independence and the kinds of failure", () => {
  it("holds a model checked against itself, though a separately written service disagrees with it", async () => {
    expect(checkMachine(specifyMachine(flow, {})).status).toBe("held");
    const report = await replayMachine(flow, service(true), { faults: false });
    expect(report.status).toBe("failed");
    expect(report.failure?.reason).toBe('After ship the machine reaches {"status":"shipped","paid":false} but the subject reads {"status":"new","paid":false}');
  });

  it("reports a broken law with a counterexample", () => {
    const law = invariant<OrderState>("shipped only when paid", s => s.status.$ne("shipped").$or(s.paid.$eq(true)));
    const report = checkMachine(specifyMachine(flow, { invariants: [law] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample?.reason).toBe("Invariant shipped only when paid failed");
  });

  it("lists a failed effect in failures without throwing", async () => {
    const result = await c.driveMachine(flow, { status: "paid", paid: true }, { type: "ship" }, { perform: () => { throw new Error("down"); } });
    expect(result.state).toStrictEqual({ status: "paid", paid: true });
    expect(result.failures.map(failure => failure.name)).toStrictEqual(["ship"]);
  });

  it("throws a SpecificationError for a command or state outside the schema", async () => {
    await expect(c.driveMachine(flow, { status: "new", paid: false }, { type: "refund" } as never, { perform: () => {} }))
      .rejects.toThrow("Command: $.type: Expected one of pay, ship");
    await expect(c.driveMachine(flow, { status: "zzz", paid: false } as never, { type: "ship" }, { perform: () => {} }))
      .rejects.toThrow(/Current state: \$\.status: Expected one of/);
  });

  it("fails the replay on an exception the host throws where the machine runs the command", async () => {
    const report = await replayMachine(flow, service(false, true), { faults: false });
    expect(report.status).toBe("failed");
    expect(report.failure?.reason).toBe('pay threw "boom" although the machine runs it');
  });
});

describe("README: a fold always stops", () => {
  const sum = model("sum", ((input: any) => c.fold(c.int(), c.int(), input.xs, 0, (a: any, x: any) => c.arithmetic("add", a, x))) as never);
  it("answers over a long list and stops with an EvaluationLimit past the step budget", () => {
    expect(interpret(sum.expression, { xs: Array.from({ length: 1000 }, () => 1) })).toBe(1000);
    expect(() => interpret(sum.expression, { xs: Array.from({ length: 200000 }, () => 1) })).toThrow("Model evaluation step budget exceeded");
  });
});
