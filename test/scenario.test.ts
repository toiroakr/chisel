import { describe, expect, it } from "vitest";
import { scenario, ScenarioFailure } from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";

type Order = typeof orderMachine.initial[number];
const start = { phase: "draft", ordered: 2, received: 0 } as const;

describe("scenario", () => {
  it("runs the commands in order and returns the last state with every step", () => {
    const result = scenario(orderMachine, start)
      .then({ type: "submit" })
      .expect<Order>("the order is issued", order => order.phase.$eq("issued"))
      .then({ type: "receive", units: 2 })
      .expect<Order>("everything is received", order => order.received.$eq(order.ordered))
      .run();
    expect(result.state).toStrictEqual({ phase: "issued", ordered: 2, received: 2 });
    expect(result.steps.map(step => step.command)).toStrictEqual([{ type: "submit" }, { type: "allocate" }, { type: "receive", units: 2 }]);
  });

  it("names the command and the state of the first expectation that fails", () => {
    const run = () => scenario(orderMachine, start)
      .then({ type: "submit" })
      .then({ type: "receive", units: 1 })
      .expect<Order>("two units are received", order => order.received.$eq(2))
      .run();
    expect(run).toThrow(ScenarioFailure);
    expect(run).toThrow(/after command 2 \{"type":"receive","units":1\}/);
    expect(run).toThrow(/two units are received/);
    expect(run).toThrow(/"received":1/);
  });

  it("refuses a command the machine does not take, naming its place in the scenario", () => {
    expect(() => scenario(orderMachine, start).then({ type: "bogus" } as never).run()).toThrow(/command 1/);
  });

  it("passes fails and dies on to the run of a command", () => {
    const result = scenario(orderMachine, start).then({ type: "submit" }, { fails: () => false }).run();
    expect(result.state.phase).toBe("issued");
  });
});
