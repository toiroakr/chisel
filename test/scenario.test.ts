import { describe, expect, it } from "vitest";
import { scenario, ScenarioFailure } from "../src/verification.js";
import * as c from "../src/index.js";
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
    const State = c.object({ label: c.enum(["none", "done"] as const) });
    const Command = c.variants("type", { go: c.object({}) });
    const machine = c.machine("effects", {
      state: State, command: Command, initial: [{ label: "none" }],
      update: () => ({ effects: [c.effect("write", { label: "done" as const })] }),
    } as never);
    const asked: string[] = [];
    const result = scenario(machine as never, { label: "none" } as never)
      .then({ type: "go" } as never, { fails: effect => { asked.push(`fails ${effect.name}`); return false; }, dies: point => { asked.push(`dies ${point.completed}`); return false; } })
      .run();
    expect(asked).toStrictEqual(["dies 0", "fails write", "dies 1"]);
    expect(result.state).toStrictEqual({ label: "done" });
  });

  it("refuses a start the machine's state schema does not hold", () => {
    expect(() => scenario(orderMachine, { phase: "bogus", ordered: 2, received: 0 } as never).run()).toThrow(/start/i);
  });

  it("is named ScenarioFailure", () => {
    const run = () => scenario(orderMachine, start).then({ type: "bogus" } as never).run();
    expect(run).toThrow(expect.objectContaining({ name: "ScenarioFailure" }));
  });

  it("keeps the steps a failed command had already run", () => {
    const Step = c.enum(["start", "reserved", "shipped", "failed"] as const);
    const State = c.object({ step: Step, name: c.string() });
    const Command = c.variants("type", { place: c.object({ name: c.string() }), ship: c.object({}) });
    const machine = c.machine("order", {
      state: State, command: Command, initial: [{ step: "start", name: "" }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        place: (place: c.TermOf<{ type: "place"; name: string }>) => ({
          effects: [c.effect("reserve", { step: "reserved" as const, name: place.name })],
          commands: [{ type: "ship" as const }],
        }),
        ship: () => ({ effects: [c.effect("ship", { step: "shipped" as const, name: state.name })] }),
      } as never),
    });
    const run = () => scenario(machine, { step: "start", name: "" })
      .then({ type: "place", name: "A-100" }, { fails: effect => { if (effect.name === "ship") throw new Error("probe"); return false; } })
      .run();
    expect(run).toThrow(ScenarioFailure);
    try { run(); } catch (error) { expect((error as ScenarioFailure).steps.map(step => step.command)).toStrictEqual([{ type: "place", name: "A-100" }]); }
  });
});
