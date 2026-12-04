import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { orderMachine } from "../examples/order-machine.js";

type Order = typeof orderMachine.initial[number];

const approvedOnly = (state: c.TermOf<Order>) => state.phase.$eq("approved");
const issuedWithRoom = (state: c.TermOf<Order>, command: c.TermOf<{ units: number }>) =>
  state.phase.$eq("issued").$and(state.received.$plus(command.units).$lte(state.ordered));

describe("machine preconditions", () => {
  it("holds when each command changes the state exactly when its precondition holds", () => {
    const specification = v.specifyMachine(orderMachine, {
      requires: { allocate: approvedOnly, receive: issuedWithRoom },
    });
    expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
  });

  it("breaks with the shortest sequence when a command changes the state although its precondition is false", () => {
    const specification = v.specifyMachine(orderMachine, {
      requires: { allocate: state => state.phase.$eq("draft") },
    });
    expect(v.checkMachine(specification)).toMatchObject({
      status: "broken",
      counterexample: {
        commands: ["submit"].map(type => ({ type })),
        reason: "allocate changed the state although its precondition was false",
      },
    });
  });

  it("breaks when a command leaves the state unchanged although its precondition holds", () => {
    const specification = v.specifyMachine(orderMachine, {
      requires: { allocate: state => state.phase.$ne("issued") },
    });
    expect(v.checkMachine(specification)).toMatchObject({
      status: "broken",
      counterexample: {
        commands: [{ type: "allocate" }],
        reason: "allocate left the state unchanged although its precondition held",
      },
    });
  });

  it("refuses a precondition for a command the machine does not declare", () => {
    expect(() => v.specifyMachine(orderMachine, { requires: { cancel: approvedOnly } as never }))
      .toThrow("Machine order fulfillment declares no command cancel");
  });

  it("tabulates, per projected state and command, whether the state changes and whether the precondition holds", () => {
    const specification = v.specifyMachine(orderMachine, {
      requires: { allocate: approvedOnly, receive: issuedWithRoom },
      columns: ["phase"],
    });
    const report = v.checkMachine(specification);
    expect(report.matrix?.columns).toStrictEqual(["phase"]);
    const cell = (phase: string, command: object) => report.matrix?.rows
      .find(row => row.state.phase === phase)?.cells.find(item => JSON.stringify(item.command) === JSON.stringify(command));
    expect(report.matrix?.rows.map(row => row.state)).toStrictEqual([{ phase: "draft" }, { phase: "issued" }]);
    expect(cell("draft", { type: "submit" })).toMatchObject({ changes: "always" });
    expect(cell("issued", { type: "submit" })).toMatchObject({ changes: "never" });
    expect(cell("draft", { type: "allocate" })).toStrictEqual({ command: { type: "allocate" }, changes: "never", precondition: "never" });
    expect(cell("issued", { type: "receive", units: 1 })).toStrictEqual({
      command: { type: "receive", units: 1 }, changes: "sometimes", precondition: "sometimes",
    });
  });

  it("leaves the matrix out when no columns are given", () => {
    expect(v.checkMachine(v.specifyMachine(orderMachine)).matrix).toBeUndefined();
  });

  it("refuses a column the state does not declare", () => {
    expect(() => v.specifyMachine(orderMachine, { columns: ["status"] as never }))
      .toThrow("Machine order fulfillment has no state field status to use as a column");
  });

  it("takes the discriminant of a sum state as a column", () => {
    const State = c.variants("kind", { idle: c.object({}), busy: c.object({ jobs: c.int().min(1).max(1) }) });
    const declaration = c.machine("worker", {
      state: State, command: c.enum(["start"] as const), initial: [{ kind: "idle" }],
      update: state => ({ state: c.choose(state.kind.$eq("idle"), { kind: "busy" as const, jobs: 1 }, state) }),
    });
    const report = v.checkMachine(v.specifyMachine(declaration, { columns: ["kind"] }));
    expect(report.matrix?.rows.map(row => row.state)).toStrictEqual([{ kind: "idle" }, { kind: "busy" }]);
  });

  it("does not claim a command never changes the state when it was not evaluated", () => {
    const declaration = c.machine("endless", {
      state: c.object({ n: c.int().min(0).max(1) }), command: c.enum(["stop", "go"] as const), initial: [{ n: 0 }],
      update: (state, command) => ({ state, commands: c.choose(command.$eq("go"), ["go" as const], [] as const) }),
    });
    const report = v.checkMachine(v.specifyMachine(declaration, { columns: ["n"] }), { maxCommands: 2 });
    expect(report.status).toBe("undetermined");
    expect(report.matrix?.rows[0]?.cells.map(cell => cell.changes)).toStrictEqual(["never", "unknown"]);
  });

  it("types a precondition by the command's tag even when another command has a string field", () => {
    const Command = c.variants("type", { write: c.object({ key: c.string() }), reset: c.object({ hard: c.boolean() }) });
    const declaration = c.machine("store", {
      state: c.object({ dirty: c.boolean() }), command: Command, initial: [{ dirty: false }],
      update: state => ({ state }),
    });
    const specification = v.specifyMachine(declaration, { requires: { reset: (state, command) => command.hard.$eq(true).$and(state.dirty.$eq(true)) } });
    expect(Object.keys(specification.requires)).toStrictEqual(["reset"]);
  });
});
