import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const LIMIT = 1_000_000_000;
const adding = (start: number) => c.machine("adding", {
  state: c.int().min(0).max(LIMIT), command: c.int().min(0).max(LIMIT), initial: [start],
  update: (state, command) => ({ state: c.choose<number>(state.$plus(command).$lte(LIMIT), state.$plus(command), state) }),
});
const avoiding = (value: number) => v.specifyMachine(adding(0) as never, {
  invariants: [v.invariant<number>("never the target", state => state.$ne(value))],
});

describe("a command field drawn from a wide domain", () => {
  it("meets a value an invariant names that is neither a border nor the midpoint of the domain", () => {
    const report = v.checkMachine(avoiding(123_456_789));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual([123_456_789]);
  });
  it("meets the difference between that value and the state it starts from", () => {
    const report = v.checkMachine(v.specifyMachine(adding(1_000) as never, {
      invariants: [v.invariant<number>("never the target", state => state.$ne(123_456_789))],
    }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual([123_455_789]);
  });
  it("still answers undetermined, never held, when no violation exists and the domain was not exhausted", () => {
    const report = v.checkMachine(v.specifyMachine(adding(0) as never, {
      invariants: [v.invariant<number>("within the limit", state => state.$lte(LIMIT))],
    }), { maxStates: 2000 });
    expect(report.status).toBe("undetermined");
  });
  it("meets a value reached by subtracting, from the other side of a start", () => {
    const report = v.checkMachine(v.specifyMachine(c.machine("subtracting", {
      state: c.int().min(0).max(LIMIT), command: c.int().min(0).max(LIMIT), initial: [LIMIT],
      update: (state, command) => ({ state: c.choose<number>(state.$gte(command), state.$minus(command), state) }),
    }) as never, { invariants: [v.invariant<number>("never the target", state => state.$ne(123_456_789))] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual([LIMIT - 123_456_789]);
  });
  it("meets a fractional value a number command field is compared with", () => {
    const report = v.checkMachine(v.specifyMachine(c.machine("fractional", {
      state: c.number().min(0).max(1e9), command: c.number().min(0).max(1e9), initial: [0],
      update: (state, command) => ({ state: c.choose<number>(state.$plus(command).$lte(1e9), state.$plus(command), state) }),
    }) as never, { invariants: [v.invariant<number>("never the target", state => state.$ne(0.3))] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual([0.3]);
  });
  it("reads a start that looks like a rule as the data it is", () => {
    const start = { kind: "all" as const, x: 7 };
    const report = v.checkMachine(v.specifyMachine(c.machine("looks like a rule", {
      state: c.object({ kind: c.literal("all"), x: c.int().min(0).max(LIMIT) }), command: c.int().min(0).max(LIMIT), initial: [start],
      update: (state, command) => ({ state: { kind: "all", x: c.choose<number>(state.x.$plus(command).$lte(LIMIT), state.x.$plus(command), state.x) } }),
    }) as never, { invariants: [v.invariant<{ x: number }>("never the target", state => state.x.$ne(123_456_789))] }));
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual([123_456_782]);
  });
  it("leaves a narrow command domain exhaustive however many numbers the laws name", () => {
    const laws = Array.from({ length: 50 }, (_, index) => v.invariant<number>(`not ${index + 100}`, state => state.$ne(index + 100)));
    const report = v.checkMachine(v.specifyMachine(c.machine("narrow", {
      state: c.int().min(0).max(5), command: c.int().min(0).max(1), initial: [0],
      update: (state, command) => ({ state: c.choose<number>(state.$plus(command).$lte(5), state.$plus(command), state) }),
    }) as never, { invariants: laws }));
    expect(report.status).toBe("held");
  });
});
