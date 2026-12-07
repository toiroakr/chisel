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
});
