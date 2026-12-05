import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const lists = (n: number) => c.object({ a: c.array(c.boolean()).min(n).max(n), b: c.array(c.boolean()).min(n).max(n) });
type Lists = c.Infer<ReturnType<typeof lists>>;
const idle = c.enum(["noop"] as const);
const agree = (n: number) => (state: c.TermOf<Lists>) => {
  const [first, ...rest] = Array.from({ length: n }, (_, i) => state.a.$at(i).$eq(state.b.$at(i)));
  return rest.reduce((all, one) => all.$and(one), first!);
};

const without = (n: number) => c.machine("lists", { state: lists(n), command: idle, initialFrom: { schema: lists(n), where: agree(n) }, update: state => ({ state }) });
const withDerive = (n: number) => c.machine("lists", { state: lists(n), command: idle,
  initialFrom: { schema: lists(n), derive: { b: s => s.a }, where: agree(n) }, update: state => ({ state }) });

describe("initialFrom derive", () => {
  it("reproduces: drawing both lists and rejecting fails at 14 fields and the error names the fields and the rate", () => {
    const run = (n: number) => v.simulateMachine(v.specifyMachine(without(n), { invariants: [] }), { seed: 1, runs: 1, steps: 1 });
    expect(run(2).status).not.toBe("broken");
    expect(() => run(14)).toThrow(/1000 attempts \(\d+ drawn, \d+ parsed, 0 met where; where reads a\.0, b\.0/);
  });
  it("starts and simulates with 14 and with 100 fields", () => {
    for (const n of [14, 100]) {
      const same = c.invariant<Lists>("lists agree", agree(n));
      const report = v.simulateMachine(v.specifyMachine(withDerive(n), { invariants: [same] }), { seed: 1, runs: 5, steps: 2 });
      expect(report.reason).toBe("sampled 5 runs, no violation");
    }
  });
  it("gives the same checkMachine answer as drawing the field under a where equality", () => {
    const broken = c.invariant<Lists>("first false", state => state.a.$at(0).$eq(false));
    for (const invariant of [broken, c.invariant<Lists>("agree", agree(3))]) {
      const x = v.checkMachine(v.specifyMachine(without(3), { invariants: [invariant] }));
      const y = v.checkMachine(v.specifyMachine(withDerive(3), { invariants: [invariant] }));
      expect(y.status).toBe(x.status);
      expect(y.reason).toBe(x.reason);
    }
  });
  it("refuses a derived name the schema lacks", () => {
    expect(() => c.machine("m", { state: lists(2), command: idle, initialFrom: { schema: lists(2), derive: { z: (s: never) => s } as never }, update: s => ({ state: s }) })).toThrow(/names z/);
  });
  it("derives a field by choosing among drawn fields with the drawn index (tables = h[cp]), as the deploy flow needs", () => {
    const pick = c.object({ cp: c.int().min(0).max(2), h0: c.string(), h1: c.string(), h2: c.string(), tables: c.string() });
    const machine = c.machine("pick", { state: pick, command: idle, update: state => ({ state }),
      initialFrom: { schema: pick, derive: { tables: s => c.choose(s.cp.$eq(0), s.h0, c.choose(s.cp.$eq(1), s.h1, s.h2)) },
        where: s => s.cp.$gte(0) } });
    const same = c.invariant<c.Infer<typeof pick>>("tables is h[cp]", s => s.cp.$ne(0).$or(s.tables.$eq(s.h0)).$and(s.cp.$ne(1).$or(s.tables.$eq(s.h1))).$and(s.cp.$ne(2).$or(s.tables.$eq(s.h2))));
    expect(v.simulateMachine(v.specifyMachine(machine, { invariants: [same] }), { seed: 3, runs: 20, steps: 1 }).reason).toBe("sampled 20 runs, no violation");
  });
});
