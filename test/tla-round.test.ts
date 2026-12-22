import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import "../src/decimal.js";
import { Decimal } from "decimal.js";
import { Rational, decimalOf, roundedAt, type Rounding } from "../src/exact.js";

const D = (text: string) => new Decimal(text);
const MODES: Rounding[] = ["half-up", "half-down", "half-even", "up", "down", "ceiling", "floor"];
const BIG = { domainLimit: 100_000 };
const range = (from: number, to: number) => Array.from({ length: to - from + 1 }, (_, i) => from + i);

// A machine whose state holds n, d and `out`, the answer TypeScript's roundedAt gives for n / d. Each step writes `out` again with the
// translated expression and flips `tick` (a step that leaves the state as it was is no step for a transition), and the transition holds
// `out` unchanged, so TLC finds a state broken exactly where the written TLA+ rounds otherwise than roundedAt does.
// The domain of the state is written out whole in the module, and TLC overflows its stack on a set of tens of thousands of records, so each
// machine keeps n, d and the answer to a few thousand states.
const stateOf = (places: number, bound: number, units: number) => c.object({ n: c.int().min(-bound).max(bound), d: c.int().min(-4).max(4),
  out: c.decimal(places).min(D(String(-units))).max(D(String(units))), tick: c.boolean() });
type S = { n: number; d: number; out: Decimal; tick: boolean };
const rounding = (mode: Rounding, places: number, bound: number, wrong?: (n: number, d: number, out: Decimal) => Decimal) => {
  const initial: S[] = [];
  for (const n of range(-bound, bound)) for (const d of [-4, -3, -2, -1, 1, 2, 3, 4]) {
    const out = decimalOf(roundedAt(new Rational(BigInt(n), BigInt(d)), places, mode));
    initial.push({ n, d, out: wrong ? wrong(n, d, out) : out, tick: false });
  }
  const machine = c.machine(`round ${mode} at ${places}`, { state: stateOf(places, bound, Math.ceil(bound)), command: c.boolean(), initial: initial as never,
    update: (state: any) => ({ state: { n: state.n, d: state.d, tick: c.choose(state.tick.$eq(true), false, true),
      out: c.divide(state.n, state.d, places, mode) } }) as never });
  return v.specifyMachine(machine, { transitions: [c.transition<S>("out is the rounded quotient", (before, after) => after.out.$eq(before.out))] });
};

describe("round and divide in a machine, against real TLC", () => {
  for (const mode of MODES) {
    it(`rounds ${mode} as roundedAt does, ties and negatives included`, async () => {
      const specification = rounding(mode, 0, 6);
      expect(v.checkMachine(specification).status).toBe("held");
      const report = await v.checkMachineTla(specification, BIG);
      expect(report.status).toBe("held");
      expect(report.validation?.status).toBe("validated");
    }, 120_000);
  }

  it("rounds to places past the point", async () => {
    for (const mode of MODES) {
      const specification = rounding(mode, 1, 2);
      expect(v.checkMachine(specification).status).toBe("held");
      expect((await v.checkMachineTla(specification, BIG)).status).toBe("held");
    }
  }, 240_000);

  it("finds a state broken on both sides where out is not the rounded quotient", async () => {
    // 1/4 is 0.25, a tie at one place: half-even gives 0.2, so 0.3 is wrong.
    const specification = rounding("half-even", 1, 2, (n, d, out) => n === 1 && d === 4 ? D("0.3") : out);
    expect(v.checkMachine(specification).status).toBe("broken");
    expect((await v.checkMachineTla(specification, BIG)).status).toBe("broken");
  }, 120_000);

  it("rounds a decimal field to fewer places", async () => {
    const Wallet = c.object({ x: c.decimal(2).min(D("-0.5")).max(D("0.5")), out: c.decimal(1).min(D("-0.5")).max(D("0.5")), tick: c.boolean() });
    type W = c.Infer<typeof Wallet>;
    const initial: W[] = ["-0.25", "-0.15", "-0.05", "0.05", "0.15", "0.25", "0.34", "0.35", "0.36", "-0.5"].map(text =>
      ({ x: D(text), out: decimalOf(roundedAt(new Rational(BigInt(D(text).mul(100).toFixed(0)), 100n), 1, "half-even")), tick: false }));
    const machine = c.machine("round a decimal", { state: Wallet, command: c.boolean(), initial,
      update: (state: any) => ({ state: { x: state.x, tick: c.choose(state.tick.$eq(true), false, true), out: c.round(state.x, 1, "half-even") } }) as never });
    const specification = v.specifyMachine(machine, { transitions: [c.transition<W>("kept", (before, after) => after.out.$eq(before.out))] });
    expect(v.checkMachine(specification).status).toBe("held");
    expect((await v.checkMachineTla(specification, BIG)).status).toBe("held");
  }, 120_000);

  it("rounds a whole number to a decimal of more places, unchanged", async () => {
    const Wallet = c.object({ whole: c.int().min(0).max(3), same: c.decimal(2).min(D("0")).max(D("3")), tick: c.boolean() });
    type W = c.Infer<typeof Wallet>;
    const initial: W[] = [0, 1, 2, 3].map(whole => ({ whole, same: D(String(whole)), tick: false }));
    const machine = c.machine("round a whole number", { state: Wallet, command: c.boolean(), initial,
      update: (state: any) => ({ state: { whole: state.whole, tick: c.choose(state.tick.$eq(true), false, true), same: c.round(state.whole, 2, "floor") } }) as never });
    const specification = v.specifyMachine(machine, { transitions: [c.transition<W>("kept", (before, after) => after.same.$eq(before.same))] });
    expect(v.checkMachine(specification).status).toBe("held");
    expect((await v.checkMachineTla(specification, BIG)).status).toBe("held");
  }, 120_000);

  it("divides whole numbers where the quotient is exact", async () => {
    const Count = c.object({ n: c.int().min(-6).max(6), out: c.int().min(-6).max(6), tick: c.boolean() });
    type N = c.Infer<typeof Count>;
    const machine = c.machine("exact divide", { state: Count, command: c.boolean(), initial: [-6, -4, -2, 0, 2, 4, 6].map(n => ({ n, out: n / 2, tick: false })),
      update: (state: any) => ({ state: { n: state.n, tick: c.choose(state.tick.$eq(true), false, true), out: c.arithmetic("divide", state.n, 2) } }) as never });
    const specification = v.specifyMachine(machine, { transitions: [c.transition<N>("kept", (before, after) => after.out.$eq(before.out))] });
    expect(v.checkMachine(specification).status).toBe("held");
    expect((await v.checkMachineTla(specification, BIG)).status).toBe("held");
  }, 120_000);

  describe("what is left undetermined", () => {
    const stepping = (label: string, out: (state: any) => any, initial: Record<string, unknown>) => v.specifyMachine(c.machine(label, {
      state: c.object({ n: c.int().min(-6).max(6), d: c.int().min(-3).max(3), q: c.decimal(1).min(D("-6")).max(D("6")), tick: c.boolean() }), command: c.boolean(), initial: [initial as never],
      update: (state: any) => ({ state: { n: state.n, d: state.d, tick: c.choose(state.tick.$eq(true), false, true), q: out(state) } }) as never }));

    it("divides by zero, which TypeScript refuses and TLC cannot evaluate", async () => {
      const specification = stepping("by zero", state => c.divide(state.n, state.d, 1, "floor"), { n: 1, d: 0, q: D("0"), tick: false });
      expect(v.checkMachine(specification).status).toBe("broken");
      expect((await v.checkMachineTla(specification, BIG)).status).toBe("undetermined");
    }, 120_000);

    it("refuses to write a quotient that no field holds, and says what to write", () => {
      const declaration = c.machine("rational", { state: c.int().min(0).max(1), command: c.boolean(), initial: [0], update: (state: any) => ({ state: c.quotient(state, 2) }) as never });
      expect(() => v.toTla(v.specifyMachine(declaration))).toThrow("quotient on its own");
    });

    it("refuses a scale whose power of ten exceeds the supported literal range, however large", () => {
      for (const places of [19, 5000, 1_000_000]) {
        const declaration = c.machine("fine", { state: c.decimal(2).min(D("0")).max(D("1")), command: c.boolean(), initial: [D("0")], update: (state: any) => ({ state: c.round(state, places, "floor") }) as never });
        expect(() => v.toTla(v.specifyMachine(declaration))).toThrow("cannot round to");
      }
    });

    it("keeps an inexact division of whole numbers undetermined, as TypeScript's 3.5 is no integer", async () => {
      const Count = c.object({ n: c.int().min(0).max(9), tick: c.boolean() });
      const machine = c.machine("inexact", { state: Count, command: c.boolean(), initial: [{ n: 7, tick: false }],
        update: (state: any) => ({ state: { tick: c.choose(state.tick.$eq(true), false, true), n: c.arithmetic("divide", state.n, 2) } }) as never });
      const specification = v.specifyMachine(machine);
      expect(v.checkMachine(specification).status).toBe("broken");
      expect((await v.checkMachineTla(specification, BIG)).status).toBe("undetermined");
    }, 120_000);
  });
});
