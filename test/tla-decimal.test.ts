import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import "../src/decimal.js";
import { Decimal } from "decimal.js";

const D = (text: string) => new Decimal(text);
const invariantOf = (name: string, rule: (state: any) => any) => c.invariant<any>(name, rule);

// A machine that leaves its state as it is, so that what is checked is the invariant on the initial states and the translation of the values.
const resting = (label: string, state: any, initial: any[], invariants: any[]) =>
  c.specifyMachine(c.machine(label, { state, command: c.boolean(), initial, update: (s: any) => ({ state: s }) }), { invariants });

const agree = async (spec: any, status: "held" | "broken") => {
  expect(c.checkMachine(spec).status).toBe(status);
  const report = await c.checkMachineTla(spec);
  expect(report.status).toBe(status);
  expect(report.validation?.status).toBe("validated");
};

describe("a decimal in a state is a count of units of its scale in TLA+", () => {
  const cents = c.object({ price: c.decimal(2).min(D("0.01")).max(D("0.1")) });
  const price = (text: string) => ({ price: D(text) });

  it("reads an order against a constant finer than the field exactly", async () => {
    // 0.01 is the least price, so it is above 0.005 and not below it: the comparison is made in thousandths.
    await agree(resting("above a finer constant", cents, [price("0.01")], [invariantOf("above", s => s.price.$gt(0.005))]), "held");
    await agree(resting("below a finer constant", cents, [price("0.01")], [invariantOf("below", s => s.price.$lt(0.005))]), "broken");
  });

  it("reads equality across scales and an equality that no value of the field meets", async () => {
    await agree(resting("equal", cents, [price("0.05")], [invariantOf("eq", s => s.price.$eq(0.05))]), "held");
    await agree(resting("equal to a Decimal", cents, [price("0.05")], [invariantOf("eq", s => s.price.$eq(D("0.050")))]), "held");
    await agree(resting("never equal", cents, [price("0.05")], [invariantOf("ne", s => s.price.$ne(0.055))]), "held");
  });

  it("orders two decimals of different scales", async () => {
    const two = c.object({ tenths: c.decimal(1).min(D("0")).max(D("0.3")), cents: c.decimal(2).min(D("0")).max(D("0.3")) });
    const initial = { tenths: D("0.2"), cents: D("0.25") };
    await agree(resting("tenths below cents", two, [initial], [invariantOf("lt", s => s.tenths.$lt(s.cents))]), "held");
    await agree(resting("tenths at or above cents", two, [initial], [invariantOf("ge", s => s.tenths.$gte(s.cents))]), "broken");
    await agree(resting("sum", two, [initial], [invariantOf("sum", s => s.tenths.$plus(s.cents).$eq(D("0.45")))]), "held");
  });

  it("orders an integer field against a decimal constant", async () => {
    const counter = c.object({ n: c.int().min(0).max(3) });
    await agree(resting("integer below", counter, [{ n: 1 }], [invariantOf("lt", s => s.n.$lt(1.5))]), "held");
    await agree(resting("integer above", counter, [{ n: 2 }], [invariantOf("lt", s => s.n.$lt(1.5))]), "broken");
  });

  it("reads the invariants of a decimal field on the value itself", async () => {
    await agree(resting("bounded", cents, [price("0.1")], []), "held");
  });
});
