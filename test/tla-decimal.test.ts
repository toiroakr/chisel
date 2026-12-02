import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import "../src/decimal.js";
import { Decimal } from "decimal.js";
import { Compiler } from "../src/tla.js";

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

  it("accepts a decimal at the upper bound of its field", async () => {
    await agree(resting("bounded", cents, [price("0.1")], []), "held");
  });

  it("counts the two sides of a paired transition in units of their own scale", () => {
    const Item = c.object({ id: c.enum(["a"] as const), amount: c.decimal(2).min(D("0.01")).max(D("0.1")) });
    const State = c.object({ items: c.array(Item).max(1) });
    const finer = c.transition<c.Infer<typeof Item>>("above a finer constant", { each: "items", by: "id" }, (_before, after) => after.amount.$gt(D("0.005")));
    const text = new Compiler(State as never, c.boolean() as never).paired(finer.holds, finer.each!, "array");
    // 0.005 is 5 thousandths and the amount, in hundredths, is scaled by ten to meet it.
    expect(text).toContain("(10 * (state).items[j].amount) > 5");
  });

  it("refuses a decimal constant whose unit count leaves 32 bits", async () => {
    const report = await c.checkMachineTla(resting("too many units", cents, [price("0.01")], [invariantOf("huge", s => s.price.$lt(D("30000000.00")))]));
    expect(report.status).toBe("undetermined");
    expect(JSON.stringify(report)).toContain("TLC reads integers");
  });
});
