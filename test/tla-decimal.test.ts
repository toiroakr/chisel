import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import "../src/decimal.js";
import { Decimal } from "decimal.js";
import { Compiler } from "../src/tla.js";

const D = (text: string) => new Decimal(text);
const invariantOf = (name: string, rule: (state: any) => any) => c.invariant<any>(name, rule);

// A machine that leaves its state as it is, so that what is checked is the invariant on the initial states and the translation of the values.
const resting = (label: string, state: any, initial: any[], invariants: any[]) =>
  v.specifyMachine(c.machine(label, { state, command: c.boolean(), initial, update: (s: any) => ({ state: s }) }), { invariants });

const agree = async (spec: any, status: "held" | "broken") => {
  expect(v.checkMachine(spec).status).toBe(status);
  const report = await v.checkMachineTla(spec);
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

  it("accepts a decimal constant whose unit count leaves 32 bits", async () => {
    const report = await v.checkMachineTla(resting("too many units", cents, [price("0.01")], [invariantOf("huge", s => s.price.$lt(D("30000000.00")))]));
    expect(report.status).toBe("held");
  });

  it("preserves adjacent decimal units beyond the safe number range in a trace", async () => {
    const State = c.object({ amount: c.decimal(2).min(D("90071992547409.92")).max(D("90071992547409.94")) });
    const machine = c.machine("wide decimal", { state: State, command: c.boolean(), initial: [{ amount: D("90071992547409.92") }],
      update: s => ({ state: { amount: c.choose(s.amount.$lt(D("90071992547409.94")), c.arithmetic("add", s.amount, D("0.01")), s.amount) } }) });
    const spec = v.specifyMachine(machine, { invariants: [invariantOf("limit", s => s.amount.$lt(D("90071992547409.94")))] });
    const report = await v.checkMachineTla(spec);
    expect(report).toMatchObject({ status: "broken", reason: "limit", validation: { status: "validated" } });
    expect(report.trace?.map(step => step.state)).toEqual([
      "[amount |-> 9007199254740992]", "[amount |-> 9007199254740993]", "[amount |-> 9007199254740994]",
    ]);
  });

  describe("a decimal written in an update", () => {
    const Money = c.decimal(2).min(D("0")).max(D("0.05"));
    const Wallet = c.object({ balance: Money });
    const moving = (label: string, step: (state: any) => any, initial = "0.02") => v.specifyMachine(c.machine(label, {
      state: Wallet, command: c.boolean(), initial: [{ balance: D(initial) }],
      update: (state: any) => ({ state: { balance: step(state) } }),
    }), { invariants: [c.invariant<any>("within range", s => s.balance.$lte(D("0.05")))] });

    it("writes a constant at the scale of the field", async () => {
      await agree(moving("constant", () => D("0.03")), "held");
    });

    it("adds a decimal to a field and caps it with a choice", async () => {
      await agree(moving("capped", state => c.choose(state.balance.$lt(D("0.05")), c.arithmetic("add", state.balance, D("0.01")), state.balance)), "held");
    });

    it("subtracts, and the field's own bound breaks below zero", async () => {
      await agree(moving("below zero", state => c.arithmetic("subtract", state.balance, D("0.03"))), "broken");
    });

    it("multiplies by a decimal of another scale", async () => {
      // 0.02 * 2.5 = 0.05, which a count of hundredths holds exactly: the product is worked out in thousandths.
      await agree(moving("scaled", state => c.choose(state.balance.$lt(D("0.05")), c.arithmetic("multiply", state.balance, D("2.5")), state.balance)), "held");
    });

    it("keeps a product with trailing zeros past the places of the field, as TypeScript does", async () => {
      await agree(moving("trailing zero", state => c.choose(state.balance.$eq(D("0.02")), c.arithmetic("multiply", state.balance, D("0.5")), state.balance), "0.02"), "held");
    });

    it("leaves the check undetermined where the product would have digits past the field's", async () => {
      const spec = moving("too fine", state => c.arithmetic("multiply", state.balance, D("0.5")), "0.01");
      // TypeScript refuses the next state (more places than the field keeps); TLC meets an evaluation error, so it reports no verdict at all.
      expect(v.checkMachine(spec).status).toBe("broken");
      expect((await v.checkMachineTla(spec)).status).toBe("undetermined");
    });
  });
});
