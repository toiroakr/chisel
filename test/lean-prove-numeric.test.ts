import { spawnSync } from "node:child_process";
import { Decimal } from "decimal.js";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { equivalenceSource, proveEquivalent, proveProperty } from "../src/lean-prove.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 180000);

const model = (id: string, build: (input: any) => any) => (c.model(id, build as never) as unknown as { expression: unknown }).expression;
const proved = async (left: unknown, right: unknown, schema: unknown) => proveEquivalent(left, right, schema as never, { lean });

describe("proveEquivalent over decimals and rationals", () => {
  const prices = c.object({ price: c.decimal(2).min(new Decimal(0)), tax: c.decimal(2).min(new Decimal(0)), qty: c.int().min(0).max(100) }) as never;

  withLean("proves the sum of two decimals commutes and refuses it when a term is changed", async () => {
    const one = model("one", i => c.arithmetic("add", i.price, i.tax));
    const other = model("other", i => c.arithmetic("add", i.tax, i.price));
    expect(await proved(one, other, prices)).toMatchObject({ status: "proved", engine: "lean" });
    const wrong = model("wrong", i => c.arithmetic("add", i.price, i.price));
    expect(await proved(one, wrong, prices)).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  withLean("proves a choice on a decimal bound spelled two ways", async () => {
    const one = model("one", i => c.choose(i.price.$gte(new Decimal("0.5")), 1, 0));
    const other = model("other", i => c.choose(i.price.$lt(new Decimal("0.5")), 0, 1));
    expect(await proved(one, other, prices)).toMatchObject({ status: "proved", engine: "lean" });
  });

  withLean("compares a decimal with a whole number and with a plain number written as a decimal", async () => {
    const one = model("one", i => c.choose(i.price.$gt(1), 1, 0));
    const other = model("other", i => c.choose(i.price.$lte(1), 0, 1));
    expect(await proved(one, other, prices)).toMatchObject({ status: "proved", engine: "lean" });
    const half = model("half", i => c.choose(i.price.$gt(0.5), 1, 0));
    const halfAgain = model("half again", i => c.choose(i.price.$lte(0.5), 0, 1));
    expect(await proved(half, halfAgain, prices)).toMatchObject({ status: "proved", engine: "lean" });
  });

  withLean("proves the grid of a decimal: above 0.5 is at least 0.51 in cents", async () => {
    const one = model("one", i => c.choose(i.price.$gt(new Decimal("0.5")), 1, 0));
    const other = model("other", i => c.choose(i.price.$gte(new Decimal("0.51")), 1, 0));
    const cents = c.object({ price: c.decimal(2).min(new Decimal(0)) }) as never;
    expect(await proved(one, other, cents)).toMatchObject({ status: "proved", engine: "lean" });
    const tooFine = model("tooFine", i => c.choose(i.price.$gte(new Decimal("0.52")), 1, 0));
    expect(await proved(one, tooFine, cents)).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  withLean("proves a product of decimals and a distribution over a sum", async () => {
    const one = model("one", i => c.arithmetic("multiply", i.price, c.arithmetic("add", i.tax, i.tax)));
    const other = model("other", i => c.arithmetic("add", c.arithmetic("multiply", i.price, i.tax), c.arithmetic("multiply", i.price, i.tax)));
    expect(await proved(one, other, prices)).toMatchObject({ status: "proved", engine: "lean" });
  });

  withLean("proves what a quotient of whole numbers is as a fraction", async () => {
    const one = model("one", i => c.quotient(i.qty, 2));
    const other = model("other", i => c.arithmetic("multiply", c.quotient(i.qty, 4), c.quotient(2, 1)));
    expect(await proved(one, other, prices)).toMatchObject({ status: "proved", engine: "lean" });
    const wrong = model("wrong", i => c.quotient(i.qty, 3));
    expect(await proved(one, wrong, prices)).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  const ratios = c.object({ share: c.rational(), other: c.rational() }) as never;

  withLean("proves a rational sum commutes and a bound on a rational", async () => {
    const one = model("one", i => c.arithmetic("add", i.share, i.other));
    const other = model("other", i => c.arithmetic("add", i.other, i.share));
    expect(await proved(one, other, ratios)).toMatchObject({ status: "proved", engine: "lean" });
    const bound = model("bound", i => c.choose(i.share.$lt(new c.Rational(1n, 3n)), 1, 0));
    const same = model("same", i => c.choose(i.share.$gte(new c.Rational(1n, 3n)), 0, 1));
    expect(await proved(bound, same, ratios)).toMatchObject({ status: "proved", engine: "lean" });
  });

  it("does not translate a decimal divided by a plain number or a rational compared with a whole number", () => {
    const divided = model("divided", i => c.arithmetic("divide", i.price, 2));
    expect(() => equivalenceSource(divided, divided, prices)).toThrow(/divide of values/);
    const mixed = model("mixed", i => c.choose(i.share.$gt(1), 1, 0));
    expect(() => equivalenceSource(mixed, mixed, ratios)).toThrow();
  });

  it("does not throw on a non-finite number a model writes beside a decimal", async () => {
    const cents = c.object({ price: c.decimal(2).min(new Decimal(0)) }) as never;
    const price = model("price", i => i.price);
    for (const constant of [Number.NaN, Number.POSITIVE_INFINITY]) {
      await expect(proveProperty({ kind: "relation", left: price, operator: "<=", right: constant } as never, cents, { lean: "/nonexistent/lean" })).resolves.toMatchObject({ status: "undetermined", reason: expect.stringContaining("Lean has no translation of the number") });
    }
  });

  withLean("proves an ordered relation between decimals and refutes a false one by chisel's own run", async () => {
    const cents = c.object({ price: c.decimal(2).min(new Decimal(0)), tax: c.decimal(2).min(new Decimal(0)) }) as never;
    const sum = model("sum", i => c.arithmetic("add", i.price, i.tax));
    const price = model("price", i => i.price);
    const holds = await proveProperty({ kind: "relation", left: price, operator: "<=", right: sum }, cents, { lean });
    expect(holds).toMatchObject({ status: "proved", engine: "lean" });
    const capped = c.object({ price: c.decimal(2).min(new Decimal(0)).max(new Decimal("0.5")) }) as never;
    const half = await proveProperty({ kind: "relation", left: price, operator: "<=", right: 0.5 } as never, capped, { lean });
    expect(half).toMatchObject({ status: "proved", engine: "lean" });
    const bound = await proveProperty({ kind: "relation", left: model("bound", i => c.bind(c.decimal(2) as never, i.price, (p: any) => c.arithmetic("add", p, p) as never)), operator: ">=", right: price }, cents, { lean });
    expect(bound).toMatchObject({ status: "proved", engine: "lean" });
    const ratios = c.object({ share: c.rational() }) as never;
    const mixed = await proveProperty({ kind: "relation", left: model("share", i => i.share), operator: "<", right: 0.5 } as never, ratios, { lean });
    expect(mixed).toMatchObject({ status: "undetermined", reason: expect.stringContaining("a rational is compared with a rational only") });
    const fails = await proveProperty({ kind: "relation", left: price, operator: ">", right: sum }, cents, { lean });
    expect(fails).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  it("states the places of a decimal as a hypothesis", () => {
    const { assumptions } = equivalenceSource(model("m", i => i.price), model("m", i => i.price), prices);
    expect(assumptions).toContain("price: at most 2 decimal places");
  });
});
