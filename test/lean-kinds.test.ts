import { Decimal } from "decimal.js";
import { beforeEach, describe, expect, it, vi } from "vitest";
import * as lean from "../src/lean/index.js";
import * as full from "../src/index.js";
import { compileRule, registry } from "../src/lean/rule.js";
import { Rational } from "../src/exact.js";
import type { Rule } from "../src/rule.js";

const holds = (rule: Rule): boolean => compileRule(rule)({});
const decimal = (text: string) => new Decimal(text);
const instant = (text: string) => Temporal.Instant.from(text);
const nothingRegistered = () => { for (const name of Object.keys(registry.kinds)) delete registry.kinds[name]; };
const registerAll = async () => {
  vi.resetModules();
  await import("../src/index.js");
};

const operators = ["lt", "lte", "gt", "gte", "eq", "ne"] as const;
const samples: [string, unknown, unknown][] = [
  ["decimals", decimal("1.25"), decimal("1.3")],
  ["equal decimals", decimal("2"), decimal("2.00")],
  ["instants", instant("2026-01-01T00:00:00Z"), instant("2026-01-02T00:00:00Z")],
  ["equal instants", instant("2026-01-01T00:00:00Z"), instant("2026-01-01T00:00:00Z")],
  ["plain dates", Temporal.PlainDate.from("2026-03-01"), Temporal.PlainDate.from("2026-02-28")],
  ["rationals", new Rational(1n, 3n), new Rational(2n, 6n)],
];

describe("a type the root does not know", () => {
  beforeEach(nothingRegistered);

  for (const [name, left, right] of samples) {
    it(`cannot order ${name} until it is registered`, () => {
      expect(() => holds(lean.lt(left as never, right as never))).toThrow(/Cannot order .* against .*: register their type with registerKind/);
    });
  }

  it("cannot compare a class instance either, while plain objects, arrays and dates still compare", () => {
    expect(() => holds(lean.eq(decimal("1") as never, decimal("1") as never))).toThrow(/Cannot compare Decimal against Decimal/);
    expect(holds(lean.eq({ a: [1, { b: "x" }] } as never, { a: [1, { b: "x" }] } as never))).toBe(true);
    expect(holds(lean.eq(new Date(1) as never, new Date(1) as never))).toBe(true);
    expect(holds(lean.lt(new Date(1) as never, new Date(2) as never))).toBe(true);
    expect(holds(lean.lt(1 as never, 2n as never))).toBe(true);
    expect(() => holds(lean.lt("a" as never, 1 as never))).toThrow(/Cannot order string against number/);
  });

  it("does not take a look-alike for a Decimal or a Temporal value, even once both are registered", async () => {
    await registerAll();
    class Lookalike { comparedTo() { return 0; } equals() { return true; } static compare() { return 0; } }
    expect(() => holds(lean.lt(new Lookalike() as never, new Lookalike() as never))).toThrow(/Cannot order Lookalike against Lookalike/);
    expect(() => holds(lean.eq(new Lookalike() as never, new Lookalike() as never))).toThrow(/Cannot compare Lookalike against Lookalike/);
    const twin = { comparedTo: () => 0, equals: () => true, [Symbol.toStringTag]: "Decimal-ish" };
    expect(() => holds(lean.gt(twin as never, twin as never))).toThrow(/Cannot order/);
  });
});

describe("registered types", () => {
  it("compare as the method-based runtime compares them", async () => {
    await registerAll();
    const asked = { lt: "$lt", lte: "$lte", gt: "$gt", gte: "$gte", eq: "$eq", ne: "$ne" } as const;
    for (const [name, left, right] of samples.filter(([name]) => name !== "rationals")) {
      for (const operator of operators) {
        const method = asked[operator];
        const expected = (full.object({ v: (name.includes("decimal") ? full.decimal() : name.includes("instant") ? full.instant() : name.includes("date") ? full.date() : full.int()) as never }).refine(root => (root.v as never as Record<string, (other: unknown) => Rule>)[method]!(right)) as never as { parse(value: unknown): { success: boolean } });
        expect(holds(lean[operator](left as never, right as never)), `${name} ${operator}`).toBe(expected.parse({ v: left }).success);
      }
    }
    expect(holds(lean.eq(new Rational(1n, 3n) as never, new Rational(2n, 6n) as never))).toBe(true);
    expect(holds(lean.lt(new Rational(1n, 3n) as never, new Rational(1n, 2n) as never))).toBe(true);
  });

  it("order a Decimal against a number on either side", async () => {
    await registerAll();
    expect(holds(lean.gt(decimal("2.5") as never, 2 as never))).toBe(true);
    expect(holds(lean.lt(2 as never, decimal("2.5") as never))).toBe(true);
  });

  it("are registered by the decimal entry alone, the temporal entry alone, and the full entry", async () => {
    for (const [entry, names] of [["../src/decimal.js", ["decimal.js"]], ["../src/kinds/temporal.js", ["temporal"]], ["../src/index.js", ["decimal.js", "temporal", "rational"]]] as const) {
      nothingRegistered();
      vi.resetModules();
      await import(entry);
      expect(Object.keys(registry.kinds), entry).toStrictEqual(names);
    }
  });

  it("take a registration of a type of your own, and a second one under a name as its replacement", () => {
    nothingRegistered();
    class Money { constructor(readonly cents: number) {} }
    const money = (name: string, sign: number): lean.Kind => ({ name, is: value => value instanceof Money, order: (a, b) => sign * ((a as Money).cents - (b as Money).cents), same: (a, b) => (a as Money).cents === (b as Money).cents });
    lean.registerKind(money("money", 1));
    expect(holds(lean.lt(new Money(1) as never, new Money(2) as never))).toBe(true);
    expect(holds(lean.eq(new Money(2) as never, new Money(2) as never))).toBe(true);
    lean.registerKind(money("money", -1));
    expect(Object.keys(registry.kinds)).toStrictEqual(["money"]);
    expect(holds(lean.lt(new Money(1) as never, new Money(2) as never))).toBe(false);
  });

  it("are taken from the first registration that recognises either side", () => {
    nothingRegistered();
    class Token { constructor(readonly n: number) {} }
    lean.registerKind({ name: "first", is: value => value instanceof Token, order: () => -1, same: () => true });
    lean.registerKind({ name: "second", is: value => value instanceof Token, order: () => 1, same: () => false });
    expect(holds(lean.lt(new Token(9) as never, new Token(1) as never))).toBe(true);
  });
});
