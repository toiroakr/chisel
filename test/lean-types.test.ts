import { describe, expect, it } from "vitest";
import "../src/checks.js";
import * as c from "../src/lean/index.js";
import type { InferShape, RuleOn } from "../src/lean/index.js";
import { verify } from "../src/index.js";

describe("c.check inside c.pipe", () => {
  const Order = c.object({ paid: c.boolean(), count: c.int(), lines: c.array(c.int()) });

  it("reads the fields of the schema it is piped onto, without a type argument", () => {
    const Checked = c.pipe(
      Order,
      c.check(self => c.implies(c.eq(self.paid, true), c.gt(self.count, 0))),
      c.check("positive lines", self => c.all(self.lines, line => c.gt(line, 0))),
    );
    expect(Checked.parse({ paid: true, count: 0, lines: [1] }).success).toBe(false);
  });

  it("takes the value itself, beside the rules the shorthands write", () => {
    const Count = c.pipe(c.int(), c.min(0), c.max(9), c.check(self => c.ne(self, 5)));
    expect(Count.parse(5).success).toBe(false);
  });

  it("refuses a field the schema does not declare", () => {
    // @ts-expect-error "cout" is no field of Order
    c.pipe(Order, c.check(self => c.gt(self.cout, 0)));
    const other = c.check<{ cout: number }>(self => c.gt(self.cout, 0));
    // @ts-expect-error a rule written for another type reads nothing here, so it would always hold
    c.pipe(Order, other);
  });

  it("refuses undeclared optional fields in explicit checks", () => {
    const typo = c.check<{ paid: boolean; cout?: number }>(self => c.gt(self.cout, 0));
    // @ts-expect-error Order has no cout.
    c.pipe(Order, typo);
    // @ts-expect-error The inline annotation must also agree with Order.
    c.pipe(Order, c.check<{ paid: boolean; cout?: number }>(self => c.gt(self.cout, 0)));
    const nested = c.check<{ order: { paid: boolean; cout?: number } }>(self => c.gt(self.order.cout, 0));
    // @ts-expect-error The embedded Order has no cout.
    c.pipe(c.object({ order: Order }), nested);
    const each = c.check<readonly { paid: boolean; cout?: number }[]>(items => c.all(items, item => c.gt(item.cout, 0)));
    // @ts-expect-error The element schema has no cout.
    c.pipe(c.array(Order), each);
  });

  it("accepts a subset of the declared fields and a declared optional field", () => {
    const paid = c.check<{ paid: boolean }>(self => c.eq(self.paid, true));
    expect(c.pipe(Order, paid).parse({ paid: false, count: 1, lines: [] }).success).toBe(false);
    const Maybe = c.object({ paid: c.boolean(), count: c.optional(c.int()) });
    const count = c.check<{ paid: boolean; count?: number }>(self => c.gt(self.count, 0));
    const checked = c.pipe(Maybe, count);
    expect(checked.parse({ paid: true }).success).toBe(true);
    expect(checked.parse({ paid: true, count: 0 }).success).toBe(false);
  });

  it("names what check answers from the root, so a declaration emit can write it", () => {
    const rule: RuleOn<InferShape<typeof Order.shape>> = c.check<c.Infer<typeof Order>>(self => c.eq(self.paid, true));
    expect(c.pipe(Order, rule).invariants).toStrictEqual([rule]);
  });

  it("names the schema types a consumer needs to export inferred checks", () => {
    const nested = c.object({ n: c.optional(c.int()) });
    const v = c.variants("kind", { a: nested, b: c.object({ xs: c.array(c.int()) }) });
    type A = c.ObjectSchema<{ n: c.OptionalSchema<number> }>;
    type B = c.ObjectSchema<{ xs: c.ArraySchema<number> }>;
    type Both = c.VariantsValue<"kind", { a: A; b: B }>;
    const rule: RuleOn<Both> = c.check<c.Infer<typeof v>>(x => c.gt(x.n, 0));
    const pick: c.Choice<boolean> = c.choose(rule, true, false);
    expect(c.not(pick)).toBeDefined();
  });

  it("reads a field only some cases of a variants schema declare", () => {
    const Shape = c.variants("k", { a: c.object({ n: c.int(), x: c.int() }), b: c.object({ n: c.int() }) });
    const Checked = c.pipe(Shape, c.check(self => c.gt(self.x, 0)));
    expect(Checked.parse({ k: "a", n: 1, x: 0 }).success).toBe(false);
  });

  it("reads a field under an explicit type argument, piped or not", () => {
    const rule = c.check<c.Infer<typeof Order>>(self => c.eq(self.paid, true));
    expect(c.pipe(Order, rule).parse({ paid: false, count: 0, lines: [] }).success).toBe(false);
  });
});

describe("c.choose nested in a model", () => {
  const Records = c.object({ record: c.enum(["none", "next", "detached"]), steps: c.boolean() });
  const Answers = c.pipe(
    c.object({ settle: c.enum(["accepted", "none", "detached"]), deploy: c.boolean() }),
    c.check("a settled record blocks no deploy", self => c.implies(c.eq(self.settle, "none"), c.eq(self.deploy, true))),
  );
  const behavior = c.behavior("decide", { input: Records, result: Answers });

  it("reads each branch as a value of the field it answers, without type arguments", () => {
    const implementation = c.implement(behavior, {
      model: r => ({
        settle: c.choose(c.eq(r.record, "next"), "accepted", c.choose(c.eq(r.record, "none"), "none", "detached")),
        deploy: c.choose(c.eq(r.record, "none"), true, r.steps),
      }),
    });
    expect(verify(implementation).status).toBe("verified");
  });

  it("reads a choose nested in either branch, several deep", () => {
    const implementation = c.implement(behavior, {
      model: r => ({
        settle: c.choose(
          c.eq(r.record, "next"),
          c.choose(c.eq(r.steps, true), "accepted", c.choose(c.eq(r.steps, false), "accepted", "detached")),
          c.choose(c.eq(r.record, "none"), "none", c.choose(c.eq(r.record, "detached"), "detached", "accepted")),
        ),
        deploy: true,
      }),
    });
    expect(verify(implementation).status).toBe("verified");
  });

  it("takes a value of a type parameter as a branch", () => {
    const pick = <T>(rule: c.Rule, yes: T, no: T) => c.choose(rule, yes, no);
    const pickText = <T extends "x" | "y">(rule: c.Rule, yes: T) => c.choose(rule, yes, "x");
    expect([pick, pickText]).toHaveLength(2);
  });

  it("refuses a chosen boolean field as a condition where nothing expects a type", () => {
    expect(() => c.implement(behavior, {
      model: r => {
        const chosen = c.choose(c.eq(r.record, "none"), r.steps, false);
        // @ts-expect-error a place in a branch is no condition
        return { settle: "none", deploy: c.choose(c.not(chosen), true, false) };
      },
    })).toThrow(/must choose between conditions or booleans/);
  });

  it("refuses a branch the field does not take, however deep", () => {
    c.implement(behavior, {
      // @ts-expect-error "bogus" is no value of settle
      model: r => ({ settle: c.choose(c.eq(r.steps, true), "none", c.choose(c.eq(r.steps, true), "none", "bogus")), deploy: true }),
    });
  });
});

it("refuses an inline nested choice that reads a field as a condition", () => {
  expect(() => c.check<boolean>(flag => {
    const rule = c.eq(flag, true);
    // @ts-expect-error A boolean reference is a value, not a condition.
    c.choose(c.choose(rule, c.choose(rule, flag, false), false), 1, 2);
    return rule;
  })).toThrow(/must choose between conditions or booleans/);
});

it("accepts inline nested choices between conditions or booleans", () => {
  const rule = c.check<boolean>(flag => {
    const r = c.eq(flag, true);
    c.not(c.choose<boolean>(r, c.choose(r, true, false), false));
    c.not(c.choose<boolean>(r, true, c.choose(r, false, true)));
    c.choose(c.choose(r, c.choose(r, true, false), false), 1, 2);
    c.choose(c.choose(r, c.choose(r, r, false), false), 1, 2);
    return r;
  });
  expect(rule).toBeDefined();
});

it("accepts a rule on a required field of a generic schema", () => {
  const named = c.check<{ n: number }>(x => c.gt(x.n, 0));
  const all = c.check<readonly { n: number }[]>(xs => c.all(xs, x => c.gt(x.n, 0)));
  const one = <T extends { n: number }>(schema: c.Schema<T>) => c.pipe(schema, named);
  const many = <T extends { n: number }>(schema: c.Schema<T>) => c.pipe(c.array(schema), all);
  const schema = c.object({ n: c.int(), extra: c.boolean() });
  const value = { n: 0, extra: true };
  expect(one(schema).parse(value).success).toBe(false);
  expect(many(schema).parse([value]).success).toBe(false);
});

it("accepts generic numbers and fields declared by one variant", () => {
  const positive = <T extends number>(schema: c.Schema<T>) => c.pipe(schema, c.check<number>(x => c.gt(x, 0)));
  expect(positive(c.int()).parse(0).success).toBe(false);
  const Either = c.variants("kind", { a: c.object({ n: c.int() }), b: c.object({ foo: c.int() }) });
  const checked = c.pipe(Either, c.check<{ kind: string; n?: number }>(self => c.gt(self.n, 0)));
  expect(checked.parse({ kind: "a", n: 0 }).success).toBe(false);
  expect(checked.parse({ kind: "b", foo: 1 }).success).toBe(true);
});

it("checks field names through two levels of objects and arrays", () => {
  const Base = c.object({ n: c.int() });
  type Wrong = { n: number; typo?: number };
  // @ts-expect-error The nested object has no typo.
  c.pipe(c.object({ a: c.object({ b: Base }) }), c.check<{ a: { b: Wrong } }>(x => c.gt(x.a.b.typo, 0)));
  // @ts-expect-error The inner array element has no typo.
  c.pipe(c.array(c.array(Base)), c.check<readonly (readonly Wrong[])[]>(xs => c.all(xs, ys => c.all(ys, y => c.gt(y.typo, 0)))));
  const p = c.check<{ n: number; optional?: number }>(s => c.gt(s.optional, 0));
  const f = <T extends { n: number; optional?: number }>(s: c.Schema<T>) => c.pipe(s, p);
  expect(f(c.object({ n: c.int() })).parse({ n: 0 }).success).toBe(true);
  expect(f(c.object({ n: c.int(), optional: c.optional(c.int()) })).parse({ n: 0, optional: 0 }).success).toBe(false);
});

it("checks nested fields from every union member with a shared outer key", () => {
  const schema = c.object({ o: c.object({ n: c.int() }) });
  const wrong = c.check<{ o: { n: number } } | { o: { typo: number } }>(x => c.gt(x.o.typo, 0));
  const optional = c.check<{ o: { n: number } } | { o: { n: number; typo?: number } }>(x => c.gt(x.o.typo, 0));
  // @ts-expect-error No branch declares o.typo in the schema.
  c.pipe(schema, wrong);
  // @ts-expect-error The optional spelling also reads a missing field.
  c.pipe(schema, optional);

  type Rows = { o: readonly ({ n: number } | { typo: number })[] };
  const wrongRow = c.check<Rows>(x => c.all(x.o, row => c.gt(row.typo, 0)));
  // @ts-expect-error No array item declares typo.
  c.pipe(c.object({ o: c.array(c.object({ n: c.int() })) }), wrongRow);

  const both = c.variants("kind", {
    a: c.object({ o: c.object({ n: c.int() }) }),
    b: c.object({ o: c.object({ m: c.int() }) }),
  });
  const valid = c.check<{ o: { n?: number; m?: number } }>(x => c.and(c.gt(x.o.n, 0), c.gt(x.o.m, 0)));
  const checked = c.pipe(both, valid);
  expect(checked.parse({ kind: "a", o: { n: 0 } }).success).toBe(false);
  expect(checked.parse({ kind: "b", o: { m: 0 } }).success).toBe(false);
});

it("rejects a choice of a boolean reference as a direct condition", () => {
  expect(() => c.check<boolean>(flag => {
    const r = c.eq(flag, true);
    // @ts-expect-error The true branch reads a reference.
    c.choose(c.choose(r, flag, false), 1, 2);
    return r;
  })).toThrow(/must choose between conditions or booleans/);
  expect(() => c.check<boolean>(flag => {
    const r = c.eq(flag, true);
    c.not(c.choose<boolean>(r, true, false));
    const value = c.choose<boolean>(r, flag, false);
    // @ts-expect-error An explicit boolean result can still read a reference.
    c.not(value);
    return r;
  })).toThrow(/must choose between conditions or booleans/);
});

it("rejects a field that belongs to a different result variant", () => {
  const result = c.variants("tag", { a: c.object({ n: c.int() }), b: c.object({ f: c.boolean() }) });
  const b = c.behavior("either", { input: c.object({ f: c.boolean() }), result });
  const valid = c.implement(b, {
    model: r => c.choose(c.eq(r.f, true), { tag: "a", n: 1 }, { tag: "b", f: r.f }),
  });
  expect(c.performSync(valid, { f: true })).toMatchObject({ tag: "a", n: 1 });
  const mixed = c.implement(b, {
    // @ts-expect-error Only b declares f.
    model: r => c.choose(c.eq(r.f, true), { tag: "a", n: 1, f: false }, { tag: "b", f: r.f }),
  });
  expect(() => c.performSync(mixed, { f: true })).toThrow(/Unexpected key/);
});
