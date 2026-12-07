import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { holds, rootTerm } from "../src/rule.js";
import type { Rule } from "../src/rule.js";

const p = rootTerm<boolean>("p").$eq(true);
const q = rootTerm<boolean>("q").$eq(true);
const scopes = [true, false].flatMap(a => [true, false].map(b => ({ p: a, q: b })));
const read = (value: boolean | Rule, scope: { p: boolean; q: boolean }) => typeof value === "boolean" ? value : holds(value, scope);

describe("boolean combinators that fold constants", () => {
  it("drops a true conjunct and keeps the rest", () => {
    expect(c.and(true, p)).toBe(p);
    expect(c.and(p, true, q)).toMatchObject({ kind: "and", rules: [p, q] });
  });

  it("answers false for a conjunction holding false, and true for one holding nothing", () => {
    expect(c.and(false, p)).toBe(false);
    expect(c.and(p, q, false)).toBe(false);
    expect(c.and(true, true)).toBe(true);
    expect(c.and()).toBe(true);
  });

  it("drops a false disjunct and answers true for one holding true", () => {
    expect(c.or(false, p)).toBe(p);
    expect(c.or(p, false, q)).toMatchObject({ kind: "or", rules: [p, q] });
    expect(c.or(true, p)).toBe(true);
    expect(c.or()).toBe(false);
  });

  it("negates a constant and wraps a rule", () => {
    expect(c.not(true)).toBe(false);
    expect(c.not(false)).toBe(true);
    expect(c.not(p)).toMatchObject({ kind: "not", rule: p });
  });

  it("gives a combined rule the methods every condition has", () => {
    const joined = c.and(p, q) as Rule & c.Condition;
    expect(joined.$or(p)).toMatchObject({ kind: "or" });
    expect(joined.$not()).toMatchObject({ kind: "not" });
  });

  it("folds implies, iff and ite where a side is a constant", () => {
    expect(c.implies(false, p)).toBe(true);
    expect(c.implies(true, p)).toBe(p);
    expect(c.implies(p, true)).toBe(true);
    expect(c.implies(p, false)).toMatchObject({ kind: "not", rule: p });
    expect(c.iff(true, p)).toBe(p);
    expect(c.iff(false, p)).toMatchObject({ kind: "not", rule: p });
    expect(c.ite(true, p, q)).toBe(p);
    expect(c.ite(false, p, q)).toBe(q);
    expect(c.ite(p, true, false)).toBe(p);
  });

  it("reads like the boolean operators on every mix of constants and rules", () => {
    const operands = [true, false, p, q] as const;
    const value = (operand: boolean | Rule, scope: { p: boolean; q: boolean }) => read(operand, scope);
    for (const a of operands) for (const b of operands) for (const scope of scopes) {
      const [x, y] = [value(a, scope), value(b, scope)];
      expect(read(c.and(a, b), scope), "and").toBe(x && y);
      expect(read(c.or(a, b), scope), "or").toBe(x || y);
      expect(read(c.not(a), scope), "not").toBe(!x);
      expect(read(c.implies(a, b), scope), "implies").toBe(!x || y);
      expect(read(c.iff(a, b), scope), "iff").toBe(x === y);
      for (const third of operands) expect(read(c.ite(a, b, third), scope), "ite").toBe(x ? y : value(third, scope));
    }
  });
});

describe("rules without the methods of a condition", () => {
  const fresh = (): Rule => ({ ...p });
  const [x, y] = [{ p: true, q: false }, { p: false, q: true }];

  it("joins a plain rule like any other and hands back a rule with the methods", () => {
    const joined = c.and(fresh(), q);
    expect(joined).toMatchObject({ kind: "and" });
    expect(typeof (joined as Rule & c.Condition).$or).toBe("function");
    expect(read(joined, x)).toBe(false);
    expect(typeof (c.and(fresh()) as Rule & c.Condition).$or).toBe("function");
    expect(typeof (c.not(fresh()) as Rule & c.Condition).$or).toBe("function");
    expect(typeof (c.or(false, fresh()) as Rule & c.Condition).$or).toBe("function");
  });

  it("leaves the rule it was given as it was, and takes one that cannot be changed", () => {
    const given = fresh();
    c.and(given);
    c.or(false, given);
    c.not(given);
    expect(Object.getOwnPropertyNames(given)).not.toContain("$and");
    const frozen = Object.freeze(fresh());
    expect(read(c.and(frozen), x)).toBe(true);
    expect(read(c.and(true, frozen), y)).toBe(false);
    expect(read(c.or(false, frozen), x)).toBe(true);
    expect(read(c.not(frozen), x)).toBe(false);
    expect(read(c.ite(q, frozen, q), x)).toBe(false);
  });

  it("is chosen as a whole by ite, not read as a record of its fields", () => {
    const chosen = c.ite(p, fresh(), q);
    expect(read(chosen, x)).toBe(true);
    expect(read(chosen, y)).toBe(true);
    const plain = fresh();
    expect(read(c.ite(q, plain, c.not(plain)), x)).toBe(false);
  });

  it("types a call on rules alone as a rule, so a quantifier takes it", () => {
    const Items = c.object({ xs: c.array(c.int()) }).refine(v => v.xs.$all(item => c.and(item.$gte(1), item.$lte(3))));
    expect(Items.parse({ xs: [1, 3] }).success).toBe(true);
    expect(Items.parse({ xs: [1, 4] }).success).toBe(false);
    const Any = c.object({ xs: c.array(c.int()) }).refine(v => v.xs.$any(item => c.or(item.$lt(0), c.not(item.$lte(5)))));
    expect(Any.parse({ xs: [7] }).success).toBe(true);
  });
});

describe("choose with a condition that may be a constant", () => {
  it("answers the branch a constant picks", () => {
    expect(c.choose(true, 1, 2)).toBe(1);
    expect(c.choose(false, 1, 2)).toBe(2);
  });

  it("still builds an expression for a rule", () => {
    expect(c.choose(p, 1, 2)).not.toBe(1);
    expect(c.choose(c.and(true, p), 1, 2)).toStrictEqual(c.choose(p, 1, 2));
  });

  it("runs a machine whose update folds a constant into its condition", () => {
    const State = c.object({ flag: c.boolean(), count: c.int().min(0).max(1) });
    const machine = c.machine("folded", {
      state: State, command: c.enum(["go"] as const), initial: [{ flag: false, count: 0 }, { flag: true, count: 0 }],
      update: state => ({ state: { flag: state.flag, count: c.choose(c.and(true, state.flag.$eq(true)), 1, 0) } }),
    });
    expect(c.runMachine(machine, { flag: true, count: 0 }, "go").state).toStrictEqual({ flag: true, count: 1 });
    expect(c.runMachine(machine, { flag: false, count: 0 }, "go").state).toStrictEqual({ flag: false, count: 0 });
  });
});

describe("ite over records of booleans", () => {
  it("chooses each field on its own, folding the constants", () => {
    const chosen = c.ite(p, { a: true, b: q, c: false }, { a: false, b: q, c: true });
    expect(chosen.a).toBe(p);
    expect(chosen.b).toMatchObject({ kind: "or" });
    expect(chosen.c).toMatchObject({ kind: "not", rule: p });
    expect(c.ite(true, { a: q }, { a: p })).toStrictEqual({ a: q });
    expect(c.ite(false, { a: q }, { a: p })).toStrictEqual({ a: p });
  });

  it("reads each field like the scalar ite", () => {
    const [yes, no] = [{ a: true, b: p, c: q }, { a: q, b: false, c: p }] as const;
    for (const when of [true, false, p, q] as const) for (const scope of scopes) {
      const chosen = c.ite(when, yes, no);
      for (const key of ["a", "b", "c"] as const) expect(read(chosen[key], scope), key).toBe(read(c.ite(when, yes[key], no[key]), scope));
    }
  });

  it("chooses a record that has a field named like an operator of a rule", () => {
    expect(c.ite(true, { $and: true, a: false }, { $and: false, a: true })).toStrictEqual({ $and: true, a: false });
    const chosen = c.ite(p, { $and: true }, { $and: false });
    expect(chosen.$and).toBe(p);
  });

  it("refuses a record joined to a constant, instead of treating the record as a rule", () => {
    expect(() => c.ite(p, true, { a: true } as never)).toThrow("ite: both branches must be records, or neither");
    expect(() => c.ite(p, { a: true } as never, false)).toThrow("ite: both branches must be records, or neither");
  });

  it("refuses a record whose field only an inherited name matches", () => {
    expect(() => c.ite(p, { toString: true } as never, { a: true } as never)).toThrow("ite: the two records name different fields");
  });

  it("refuses two records that name different fields", () => {
    expect(() => c.ite(p, { a: true }, { b: true } as never)).toThrow("ite: the two records name different fields");
  });
});

describe("select", () => {
  const r = rootTerm<boolean>("r").$eq(true);
  const slots = {
    first: { A: { here: true, fp: p }, B: { here: false, fp: q } },
    second: { A: { here: p, fp: false }, B: { here: q, fp: true } },
    none: { A: { here: false, fp: false }, B: { here: false, fp: false } },
  };

  it("answers the value of the first condition that holds, and the default when none does", () => {
    expect(c.select([[false, p], [true, q], [true, r]], false)).toBe(q);
    expect(c.select([[false, p]], q)).toBe(q);
    expect(c.select([], q)).toBe(q);
  });

  it("chooses records nested to any depth field by field, folding the constants", () => {
    const chosen = c.select([[true, slots.first], [p, slots.second]], slots.none);
    expect(chosen).toStrictEqual(slots.first);
    const open = c.select([[p, slots.first], [q, slots.second]], slots.none);
    expect(open.A.here).toMatchObject({ kind: "or" });
  });

  it("reads each field like a chain of scalar ite", () => {
    const branches = [[p, slots.first], [q, slots.second]] as const;
    const chosen = c.select(branches, slots.none);
    for (const scope of scopes) for (const table of ["A", "B"] as const) for (const key of ["here", "fp"] as const) {
      const expected = [slots.first, slots.second, slots.none].map(slot => slot[table][key]);
      const [yes, other, none] = expected as [boolean | Rule, boolean | Rule, boolean | Rule];
      const scalar = c.ite(p, yes, c.ite(q, other, none));
      expect(read(chosen[table][key], scope), `${table}.${key}`).toBe(read(scalar, scope));
    }
  });

  it("takes records declared as interfaces, nested ones included, and refuses a leaf that is no truth", () => {
    interface Flags { enabled: boolean | Rule }
    interface Table { flags: Flags; here: boolean }
    const [yes, no]: [Table, Table] = [{ flags: { enabled: p }, here: true }, { flags: { enabled: false }, here: false }];
    const chosen = c.select([[q, yes]], no);
    expect(read(chosen.flags.enabled, { p: true, q: true })).toBe(true);
    expect(read(chosen.flags.enabled, { p: true, q: false })).toBe(false);
    // @ts-expect-error a number is no boolean and no rule
    expect(() => c.select([], { count: 1 })).not.toThrow();
  });

  it("refuses, in its type, a leaf that Object.keys would read as a record of its own: an array, a Date, a symbol-keyed field", () => {
    const note = Symbol("note");
    // @ts-expect-error an array is no record of booleans
    c.select([], { list: [true] });
    // @ts-expect-error a Date is no record of booleans
    c.select([], { when: new Date() });
    // @ts-expect-error a symbol-keyed field would be dropped by the walk
    c.select([], { [note]: true });
    // @ts-expect-error a function is no boolean and no rule
    c.select([], { call: () => true });
  });

  it("refuses, in its type, an optional field, which a branch may leave out and the walk then reads as a different field", () => {
    interface Flags { enabled?: boolean }
    const optional: Flags = {};
    // @ts-expect-error an optional field would type-check and then throw for two records naming different fields
    c.select([], optional);
  });

  it("refuses branches that name different fields, or a record joined to a constant", () => {
    expect(() => c.select([[p, { A: { here: true } } as never]], { A: { gone: true } })).toThrow("select: the two records name different fields");
    expect(() => c.select([[p, true as never]], { a: true })).toThrow("select: both branches must be records, or neither");
  });
});

describe("cond", () => {
  const State = c.object({ a: c.boolean(), b: c.boolean(), out: c.enum(["first", "second", "none"] as const) });
  const machine = (branches: (s: c.TermOf<c.Infer<typeof State>>) => readonly (readonly [c.Truth, "first" | "second"])[]) => c.machine("cond", {
    state: State, command: c.enum(["go"] as const), initial: [{ a: false, b: false, out: "none" }],
    update: state => ({ state: { a: state.a, b: state.b, out: c.cond(branches(state), "none") } }),
  });
  const outOf = (m: ReturnType<typeof machine>, a: boolean, b: boolean) => c.runMachine(m, { a, b, out: "none" }, "go").state.out;

  it("answers the branch of the first condition that holds, else the fallback", () => {
    const m = machine(state => [[state.a.$eq(true), "first"], [state.b.$eq(true), "second"]]);
    expect(outOf(m, true, true)).toBe("first");
    expect(outOf(m, false, true)).toBe("second");
    expect(outOf(m, false, false)).toBe("none");
  });

  it("skips a branch whose condition is false and stops at one that is true", () => {
    expect(c.cond([[false, 1], [true, 2], [true, 3]], 4)).toBe(2);
    expect(c.cond([[false, 1]], 4)).toBe(4);
    expect(c.cond([], 4)).toBe(4);
  });
});

describe("a state whose field names are chosen at run time", () => {
  const names = ["x", "y"] as const;
  const State = c.fields(Object.fromEntries(names.map(name => [name, c.boolean()])));
  const machine = c.machine("dynamic", {
    state: State, command: c.enum(["go"] as const), initial: [{ x: true, y: false }],
    update: state => ({ state: { x: state.x, y: c.choose(c.at(state, "x").$eq(true), true, false) } }),
  });

  it("hands a field and the whole state to a function that takes a LooseTerm", () => {
    const equalsTrue = (term: c.LooseTerm) => term.$eq(true);
    const typed = c.machine<Record<string, unknown>, "go">("typed", {
      state: State, command: c.enum(["go"] as const), initial: [{ x: true, y: false }],
      update: state => ({ state: { x: c.choose(equalsTrue(state), false, true), y: c.choose(equalsTrue(c.at(state, "x")), true, false) } }),
    });
    expect(c.runMachine(typed, { x: true, y: false }, "go").state).toStrictEqual({ x: true, y: true });
  });

  it("is read by name without a cast", () => {
    expect(c.runMachine(machine, { x: true, y: false }, "go").state).toStrictEqual({ x: true, y: true });
  });

  it("follows a path of names through nested fields", () => {
    const Inner = c.fields({ here: c.boolean() });
    const Outer = c.fields({ slot: Inner });
    const nested = c.machine("nested", {
      state: Outer, command: c.enum(["go"] as const), initial: [{ slot: { here: false } }],
      update: state => ({ state: { slot: { here: c.choose(c.at(state, "slot", "here").$eq(false), true, false) } } }),
    });
    expect(c.runMachine(nested, { slot: { here: false } }, "go").state).toStrictEqual({ slot: { here: true } });
  });

  it("refuses a name that is an operator of a term, which would read the operator instead of a field", () => {
    expect(() => c.at(rootTerm<Record<string, unknown>>("state"), "$length")).toThrow("at: $length is an operator of a term, not a field name");
  });

  it("reads a name the state does not hold as absent, even where Object.prototype has that name", () => {
    const state = rootTerm<Record<string, unknown>>("state");
    const missing = holds(c.at(state, "missing").$eq("zzz"), { state: { x: true } });
    expect(missing).toBe(true);
    for (const name of ["toString", "constructor", "valueOf", "hasOwnProperty"]) expect(holds(c.at(state, name).$eq("zzz"), { state: { x: true } }), name).toBe(missing);
    expect(holds(c.at(state, "toString").$eq(true), { state: { toString: true } })).toBe(true);
  });

  it("refuses a field named __proto__, which an object cannot hold as a field", () => {
    expect(() => c.fields(Object.fromEntries([["__proto__", c.boolean()]]))).toThrow("fields: __proto__ cannot be the name of a field");
  });

  it("orders what it reads against a number or another field", () => {
    const Counts = c.fields({ n: c.int().min(0).max(3), m: c.int().min(0).max(3) });
    const bigger = c.machine("counts", {
      state: Counts, command: c.enum(["go"] as const), initial: [{ n: 1, m: 2 }],
      update: state => ({ state: { n: c.choose(c.at(state, "n").$lt(c.at(state, "m")), 3, 0), m: state.m } }),
    });
    expect(c.runMachine(bigger, { n: 1, m: 2 }, "go").state).toStrictEqual({ n: 3, m: 2 });
    expect(c.at(rootTerm<Record<string, unknown>>("state"), "n").$gte(2)).toMatchObject({ kind: "compare", operator: ">=" });
  });
});
