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
