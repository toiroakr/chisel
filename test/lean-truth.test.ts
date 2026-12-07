import { describe, expect, it } from "vitest";
import * as lean from "../src/lean/index.js";

const input = lean.variants("state", { on: lean.object({ p: lean.boolean(), q: lean.boolean() }) });
const result = lean.variants("verdict", { yes: lean.object({}), no: lean.object({}) });
const effects = lean.variants("kind", {});
const verdict = lean.behavior("verdict", { input, result, effects });

type Combine = (p: lean.Rule, q: lean.Rule) => boolean | lean.Rule;
const run = (combine: Combine, p: boolean, q: boolean) => {
  const decide = lean.implement(verdict, { cases: { on: lean.model("on", state => ({
    result: lean.choose(combine(lean.eq(state.p, true), lean.eq(state.q, true)), { verdict: "yes" as const }, { verdict: "no" as const }),
    effects: [],
  })) } });
  return lean.performSync(decide, { state: "on" as const, p, q }).result.verdict === "yes";
};
const seen = (use: Combine) => {
  let found: boolean | lean.Rule | undefined;
  lean.implement(verdict, { cases: { on: lean.model("on", state => {
    found = use(lean.eq(state.p, true), lean.eq(state.q, true));
    return { result: { verdict: "no" as const }, effects: [] };
  }) } });
  return found;
};

describe("boolean combinators of the function-based runtime", () => {
  it("fold the constants a rule is joined to", () => {
    expect(seen((p, q) => lean.and(true, p, q))).toMatchObject({ kind: "and" });
    expect(seen((p) => lean.and(true, p))).toMatchObject({ kind: "compare" });
    expect(seen((p) => lean.and(false, p))).toBe(false);
    expect(seen((p) => lean.or(false, p))).toMatchObject({ kind: "compare" });
    expect(seen((p) => lean.or(true, p))).toBe(true);
    expect(lean.not(true)).toBe(false);
    expect(seen((p) => lean.not(p))).toMatchObject({ kind: "not" });
  });

  it("fold implies, iff and ite where a side is a constant, instead of building rules", () => {
    expect(seen(p => lean.implies(false, p))).toBe(true);
    expect(seen(p => lean.implies(p, true))).toBe(true);
    expect(seen(p => lean.implies(true, p))).toMatchObject({ kind: "compare" });
    expect(seen(p => lean.implies(p, false))).toMatchObject({ kind: "not" });
    expect(seen(p => lean.iff(true, p))).toMatchObject({ kind: "compare" });
    expect(seen(p => lean.iff(false, p))).toMatchObject({ kind: "not" });
    expect(seen((p, q) => lean.ite(true, p, q))).toMatchObject({ kind: "compare" });
    expect(seen((p, q) => lean.ite(false, p, q))).toMatchObject({ kind: "compare" });
    expect(seen(p => lean.ite(p, true, false))).toMatchObject({ kind: "compare" });
  });

  it("still build a rule from rules alone, as they always did", () => {
    expect(seen((p, q) => lean.and(p, q))).toMatchObject({ kind: "and", rules: [{ kind: "compare" }, { kind: "compare" }] });
    expect(seen(() => lean.and())).toMatchObject({ kind: "and", rules: [] });
    expect(seen((p, q) => lean.or(p, q))).toMatchObject({ kind: "or" });
  });

  it("read like the boolean operators on every mix of constants and rules", () => {
    const operands: readonly ((p: lean.Rule, q: lean.Rule) => boolean | lean.Rule)[] = [() => true, () => false, p => p, (_p, q) => q];
    for (const a of operands) for (const b of operands) for (const [p, q] of [[true, true], [true, false], [false, true], [false, false]] as const) {
      const [x, y] = [run((l, r) => a(l, r), p, q), run((l, r) => b(l, r), p, q)];
      expect(run((l, r) => lean.and(a(l, r), b(l, r)), p, q), "and").toBe(x && y);
      expect(run((l, r) => lean.or(a(l, r), b(l, r)), p, q), "or").toBe(x || y);
      expect(run((l, r) => lean.not(a(l, r)), p, q), "not").toBe(!x);
      expect(run((l, r) => lean.implies(a(l, r), b(l, r)), p, q), "implies").toBe(!x || y);
      expect(run((l, r) => lean.iff(a(l, r), b(l, r)), p, q), "iff").toBe(x === y);
      for (const third of operands) expect(run((l, r) => lean.ite(a(l, r), b(l, r), third(l, r)), p, q), "ite").toBe(x ? y : run((l, r) => third(l, r), p, q));
    }
  });

  it("choose the branch a constant condition picks", () => {
    expect(lean.choose(true, 1, 2)).toBe(1);
    expect(lean.choose(false, 1, 2)).toBe(2);
  });
});
