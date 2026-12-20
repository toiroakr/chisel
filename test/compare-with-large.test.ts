import { describe, expect, it } from "vitest";
import { SpecificationError, and, behavior, boolean, choose, compareWith, cond, enum as enumOf, implement, int, matchValue, object, or, variants, type Rule, type SchemaTerms } from "../src/index.js";

describe("compareWith over a schema of 200000 inputs", () => {
  const Wide = behavior("wide", {
    input: object({ a: int().min(1).max(100), b: int().min(1).max(100), d: int().min(1).max(20) }),
    result: enumOf(["ok"]),
  });
  const wide = implement(Wide, { model: () => cond([], "ok") });

  it("names the limit where the schema holds more inputs than it", () => {
    let thrown: unknown;
    try { compareWith(wide, { reference: () => "ok" as const }); } catch (error) { thrown = error; }
    expect(thrown).toBeInstanceOf(SpecificationError);
    expect((thrown as Error).message).toContain("more than 100000 inputs");
  });

  it("compares every input once the limit is raised past them", () => {
    const report = compareWith(wide, { reference: () => "ok" as const, limit: 1_000_000 });
    expect(report.compared).toBe(200_000);
    expect(report.mismatches).toStrictEqual([]);
  }, 60_000);
});

describe("compareWith over a model of many conditions", () => {
  const FIELDS = ["a_b,c", "a,b_c", "a,b,c", "a,b"] as const;
  const NAMES = ["", "idx_a_b_c", "by_hand"] as const;
  const Slot = object({ fields: enumOf(FIELDS), unique: boolean(), name: enumOf(NAMES) });
  const Third = variants("given", { no: object({}), yes: Slot });
  const Declared = behavior("declare indexes", { input: object({ first: Slot, second: Slot, third: Third }), result: enumOf(["rejected", "kept"]) });
  const keyOf = (fields: string, name: string) => name || `idx_${fields.replaceAll(",", "_")}`;
  const KEYS = [...new Set(FIELDS.flatMap(fields => NAMES.map(name => keyOf(fields, name))))];
  type SlotTerm = SchemaTerms<typeof Slot>;
  const goesBy = (slot: SlotTerm, key: string): Rule =>
    or(...FIELDS.flatMap(fields => NAMES.filter(name => keyOf(fields, name) === key).map(name => and(slot.fields.$eq(fields), slot.name.$eq(name))))) as Rule;
  const clash = (left: SlotTerm, right: SlotTerm): Rule => or(...KEYS.map(key => and(goesBy(left, key), goesBy(right, key)))) as Rule;
  const constant = implement(Declared, { model: () => cond([], "kept") });
  const clashing = implement(Declared, {
    model: input => choose(clash(input.first, input.second), "rejected" as const, matchValue(Third, input.third, {
      no: () => "kept" as const,
      yes: third => choose(or(clash(input.first, third), clash(input.second, third)), "rejected" as const, "kept" as const),
    })),
  });
  const timed = (implementation: typeof constant) => {
    const started = performance.now();
    const report = compareWith(implementation, { reference: () => "kept" as const });
    return { ms: performance.now() - started, report };
  };

  it("does not read the whole model again for every input", () => {
    timed(constant);
    const [flat, modelled] = [timed(constant), timed(clashing)];
    expect(modelled.report.compared).toBe(14_400);
    expect(modelled.report.mismatches.length).toBeGreaterThan(0);
    expect(modelled.ms).toBeLessThan(flat.ms * 5);
  });
});
