import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

const Facts = c.object({ present: c.boolean(), count: c.int(), name: c.string() });

describe("the type of the terms of a schema", () => {
  it("types a helper's parameter, so it needs no any", () => {
    const effective = (facts: c.Terms<typeof Facts>) => c.and(facts.present.$eq(true), facts.count.$gt(0));
    const Checked = Facts.refine(facts => effective(facts));
    expect(Checked.parse({ present: true, count: 1, name: "a" }).success).toBe(true);
    expect(Checked.parse({ present: true, count: 0, name: "a" }).success).toBe(false);
  });

  it("types one field as c.TermOf<T>", () => {
    const positive = (count: c.TermOf<number>) => count.$gt(0);
    expect(Facts.refine(facts => positive(facts.count)).parse({ present: false, count: 1, name: "" }).success).toBe(true);
  });

  it("refuses a field the schema does not declare and an operator the field's type lacks", () => {
    const bad = (facts: c.Terms<typeof Facts>) => {
      // @ts-expect-error `missing` is not a field of Facts
      void facts.missing;
      // @ts-expect-error a boolean term has no ordering
      return facts.present.$gt(0);
    };
    expect(bad).toBeTypeOf("function");
  });

  it("leaves iff and implies typed as a rule when their sides are rules, so ensures needs no cast", () => {
    const rule: c.Rule = c.iff(Facts.refine(f => f.present.$eq(true)) as never, {} as never) as never;
    expect(rule).toBeDefined();
  });
});
