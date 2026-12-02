import { it, expect } from "vitest";
import * as c from "../src/lean/index.js";
import { feasibilityOf } from "../src/feasibility.js";
import { feasibilityScope } from "../src/guard-borders.js";
import { positionTerm } from "../src/rule.js";
const emptyEffects = c.variants("type", { none: c.object({}) });
for (const kind of ["int", "jsDate"]) it("range " + kind, () => {
  const mk = (lo: number, hi: number, loEx: boolean) => {
    const v = (n: number) => (kind === "int" ? n : new Date(n));
    const base = kind === "int" ? c.int() : c.jsDate();
    return c.pipe(base as any, loEx ? c.check((s: any) => c.gt(s, v(lo) as never)) : c.min(v(lo) as never), c.max(v(hi) as never));
  };
  const P = c.variants("kind", { request: c.object({ a: mk(0, 2, true), b: mk(1, 2, false) }) });
  const b = c.behavior("p", { input: P, result: c.int(), effects: emptyEffects });
  const scope = feasibilityScope(b as never, "request");
  const ge = { kind: "compare", operator: ">=", left: positionTerm(["a"], "value"), right: positionTerm(["b"], "value") } as any;
  expect(feasibilityOf({ steps: [{ distinction: ge, outcome: true }] } as never, scope).kind).toBe("feasible");
});
