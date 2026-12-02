import { it, expect } from "vitest";
import { Decimal } from "../src/decimal-js.js";
import * as c from "../src/lean/index.js";
import * as full from "../src/index.js";

it("hands a decimal input to the decision as the decimal it is, not a copy that lost its class", () => {
  const In = c.variants("k", { r: c.object({ price: (full as any).decimal(2) }) });
  const Out = c.variants("t", { ok: c.object({}) });
  const behavior = c.behavior("price", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }) });
  const seen: any[] = [];
  const probe = c.implement(behavior, { cases: { r: { kind: "decision", id: "p", run: (scope: any) => { seen.push(scope); return { result: { t: "ok" }, effects: [] }; } } } as never, controls: {} } as never);
  c.performSync(probe, { k: "r", price: new Decimal("12.50") } as never);
  expect(Decimal.isDecimal(seen[0].price)).toBe(true);
});
