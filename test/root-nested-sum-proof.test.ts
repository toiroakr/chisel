import { it, expect } from "vitest";
import * as c from "../src/lean/index.js";
import { verify } from "../src/index.js";
it("verifies a root-built model branching on a nested sum whose case declares its tag", () => {
  const Sub = c.variants("kind", { a: c.object({ kind: c.literal("a"), x: c.int() }), b: c.object({ y: c.int() }) });
  const In = c.variants("k", { r: c.object({ sub: Sub }) });
  const Out = c.variants("t", { ok: c.object({ n: c.int() }) });
  const b = c.behavior("nested", { input: In, result: Out, effects: c.variants("e", { none: c.object({}) }) });
  const impl = c.implement(b, { cases: { r: c.model("r", (i: any) => ({ result: c.choose(c.eq(i.sub.kind, "a"), { t: "ok", n: i.sub.x }, { t: "ok", n: i.sub.y }), effects: [] })) } as never, controls: {} });
  const report = verify(impl);
  expect(report.decisions[0]!.reason).not.toMatch(/TypeError|refine/);
  expect(report.status).toBe("verified");
});
