import { describe, expect, it } from "vitest";
import * as c from "../src/lean/index.js";
import { verify } from "../src/index.js";

const In = c.variants("k", { r: c.object({ a: c.int(), b: c.int() }) });
const Out = c.variants("t", { ok: c.object({ sum: c.int() }) });
const Effects = c.variants("e", { none: c.object({}) });

describe("a model made with the package root, read by the analyses", () => {
  it("is worked out by verify without any arithmetic builder of the full entry having run", () => {
    const behavior = c.behavior("sum", { input: In, result: Out, effects: Effects });
    const implementation = c.implement(behavior, {
      cases: { r: c.model("r", (x: any) => ({ result: { t: "ok", sum: c.arithmetic("add", x.a, x.b) }, effects: [] })) } as never,
      controls: {},
    });
    const report = verify(implementation);
    expect(report.decisions[0]!.reason).not.toContain("No way to work out");
  });
});
