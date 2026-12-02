import { it, expect } from "vitest";
import * as c from "../src/lean/index.js";
import * as full from "../src/index.js";
it("analyses the model it executes, whatever the caller does to the template afterwards", () => {
  const Out = c.variants("t", { ok: c.object({ word: c.string() }) });
  const b = c.behavior("w", { input: c.variants("k", { r: c.object({}) }), result: Out, effects: c.variants("e", { none: c.object({}) }) });
  const template = { result: { t: "ok" as const, word: "before" }, effects: [] as never[] };
  const decision = c.model("r", () => template as never);
  const impl = c.implement(b, { cases: { r: decision } as never, controls: {} });
  template.result.word = "after";
  expect(c.performSync(impl, { k: "r" } as never).result).toStrictEqual({ t: "ok", word: "before" });
  expect(JSON.stringify((decision as any).runs)).toContain("before");
  expect(JSON.stringify((decision as any).runs)).not.toContain("after");
});
