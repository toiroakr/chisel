import * as c from "../../../src/runtime.js";

export const expiry = c.behavior("expiry", {
  input: c.variants("kind", { decide: c.object({ current: c.jsDate(), next: c.jsDate(), name: c.string(), raw: c.rawString() }) }),
  result: c.variants("kind", { candidate: c.object({ name: c.string() }), keep: c.object({}) }),
  effects: c.variants("kind", {}),
});

export const decide = c.implement(expiry, { cases: { decide: c.model("decide", input => ({
  result: c.choose(input.next.$gt(input.current), { kind: "candidate" as const, name: "x" }, { kind: "keep" as const }),
  effects: [],
})) } });

export const run = (): unknown => c.performSync(decide, { kind: "decide", current: new Date(0), next: new Date(1), name: "a", raw: "a" }, {});
