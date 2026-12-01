import * as c from "../../../src/lean/index.js";

const expiry = c.behavior("expiry", {
  input: c.variants("state", { recorded: c.object({ expiresAt: c.jsDate(), now: c.jsDate(), name: c.string(), raw: c.rawString() }) }),
  result: c.variants("verdict", { candidate: c.object({ name: c.string() }), keep: c.object({}) }),
  effects: c.variants("kind", {}),
  ensures: clause => [clause.when("candidate only when expired", ["candidate"], input => c.lte(input.expiresAt, input.now))],
});

const decide = c.implement(expiry, { cases: { recorded: c.model("decide", input => ({
  result: c.choose(c.lte(input.expiresAt, input.now), { verdict: "candidate" as const, name: input.name }, { verdict: "keep" as const }),
  effects: [],
})) } });

console.log(c.performSync(decide, { state: "recorded", expiresAt: new Date(1), now: new Date(2), name: "a", raw: "a" }));
