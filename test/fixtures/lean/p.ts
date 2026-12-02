import * as c from "../../../src/lean/index.js";

const prune = c.behavior("prune", {
  input: c.variants("state", { listed: c.object({ expiresAt: c.jsDate(), recheckedExpiry: c.jsDate(), now: c.jsDate() }), unlisted: c.object({}) }),
  result: c.variants("verdict", { deleted: c.object({}), kept: c.object({}) }),
  effects: c.variants("type", { recheckExpiry: c.object({}), deleteWorkspace: c.object({}) }),
  ensures: clause => [
    c.given("a deletion follows a passed expiry", ["listed"], (read, answer) => c.or(c.eq(answer.verdict, "kept"), c.lte(read.recheckedExpiry, read.now))),
  ],
  protocol: c.protocol(rule => [
    rule.before("recheckExpiry", "deleteWorkspace"),
    rule.only("deleteWorkspace", read => c.lte(read.recheckedExpiry, read.now)),
    rule.atMostOnce("deleteWorkspace"),
  ]),
});

const decide = c.implement(prune, { cases: {
  unlisted: c.model("unlisted", () => ({ result: { verdict: "kept" as const }, effects: [] })),
  listed: c.model("listed", read => ({
    result: c.choose(c.lte(read.recheckedExpiry, read.now), { verdict: "deleted" as const }, { verdict: "kept" as const }),
    effects: c.choose(c.lte(read.recheckedExpiry, read.now), [{ type: "recheckExpiry" as const }, { type: "deleteWorkspace" as const }], [{ type: "recheckExpiry" as const }]),
  })),
} });

console.log(c.performSync(decide, { state: "listed", expiresAt: new Date(1), recheckedExpiry: new Date(1), now: new Date(2) }));
