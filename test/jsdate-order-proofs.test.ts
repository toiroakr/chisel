import { describe, expect, it } from "vitest";
import * as c from "../src/lean/index.js";
import { verify } from "../src/index.js";

const Read = c.variants("state", { readFailed: c.object({}), recorded: c.object({ expiresAt: c.jsDate(), now: c.jsDate() }) });
const Verdict = c.variants("verdict", { candidate: c.object({}), keep: c.object({}) });
const None = c.variants("type", { none: c.object({}) });
type Make = (read: any) => any;

// The one claim, "an expiry that has passed is a candidate and nothing else is", written four equal ways.
const passed: Record<string, Make> = {
  "lte(expiresAt, now)": read => c.lte(read.expiresAt, read.now),
  "gte(now, expiresAt)": read => c.gte(read.now, read.expiresAt),
  "not(gt(expiresAt, now))": read => c.not(c.gt(read.expiresAt, read.now)),
  "not(lt(now, expiresAt))": read => c.not(c.lt(read.now, read.expiresAt)),
};
const notPassed: Record<string, Make> = {
  "gt(expiresAt, now)": read => c.gt(read.expiresAt, read.now),
  "lt(now, expiresAt)": read => c.lt(read.now, read.expiresAt),
  "not(lte(expiresAt, now))": read => c.not(c.lte(read.expiresAt, read.now)),
  "not(gte(now, expiresAt))": read => c.not(c.gte(read.now, read.expiresAt)),
};
const decided: Record<string, Make> = {
  lte: read => c.lte(read.expiresAt, read.now),
  gte: read => c.gte(read.expiresAt, read.now),
  lt: read => c.lt(read.expiresAt, read.now),
  gt: read => c.gt(read.expiresAt, read.now),
};

const implementation = (behavior: any, decide: Make) => c.implement(behavior, {
  cases: ({
    readFailed: c.model("failed", () => ({ result: { verdict: "keep" }, effects: [] })),
    recorded: c.model("recorded", (read: any) => ({ result: c.choose(decide(read), { verdict: "candidate" as const }, { verdict: "keep" as const }), effects: [] })),
  }) as never,
  controls: {},
});

describe("a claim about when a jsDate has passed, in any of its equal forms", () => {
  for (const [written, form] of Object.entries(passed)) {
    const behavior = c.behavior("passed", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [
        clause.always("only a passed expiry is a candidate", (read, answer) => c.or(c.eq(answer.verdict, "keep"), c.and(c.eq(read.state, "recorded"), form(read)))),
        clause.always("a passed expiry is a candidate", (read, answer) => c.or(c.eq(answer.verdict, "candidate"), c.not(c.and(c.eq(read.state, "recorded"), form(read))))),
      ],
    });
    it(`verifies the model that compares with lte, and refutes each other comparison, as ${written}`, () => {
      expect(verify(implementation(behavior, decided.lte!)).status).toBe("verified");
      for (const wrong of ["gte", "lt", "gt"]) expect(verify(implementation(behavior, decided[wrong]!)).status, wrong).toBe("refuted");
    });
  }

  for (const [written, form] of Object.entries(notPassed)) {
    const behavior = c.behavior("not passed", {
      input: Read, result: Verdict, effects: None,
      ensures: clause => [clause.always("a later expiry is kept", (read, answer) => c.or(c.eq(answer.verdict, "keep"), c.eq(read.state, "readFailed"), c.not(form(read))))],
    });
    it(`verifies the model that compares with lte, and refutes gte, as ${written}`, () => {
      expect(verify(implementation(behavior, decided.lte!)).status).toBe("verified");
      expect(verify(implementation(behavior, decided.gte!)).status).toBe("refuted");
    });
  }
});
