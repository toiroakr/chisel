import * as c from "../../src/runtime.js";
import { expiryCases, type ReadResult } from "./expiry.js";

// The I/O boundary normalizes the read outcome, without normalizing invalid text.
export const Read = c.variants("state", {
  readFailed: c.object({}),
  ...expiryCases,
  recorded: c.object({ ...expiryCases.recorded.shape, now: c.jsDate() }),
});
export const Verdict = c.variants("verdict", {
  candidate: c.object({}),
  keep: c.object({ reason: c.enum(["readFailed", "unset", "invalid", "notExpired"]) }),
});
export type Read = c.Infer<typeof Read>;
export type Verdict = c.Infer<typeof Verdict>;

export const expiryDecision = c.behavior("expiry-pruning", {
  input: Read,
  result: Verdict,
  ensures: e => [
    e.always("candidate iff a recorded expiry has passed", (read, answer) =>
      c.iff(answer.verdict.$eq("candidate"), c.and(read.state.$eq("recorded"), read.expiresAt.$lte(read.now)))),
    e.when("failed read is the exact keep reason", ["keep"], (read, answer) =>
      c.iff(answer.reason.$eq("readFailed"), read.state.$eq("readFailed"))),
    e.when("unset is the exact keep reason", ["keep"], (read, answer) =>
      c.iff(answer.reason.$eq("unset"), read.state.$eq("unset"))),
    e.when("invalid is the exact keep reason", ["keep"], (read, answer) =>
      c.iff(answer.reason.$eq("invalid"), read.state.$eq("invalid"))),
    e.when("recorded future is the exact keep reason", ["keep"], (read, answer) =>
      c.iff(answer.reason.$eq("notExpired"), c.and(read.state.$eq("recorded"), read.expiresAt.$gt(read.now)))),
  ],
});
export const expiryImplementation = c.implement(expiryDecision, {
  cases: {
    readFailed: c.always({ verdict: "keep", reason: "readFailed" }),
    unset: c.always({ verdict: "keep", reason: "unset" }),
    invalid: c.always({ verdict: "keep", reason: "invalid" }),
    recorded: c.model("compare", read => ({
      result: c.choose(read.expiresAt.$lte(read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "notExpired" as const }),
    })),
  },
});
export function decideExpiry(read: ReadResult, now: Date): Verdict {
  return c.decide(expiryImplementation, "error" in read ? { state: "readFailed" }
    : read.expiry.state === "recorded" ? { ...read.expiry, now } : read.expiry);
}
