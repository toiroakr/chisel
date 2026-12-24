// An independent, equivalent fixture of the explicit effectful API style.
// It intentionally has the same five proof obligations as the compact version.
import * as c from "../../src/runtime.js";
import type { ReadResult } from "./expiry.js";

const Read = c.variants("state", {
  readFailed: c.object({}),
  unset: c.object({}),
  invalid: c.object({ value: c.rawString() }),
  recorded: c.object({
    expiresAt: c.jsDate(),
    now: c.jsDate(),
  }),
});
const Verdict = c.variants("verdict", {
  candidate: c.object({}),
  keep: c.object({ reason: c.enum(["readFailed", "unset", "invalid", "notExpired"]) }),
});
export type BaselineVerdict =
  | { verdict: "candidate" }
  | { verdict: "keep"; reason: "readFailed" | "unset" | "invalid" | "notExpired" };

export const baseline = c.behavior("explicit-expiry-pruning", {
  input: Read,
  result: Verdict,
  effects: c.variants("type", { none: c.object({}) }),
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
export const baselineImplementation = c.implement(baseline, {
  cases: {
    readFailed: c.model("read-error", () => ({
      result: { verdict: "keep", reason: "readFailed" },
      effects: [],
    })),
    unset: c.model("no-expiry", () => ({
      result: { verdict: "keep", reason: "unset" },
      effects: [],
    })),
    invalid: c.model("invalid-expiry", () => ({
      result: { verdict: "keep", reason: "invalid" },
      effects: [],
    })),
    recorded: c.model("compare-dates", read => ({
      result: c.choose(read.expiresAt.$lte(read.now), { verdict: "candidate" as const }, { verdict: "keep" as const, reason: "notExpired" as const }),
      effects: [],
    })),
  },
  controls: {},
});

export function baselineDecide(read: ReadResult, now: Date): BaselineVerdict {
  const input: c.Infer<typeof Read> = "error" in read
    ? { state: "readFailed" }
    : read.expiry.state === "recorded"
      ? { state: "recorded", expiresAt: read.expiry.expiresAt, now }
      : read.expiry;
  return c.performSync(baselineImplementation, input).result;
}
