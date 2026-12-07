import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { explainMachine } from "../src/explain.js";
import type { Explanation } from "../src/explain.js";
import { lintOverclaims } from "../src/explain-lint.js";
import { orderMachine } from "../examples/order-machine.js";

type Order = typeof orderMachine.initial[number];

const explained = (evidence: "exhausted" | "sampled" | "assumed" | "refuted" | "unestablished"): Explanation => ({
  machine: "order", verdict: "held", goals: [], vacuity: [], scope: [], unchecked: [],
  claims: [{ kind: "invariant", name: "received within ordered", text: "every reachable state the search reached satisfies $.received <= $.ordered", evidence }],
});

describe("lintOverclaims", () => {
  it("flags a verdict that no bound limits", () => {
    expect(lintOverclaims("The order machine has no bugs.")).toStrictEqual([
      { sentence: "The order machine has no bugs.", phrase: "no bugs", reason: "a search checks the states it reached, never the absence of bugs" },
    ]);
    expect(lintOverclaims("It is bug-free.").map(finding => finding.phrase)).toStrictEqual(["bug-free"]);
  });

  it("flags a universal word in a sentence that says nothing of what was searched", () => {
    const findings = lintOverclaims("The order is always valid.");
    expect(findings).toHaveLength(1);
    expect(findings[0]).toMatchObject({ phrase: "always", reason: "universal wording with no bound: say which states or starts the search reached" });
  });

  it("lets a universal word stand where the sentence names what the search reached", () => {
    expect(lintOverclaims("Every state the search reached satisfies the invariant.")).toStrictEqual([]);
    expect(lintOverclaims("No step in the 30 states reached broke the law.")).toStrictEqual([]);
  });

  it("flags a sentence that names a law whose evidence is only sampled", () => {
    const text = "received within ordered holds for every state the search reached.";
    expect(lintOverclaims(text, explained("exhausted"))).toStrictEqual([]);
    const findings = lintOverclaims(text, explained("sampled"));
    expect(findings).toHaveLength(1);
    expect(findings[0]).toMatchObject({ phrase: "every", reason: "received within ordered has evidence sampled, which does not cover every state" });
  });

  it("flags a named law of weaker evidence in any capitalization, even without a universal word", () => {
    const text = "The Received Within Ordered invariant holds.";
    expect(lintOverclaims(text, explained("exhausted"))).toStrictEqual([]);
    for (const evidence of ["sampled", "assumed", "refuted", "unestablished"] as const) {
      const findings = lintOverclaims(text, explained(evidence));
      expect(findings).toHaveLength(1);
      expect(findings[0]!.reason).toContain(`evidence ${evidence}`);
    }
    expect(lintOverclaims("Received within ordered is sampled.", explained("sampled"))).toStrictEqual([]);
  });

  it("flags a named transition claim of weaker evidence", () => {
    const explanation: Explanation = { ...explained("sampled"), claims: [{ kind: "transition", name: "received never drops", text: "no step lowers received", evidence: "sampled" }] };
    expect(lintOverclaims("received never drops in every run.", explanation)).toHaveLength(1);
  });

  it("does not take a generic within or assuming for a bound, and reads all as universal", () => {
    expect(lintOverclaims("The order is always valid within the rules.")).toHaveLength(1);
    expect(lintOverclaims("All commands succeed.")).toHaveLength(1);
    expect(lintOverclaims("Every command within 30 states succeeds.")).toStrictEqual([]);
  });

  it("names a law only by the whole name, not by a word inside another", () => {
    const explanation: Explanation = { ...explained("sampled"), claims: [{ kind: "invariant", name: "order", text: "x", evidence: "sampled" }] };
    expect(lintOverclaims("The ordering machine has 8 states.", explanation)).toStrictEqual([]);
    expect(lintOverclaims("The order invariant holds.", explanation)).toHaveLength(1);
    const unnamed: Explanation = { ...explained("sampled"), claims: [{ kind: "invariant", name: "", text: "x", evidence: "sampled" }] };
    expect(lintOverclaims("The search reached 8 states.", unnamed)).toStrictEqual([]);
  });

  it("does not split a sentence at a decimal point", () => {
    expect(lintOverclaims("The search reached 1.2 million states, and it never fails.")).toStrictEqual([]);
  });

  it("reads each sentence on its own", () => {
    const findings = lintOverclaims("The search reached 12 states. It always works. Nothing else is claimed.");
    expect(findings.map(finding => finding.sentence)).toStrictEqual(["It always works."]);
  });

  it("passes the sentences explainMachine writes itself", () => {
    const spec = v.specifyMachine(orderMachine, {
      invariants: [c.invariant<Order>("received within ordered", state => state.received.$lte(state.ordered))],
      transitions: [c.transition<Order>("received never drops", (before, after) => after.received.$gte(before.received))],
    });
    const explanation = explainMachine(spec, v.checkMachine(spec));
    expect(lintOverclaims(explanation.claims.map(claim => claim.text).join(" "), explanation)).toStrictEqual([]);
  });
});
