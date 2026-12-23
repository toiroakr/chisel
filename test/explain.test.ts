import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { explainMachine, gapSentence, renderExplanation } from "../src/explain.js";
import { lintOverclaims } from "../src/explain-lint.js";
import { orderMachine } from "../examples/order-machine.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

type Order = typeof orderMachine.initial[number];

const specification = (extra: Parameters<typeof v.specifyMachine<Order, never>>[1] = {}) => v.specifyMachine(orderMachine as never, extra as never);

const withLaws = () => v.specifyMachine(orderMachine, {
  invariants: [c.invariant<Order>("received within ordered", state => state.received.$lte(state.ordered), { authority: "ADR-7", limits: "says nothing of timing" })],
  transitions: [c.transition<Order>("received never drops", (before, after) => after.received.$gte(before.received))],
  requires: { allocate: state => state.phase.$eq("approved") },
  reaches: [v.reach<Order>("approved", state => state.phase.$eq("approved")), v.reach<Order>("over-received", state => state.received.$gt(state.ordered))],
});

describe("explainMachine", () => {
  it("states each law in words with the evidence of an exhaustive search", () => {
    const spec = withLaws();
    const explanation = explainMachine(spec, v.checkMachine(spec));
    expect(explanation.verdict).toBe("held");
    expect(explanation.claims).toStrictEqual([
      { kind: "invariant", name: "received within ordered", text: "every reachable state the search reached satisfies $.received <= $.ordered", evidence: "exhausted", authority: "ADR-7", limits: "says nothing of timing" },
      { kind: "transition", name: "received never drops", text: "every step the search reached satisfies $.after.received >= $.before.received", evidence: "exhausted" },
      { kind: "precondition", name: "allocate", text: "allocate changes the state exactly when $.state.phase == \"approved\"", evidence: "exhausted" },
    ]);
  });

  it("preserves excluded steps and faults in a held explanation", () => {
    const spec = withLaws();
    const report = v.checkMachine(spec, { faults: false, where: ({ command }) => command.type !== "allocate" });
    expect(report.status).toBe("held");
    expect(report.leftOut).toBeGreaterThan(0);
    const result = explainMachine(spec, report);
    expect(result.claims.map(claim => claim.evidence)).toStrictEqual(["restricted", "restricted", "restricted"]);
    expect(result.scope.join("\n")).toContain("effect failures and process deaths were excluded");
    expect(result.scope.join("\n")).toContain("steps were left out by where");
    expect(result.claims.find(claim => claim.name === "allocate")?.text).toContain("on the steps searched");
    expect(lintOverclaims("allocate always changes the state.", result)).toHaveLength(1);
  });

  it("reports a goal no run reached as vacuity, apart from one it reached", () => {
    const spec = withLaws();
    const explanation = explainMachine(spec, v.checkMachine(spec));
    expect(explanation.goals).toStrictEqual([
      { name: "approved", status: "reached", commands: [{ type: "submit" }] },
      { name: "over-received", status: "unreached" },
    ]);
    expect(explanation.vacuity).toContain("goal over-received was never reached, so nothing shows the machine can get there");
  });

  it("downgrades a claim to unestablished when a limit cut the search, and says why", () => {
    const spec = withLaws();
    const explanation = explainMachine(spec, v.checkMachine(spec, { maxStates: 1 }));
    expect(explanation.verdict).toBe("undetermined");
    expect(explanation.claims.map(claim => claim.evidence)).toStrictEqual(["unestablished", "unestablished", "unestablished"]);
    expect(explanation.scope.join("\n")).toContain("maxStates");
  });

  it("does not mark a held law refuted because its name sits inside the broken one's", () => {
    const spec = v.specifyMachine(orderMachine, { invariants: [
      c.invariant<Order>("never", state => state.received.$lte(state.ordered)),
      c.invariant<Order>("never approved", state => state.phase.$ne("approved")),
    ] });
    const explanation = explainMachine(spec, v.checkMachine(spec));
    expect(explanation.claims.map(claim => [claim.name, claim.evidence])).toStrictEqual([["never", "unestablished"], ["never approved", "refuted"]]);
  });

  it("words a refuted or unfinished claim without saying every state satisfies it", () => {
    const spec = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never approved", state => state.phase.$ne("approved"))] });
    const refuted = explainMachine(spec, v.checkMachine(spec)).claims[0]!.text;
    expect(refuted).toContain("does not hold");
    expect(refuted).not.toContain("every reachable state");
    const open = withLaws();
    const unfinished = explainMachine(open, v.checkMachine(open, { maxStates: 1 })).claims[0]!.text;
    expect(unfinished).toContain("the search did not finish");
    expect(unfinished).not.toContain("every reachable state");
  });

  it("marks the law a counterexample names as refuted", () => {
    const spec = v.specifyMachine(orderMachine, { invariants: [c.invariant<Order>("never approved", state => state.phase.$ne("approved"))] });
    const explanation = explainMachine(spec, v.checkMachine(spec));
    expect(explanation.verdict).toBe("broken");
    expect(explanation.claims).toMatchObject([{ name: "never approved", evidence: "refuted" }]);
  });

  it("says what was not checked: no mutation run and no liveness law", () => {
    const spec = withLaws();
    const unchecked = explainMachine(spec, v.checkMachine(spec)).unchecked;
    expect(unchecked).toContain("no change to the update was tried, so nothing shows these laws would notice a wrong update (checkMachine mutate: true)");
    expect(unchecked).toContain("no liveness law is declared: only what must never happen is checked, not that anything eventually happens");
  });

  it("lists the changes no law noticed as sensitivity gaps", () => {
    const explanation = explainMachine(orderSpecification, v.checkMachine(orderSpecification, { mutate: true }));
    const counted = explanation.sensitivity!;
    expect(counted.killed + counted.equivalent + counted.gap + counted.undetermined).toBe(counted.total);
    expect(counted.gap).toBeGreaterThan(0);
    expect(counted.gaps).toHaveLength(counted.gap);
    expect(renderExplanation(explanation)).toContain(`  - ${counted.gapSentences[0]}`);
    expect(explanation.unchecked.join("\n")).not.toContain("no change to the update was tried");
  });

  it("downgrades a held claim to sampled when only some starts were searched", () => {
    const spec = specification({ invariants: [c.invariant<Order>("ordered stays", state => state.ordered.$gte(0))] });
    const report = { ...v.checkMachine(spec), sample: { starts: 2, candidates: "10", seed: 1 } };
    expect(explainMachine(spec, report).claims[0]!.evidence).toBe("sampled");
    expect(explainMachine(spec, report).scope.join("\n")).toContain("2 of 10");
  });

  it("downgrades a held claim to assumed when it rests on a declared symmetry", () => {
    const spec = specification({ invariants: [c.invariant<Order>("ordered stays", state => state.ordered.$gte(0))] });
    const report = { ...v.checkMachine(spec), symmetry: { permutations: 6 } };
    expect(explainMachine(spec, report).claims[0]!.evidence).toBe("assumed");
  });

  it("never words a bounded result as universal", () => {
    const spec = withLaws();
    const text = renderExplanation(explainMachine(spec, v.checkMachine(spec)));
    expect(text).toContain("exhausted");
    expect(text).toMatch(/\d+ states/);
    expect(text).not.toMatch(/no bugs|all inputs/i);
  });

  it("says which invariant or transition notices each change, and words a change nobody noticed as an if-sentence", () => {
    const explanation = explainMachine(orderSpecification, v.checkMachine(orderSpecification, { mutate: true }));
    const laws = explanation.claims;
    expect(laws.length).toBeGreaterThan(0);
    for (const claim of laws) expect(claim.noticed).toBeDefined();
    const noticed = laws.flatMap(claim => claim.noticed!);
    expect(noticed.length + explanation.sensitivity!.noticedElsewhere.length).toBe(explanation.sensitivity!.killed);
    expect(explanation.sensitivity!.noticedElsewhere).toHaveLength(1);
    const sentences = explanation.sensitivity!.gapSentences;
    expect(sentences).toHaveLength(explanation.sensitivity!.gap);
    expect(sentences[0]).toMatch(/^if the guard .+ used != instead of ==, nothing would notice$/);
    expect(renderExplanation(explanation)).toContain(`  - ${sentences[0]}`);
    expect(renderExplanation(explanation)).toContain("  - notices: ");
  });

  it("leaves noticed off a claim when no change was tried", () => {
    const explanation = explainMachine(orderSpecification, v.checkMachine(orderSpecification));
    expect(explanation.claims.every(claim => claim.noticed === undefined)).toBe(true);
  });

  it("words each kind of change as an if-sentence", () => {
    expect(gapSentence("change guard: $.x > 1 → constant 1 becomes 2")).toBe("if the guard $.x > 1 compared with 2 instead of 1, nothing would notice");
    expect(gapSentence("change guard: delete the guard a of and(a, b)")).toBe("if the guard a were left out of and(a, b), nothing would notice");
    expect(gapSentence("delete the guard a")).toBe("if the guard a were deleted, so the choice always took its first branch, nothing would notice");
    expect(gapSentence("something new")).toBe("if this change were made (something new), nothing would notice");
  });
});
