import { describe, expect, it } from "vitest";
import { runCommand } from "@politty/zod";
import { writeFileSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import * as c from "../src/index.js";
import { cli } from "../src/cli.js";
import { compareTrust, verificationEvidence } from "../src/verification.js";

describe("verification evidence", () => {
  it("separates results from trust decisions and detects a changed reason", () => {
    const lookup = c.behavior("lookup", { input: c.object({}), result: c.boolean() });
    const evidence = verificationEvidence({
      cache: { kind: "external", implementation: c.external(lookup, "tested by the adapter") },
      order: { kind: "machine", symmetry: [{ names: ["a", "b"] }], report: { status: "held", states: 3, transitions: 6,
        faults: false, leftOut: 4, symmetry: { permutations: 2 }, mutants: [{ status: "gap", description: "allow ties", accepted: "ties are interchangeable" }] } },
      live: { kind: "replay", report: { status: "failed", replayed: 1, states: 2, leftOut: 2, failure: { start: {}, steps: [], reason: "replay mismatch" } } },
      calls: { kind: "protocol", report: { status: "passed", checked: 3, exhaustive: false, failures: [] } },
      proof: { kind: "lean", report: { status: "proved", scope: "integers", engine: "lean",
        source: "", signedZero: "not told apart", assumptions: ["x: invariant"], hypotheses: ["x ≥ 0"], axioms: ["propext"] } },
    });
    expect(evidence.checks.map(c => c.status)).toStrictEqual(["assumed", "held", "failed", "passed", "proved"]);
    expect(evidence.checks.find(c => c.subject === "order")?.scope).toContain("effect failures and process deaths excluded, 4 steps left out");
    expect(evidence.checks.find(c => c.subject === "live")?.scope).toContain("2 steps left out");
    expect(evidence.assumptions.map(a => a.kind)).toStrictEqual([
      "external lookup", "symmetry", "accepted gap allow ties", "Lean axiom", "Lean hypothesis", "signed zero",
    ]);
    const previous = JSON.parse(JSON.stringify(evidence));
    previous.assumptions[0].reason = "old reason";
    expect(compareTrust(evidence, previous).added).toStrictEqual([evidence.assumptions[0]]);
    expect(compareTrust(evidence, previous).removed).toStrictEqual([previous.assumptions[0]]);
    const changed = { ...evidence, assumptions: evidence.assumptions.map(a => ({ ...a, reason: a.reason.replace("≥ 0", "≥ 1") })) };
    expect(compareTrust(changed, evidence).added).toHaveLength(1);
    expect(compareTrust({ ...evidence, assumptions: [...evidence.assumptions, evidence.assumptions[0]!] }, evidence).added).toHaveLength(1);
    expect(() => compareTrust(evidence, {})).toThrow(/baseline/);
    expect(() => verificationEvidence({ clock: { kind: "assumption", reason: " " } })).toThrow(/reason/);
  });

  it("distinguishes direct-reset replay evidence from command sequences", () => {
    const evidence = verificationEvidence({
      direct: { kind: "replay", report: { status: "passed", replayed: 3, states: 2, resetTo: "state" } },
      sequence: { kind: "replay", report: { status: "passed", replayed: 3, states: 2 } },
    });
    expect(evidence.checks[0]?.scope).toContain("individual commands from modeled states (preceding command sequences not replayed)");
    expect(evidence.checks[1]?.scope).toContain("3 sequences");
  });

  it("checks the exported report against a reviewed baseline", async () => {
    const folder = mkdtempSync(join(tmpdir(), "chisel-trust-"));
    try {
      const file = join(folder, "evidence.mjs"), baseline = join(folder, "baseline.json");
      const report = verificationEvidence({ clock: { kind: "assumption", reason: "monotonic clock" } });
      writeFileSync(file, "export const evidence = " + JSON.stringify(report));
      const run = (...args: string[]) => runCommand(cli, ["trust", file, ...args], { captureLogs: true });
      expect((await run()).exitCode).toBe(0);
      writeFileSync(baseline, JSON.stringify(report));
      expect((await run("--baseline", baseline)).exitCode).toBe(0);
      writeFileSync(baseline, JSON.stringify({ ...report, assumptions: [] }));
      expect((await run("--baseline", baseline)).error?.message).toMatch(/assumptions need review/);
    } finally { rmSync(folder, { recursive: true }); }
  });
});
