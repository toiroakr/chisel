import { describeRule } from "./rule.js";
import type { Rule } from "./rule.js";
import type { MachineReport, MachineSpecification } from "./machine-check.js";

export type Evidence = "exhausted" | "sampled" | "assumed" | "refuted" | "unestablished";

export interface Claim {
  readonly kind: "invariant" | "transition" | "precondition";
  readonly name: string;
  readonly text: string;
  readonly evidence: Evidence;
  readonly authority?: string;
  readonly limits?: string;
}

export interface Goal {
  readonly name: string;
  readonly status: "reached" | "unreached" | "undetermined";
  readonly commands?: readonly unknown[];
}

export interface Sensitivity {
  readonly total: number;
  readonly killed: number;
  readonly equivalent: number;
  readonly gap: number;
  readonly undetermined: number;
  readonly gaps: readonly string[];
  readonly omitted: number;
}

export interface Explanation {
  readonly machine: string;
  readonly verdict: MachineReport<unknown, unknown>["status"];
  readonly claims: readonly Claim[];
  readonly goals: readonly Goal[];
  readonly vacuity: readonly string[];
  readonly sensitivity?: Sensitivity;
  readonly scope: readonly string[];
  readonly unchecked: readonly string[];
}

const textOf = (holds: unknown): string => {
  try { return describeRule(holds as Rule); } catch { return "a model expression"; }
};

function evidenceOf(report: MachineReport<unknown, unknown>): Exclude<Evidence, "refuted"> {
  if (report.status !== "held") return "unestablished";
  if (report.symmetry !== undefined || report.assumes?.some(item => item.status !== "held")) return "assumed";
  return report.sample === undefined ? "exhausted" : "sampled";
}

function scopeOf(report: MachineReport<unknown, unknown>): string[] {
  const lines = [`${report.states} states and ${report.transitions} transitions were reached`];
  if (report.reason !== undefined) lines.push(report.reason);
  if (report.fingerprint !== undefined) lines.push(`states were kept as ${report.fingerprint.bits}-bit hashes: the chance that a state was skipped by a collision is at most ${report.fingerprint.collisionBound}`);
  if (report.groups !== undefined) lines.push(`the starts fell into ${report.groups.count} groups, each searched on its own (the largest reached ${report.groups.largest} states)`);
  if (report.symmetry !== undefined) lines.push(`states stand for their orbit under the declared symmetry (${report.symmetry.permutations} permutations tried on each state); the declaration was sampled, not proved, so the result holds if it is true of the machine`);
  if (report.sample !== undefined) lines.push(`${report.sample.starts} of ${report.sample.candidates} starts were searched (seed ${report.sample.seed}); the other starts were not`);
  for (const item of report.assumes ?? []) lines.push(`assumes ${item.name} (${item.detailed} refines ${item.coarse}): ${item.status}`);
  return lines;
}

function sensitivityOf(report: MachineReport<unknown, unknown>): Sensitivity | undefined {
  if (report.mutants === undefined) return undefined;
  const count = (status: string) => report.mutants!.filter(mutant => mutant.status === status).length;
  return {
    total: report.mutants.length, killed: count("killed"), equivalent: count("equivalent"), gap: count("gap"), undetermined: count("undetermined"),
    gaps: report.mutants.filter(mutant => mutant.status === "gap").map(mutant => mutant.description), omitted: report.mutantsOmitted ?? 0,
  };
}

// An explanation says only what the report observed, each claim with the evidence behind it, and never words a bounded result as universal.
export function explainMachine<State, Command>(specification: MachineSpecification<State, Command>, report: MachineReport<State, Command>): Explanation {
  const base = evidenceOf(report as MachineReport<unknown, unknown>);
  const reason = report.counterexample?.reason;
  const evidence = (name: string): Evidence => report.status === "broken" && reason !== undefined && reason.includes(name) ? "refuted" : base;
  const notes = (law: { authority?: string; limits?: string }) => ({
    ...(law.authority === undefined ? {} : { authority: law.authority }), ...(law.limits === undefined ? {} : { limits: law.limits }),
  });
  const claims: Claim[] = [
    ...specification.invariants.map(law => ({ kind: "invariant" as const, name: law.name, text: `every reachable state satisfies ${textOf(law.holds)}`, evidence: evidence(law.name), ...notes(law) })),
    ...specification.transitions.map(law => ({ kind: "transition" as const, name: law.name, text: `every step satisfies ${textOf(law.holds)}`, evidence: evidence(law.name), ...notes(law) })),
    ...Object.entries(specification.requires).map(([tag, holds]) => ({ kind: "precondition" as const, name: tag, text: `${tag} changes the state exactly when ${textOf(holds)}`, evidence: evidence(tag) })),
  ];
  const goals: Goal[] = (report.reached ?? []).map(goal => ({
    name: goal.name, status: goal.status, ...goal.trace === undefined ? {} : { commands: goal.trace.commands },
  }));
  const vacuity = goals.filter(goal => goal.status === "unreached").map(goal => `goal ${goal.name} was never reached, so nothing shows the machine can get there`);
  const sensitivity = sensitivityOf(report as MachineReport<unknown, unknown>);
  const unchecked: string[] = [];
  if (sensitivity === undefined) unchecked.push("no change to the update was tried, so nothing shows these laws would notice a wrong update (checkMachine mutate: true)");
  if (specification.liveness.length === 0 && specification.fair.length === 0) unchecked.push("no liveness law is declared: only what must never happen is checked, not that anything eventually happens");
  if (claims.length === 0) unchecked.push("no invariant, transition or precondition is declared, so a held result says nothing");
  return {
    machine: specification.name, verdict: report.status, claims, goals, vacuity, ...sensitivity === undefined ? {} : { sensitivity },
    scope: scopeOf(report as MachineReport<unknown, unknown>), unchecked,
  };
}

export function renderExplanation(explanation: Explanation): string {
  const lines = [`# ${explanation.machine}: ${explanation.verdict}`, "", "## What is claimed", ""];
  for (const claim of explanation.claims) {
    lines.push(`- ${claim.name}: ${claim.text} [${claim.evidence}]`);
    if (claim.authority !== undefined) lines.push(`  - authority: ${claim.authority}`);
    if (claim.limits !== undefined) lines.push(`  - does not claim: ${claim.limits}`);
  }
  if (explanation.goals.length > 0) lines.push("", "## Goals", "", ...explanation.goals.map(goal => `- ${goal.name}: ${goal.status}${goal.commands === undefined ? "" : ` after ${JSON.stringify(goal.commands)}`}`));
  if (explanation.vacuity.length > 0) lines.push("", "## Vacuity", "", ...explanation.vacuity.map(item => `- ${item}`));
  if (explanation.sensitivity !== undefined) {
    const { total, killed, equivalent, gap, undetermined, gaps, omitted } = explanation.sensitivity;
    lines.push("", "## Sensitivity", "", `- ${total} changes to the update were tried: ${killed} noticed, ${equivalent} changed nothing reachable, ${gap} not noticed, ${undetermined} undetermined${omitted > 0 ? ` (${omitted} more were not tried)` : ""}`);
    for (const description of gaps) lines.push(`  - not noticed: ${description}`);
  }
  lines.push("", "## Scope", "", ...explanation.scope.map(item => `- ${item}`));
  if (explanation.unchecked.length > 0) lines.push("", "## Not checked", "", ...explanation.unchecked.map(item => `- ${item}`));
  return `${lines.join("\n")}\n`;
}
