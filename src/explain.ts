import { isRule } from "./guard-scope.js";
import { describeRule } from "./rule.js";
import type { Rule } from "./rule.js";
import { examplesOf } from "./explain-examples.js";
import type { ExampleOptions, LawExample } from "./explain-examples.js";
import { violationOf } from "./machine-check.js";
import type { MachineReport, MachineSpecification } from "./machine-check.js";

export type Evidence = "exhausted" | "restricted" | "sampled" | "assumed" | "refuted" | "unestablished";

export interface Claim {
  readonly kind: "invariant" | "transition" | "event" | "precondition";
  readonly name: string;
  readonly text: string;
  readonly evidence: Evidence;
  readonly description?: string;
  readonly authority?: string;
  readonly limits?: string;
  // Concrete cases of the law, only when `explainMachine` is asked for examples.
  readonly examples?: readonly LawExample[];
  // Only with `mutate`: the changes to the update this law was the one to reject (a change breaking several laws is listed under the first the check named).
  readonly noticed?: readonly string[];
}

export type { LawExample, ExampleOptions } from "./explain-examples.js";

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
  // One sentence per gap: "if the guard G used != instead of ==, nothing would notice".
  readonly gapSentences: readonly string[];
  // Killed changes no declared law named, such as one the state schema's own constraints refused.
  readonly noticedElsewhere: readonly string[];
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

export const textOf = (holds: unknown): string => {
  if (!isRule(holds) && (holds as { kind?: unknown } | null)?.kind !== "relation") return "a model expression";
  try { return describeRule(holds as Rule); } catch { return "a model expression"; }
};

const restricted = (report: MachineReport<unknown, unknown>): boolean => report.faults === false || (report.leftOut ?? 0) > 0;

function evidenceOf(report: MachineReport<unknown, unknown>): Exclude<Evidence, "refuted"> {
  if (report.status !== "held") return report.status === "undetermined" && report.sample !== undefined ? "sampled" : "unestablished";
  if (report.symmetry !== undefined || report.assumes?.some(item => item.status !== "held")) return "assumed";
  if (report.sample !== undefined) return "sampled";
  return restricted(report) ? "restricted" : "exhausted";
}

function scopeOf(report: MachineReport<unknown, unknown>): string[] {
  const lines = [`${report.states} states and ${report.transitions} transitions were reached`];
  if (report.reason !== undefined) lines.push(report.reason);
  if (report.faults === false) lines.push("effect failures and process deaths were excluded from the search");
  if (report.leftOut !== undefined) lines.push(`${report.leftOut} steps were left out by where`);
  if (report.fingerprint !== undefined) lines.push(`states were kept as ${report.fingerprint.bits}-bit hashes: the chance that a state was skipped by a collision is at most ${report.fingerprint.collisionBound}`);
  if (report.groups !== undefined) lines.push(`the starts fell into ${report.groups.count} groups, each searched on its own (the largest reached ${report.groups.largest} states)`);
  if (report.symmetry !== undefined) lines.push(`states stand for their orbit under the declared symmetry (${report.symmetry.permutations} permutations tried on each state); the declaration was sampled, not proved, so the result holds if it is true of the machine`);
  if (report.sample !== undefined) lines.push(`${report.sample.starts} of ${report.sample.candidates} starts were searched (seed ${report.sample.seed}); the other starts were not`);
  for (const item of report.assumes ?? []) lines.push(`assumes ${item.name} (${item.detailed} refines ${item.coarse}): ${item.status}`);
  return lines;
}

// A gap worded for a reader: what the guard would be instead of what it is. A change this does not recognise keeps its own description.
export function gapSentence(written: string): string {
  const description = written.replace(/^change guard: (?=delete the guard )/, "");
  const flipped = /^change guard: (.+) → (\S+) becomes (\S+)$/.exec(description);
  if (flipped !== null && /^[<>=!]/.test(flipped[2]!)) return `if the guard ${flipped[1]} used ${flipped[3]} instead of ${flipped[2]}, nothing would notice`;
  const moved = /^change guard: (.+) → constant (.+) becomes (.+)$/.exec(description);
  if (moved !== null) return `if the guard ${moved[1]} compared with ${moved[3]} instead of ${moved[2]}, nothing would notice`;
  const part = /^delete the guard (.+) of (.+)$/.exec(description);
  if (part !== null) return `if the guard ${part[1]} were left out of ${part[2]}, nothing would notice`;
  const whole = /^delete the guard (.+)$/.exec(description);
  if (whole !== null) return `if the guard ${whole[1]} were deleted, so the choice always took its first branch, nothing would notice`;
  return `if this change were made (${written}), nothing would notice`;
}

function sensitivityOf(report: MachineReport<unknown, unknown>): Sensitivity | undefined {
  if (report.mutants === undefined) return undefined;
  const count = (status: string) => report.mutants!.filter(mutant => mutant.status === status).length;
  return {
    total: report.mutants.length, killed: count("killed"), equivalent: count("equivalent"), gap: count("gap"), undetermined: count("undetermined"),
    gaps: report.mutants.filter(mutant => mutant.status === "gap").map(mutant => mutant.description),
    gapSentences: report.mutants.filter(mutant => mutant.status === "gap").map(mutant => gapSentence(mutant.description)), omitted: report.mutantsOmitted ?? 0,
    noticedElsewhere: [],
  };
}

// An explanation says only what the report observed, each claim with the evidence behind it, and never words a bounded result as universal.
export function explainMachine<State, Command>(specification: MachineSpecification<State, Command>, report: MachineReport<State, Command>, options: { readonly examples?: boolean | ExampleOptions } = {}): Explanation {
  const base = evidenceOf(report as MachineReport<unknown, unknown>);
  const trace = report.counterexample;
  // The law the counterexample breaks is found by identity, never by name, since one law's name may sit inside another's.
  const broken = report.status === "broken" && trace !== undefined ? violationOf(specification, trace.steps)?.law : undefined;
  const evidence = (law: object): Evidence => broken === law ? "refuted" : base;
  const refusedInitially = (name: string) => trace?.reason === `Initial state violates ${name}`;
  const refusedPrecondition = (tag: string) => report.status === "broken" && broken === undefined && trace !== undefined && trace.reason.startsWith(`${tag} `);
  const wording = (kind: "reachable state" | "step", state: Evidence, rule: string): string => {
    const subject = kind === "step" ? "step" : "state";
    switch (state) {
      case "exhausted": return `every ${kind} the search reached satisfies ${rule}`;
      case "assumed": return `every ${kind} the search reached satisfies ${rule}, if the declared assumption holds`;
      case "restricted": return `no ${subject} searched broke ${rule}; excluded steps or outcomes were not checked`;
      case "sampled": return `no ${subject} reached from the sampled starts broke ${rule}; the other starts were not searched`;
      case "refuted": return `does not hold: a ${subject} the search reached breaks ${rule}`;
      case "unestablished": return `no ${subject} searched so far broke ${rule}, but the search did not finish`;
    }
  };
  const evidenceOfInvariant = (law: { name: string }): Evidence => refusedInitially(law.name) ? "refuted" : evidence(law);
  const notes = (law: { description?: string; authority?: string; limits?: string }) => ({
    ...(law.description === undefined ? {} : { description: law.description }), ...(law.authority === undefined ? {} : { authority: law.authority }), ...(law.limits === undefined ? {} : { limits: law.limits }),
  });
  const found = options.examples === undefined || options.examples === false ? undefined : examplesOf(specification, options.examples === true ? {} : options.examples);
  const exampled = (claim: Claim): Claim => {
    if (found === undefined) return claim;
    const list = claim.kind === "invariant" ? [found.invariants.get(claim.name)] : claim.kind === "precondition" ? found.preconditions.get(claim.name) ?? [] : [];
    const examples = list.filter((example): example is LawExample => example !== undefined);
    return claim.kind === "transition" || claim.kind === "event" ? claim : { ...claim, examples };
  };
  const plain: Claim[] = [
    ...specification.invariants.map(law => ({ kind: "invariant" as const, name: law.name, text: wording("reachable state", evidenceOfInvariant(law), textOf(law.holds)), evidence: evidenceOfInvariant(law), ...notes(law) })),
    ...specification.transitions.map(law => ({ kind: "transition" as const, name: law.name, text: wording("step", evidence(law), textOf(law.holds)), evidence: evidence(law), ...notes(law) })),
    ...(specification.events ?? []).map(law => ({ kind: "event" as const, name: law.name, text: wording("step", evidence(law), textOf(law.holds)), evidence: evidence(law) })),
    ...Object.entries(specification.requires).map(([tag, holds]) => ({ kind: "precondition" as const, name: tag, text: restricted(report as MachineReport<unknown, unknown>) ? `on the steps searched, ${tag} changes the state exactly when ${textOf(holds)}; excluded steps or outcomes were not checked` : `${tag} changes the state exactly when ${textOf(holds)}`, evidence: (refusedPrecondition(tag) ? "refuted" : base) as Evidence })),
  ];
  // Each killed change goes to the law its counterexample breaks first, found by identity, or to the precondition whose refusal it names.
  const noticedBy = new Map<unknown, string[]>();
  for (const mutant of report.mutants ?? []) {
    if (mutant.status !== "killed" || mutant.counterexample === undefined) continue;
    const law = violationOf(specification, mutant.counterexample.steps)?.law;
    const reason = mutant.counterexample.reason;
    const tag = law === undefined ? Object.keys(specification.requires).find(name => reason.startsWith(`${name} changed the state `) || reason.startsWith(`${name} left the state unchanged `)) : undefined;
    const key = law ?? tag;
    if (key !== undefined) noticedBy.set(key, [...noticedBy.get(key) ?? [], mutant.description]);
  }
  const lawOf = (claim: Claim): unknown => claim.kind === "invariant" ? specification.invariants.find(law => law.name === claim.name)
    : claim.kind === "transition" ? specification.transitions.find(law => law.name === claim.name)
    : claim.kind === "event" ? specification.events?.find(law => law.name === claim.name) : claim.name;
  const attributed = new Set([...noticedBy.values()].flat());
  const elsewhere = (report.mutants ?? []).filter(mutant => mutant.status === "killed" && !attributed.has(mutant.description)).map(mutant => mutant.description);
  const withNoticed = (claim: Claim): Claim => report.mutants === undefined ? claim : { ...claim, noticed: noticedBy.get(lawOf(claim)) ?? [] };
  const claims = plain.map(exampled).map(withNoticed);
  const goals: Goal[] = (report.reached ?? []).map(goal => ({
    name: goal.name, status: goal.status, ...goal.trace === undefined ? {} : { commands: goal.trace.commands },
  }));
  const vacuity: string[] = goals.filter(goal => goal.status === "unreached").map(goal => `goal ${goal.name} was never reached, so nothing shows the machine can get there`);
  // Said only where every state the machine reaches was looked at, since a cut search shows nothing of the states it did not reach.
  if (found !== undefined && found.exhaustive) {
    for (const claim of claims) {
      if (claim.kind === "precondition" && !claim.examples!.some(example => example.kind === "accepted")) {
        vacuity.push(`${claim.name} was never accepted in any of the ${found.states} states reached, so nothing shows its precondition can hold`);
      }
    }
  }
  const sensitivity = sensitivityOf(report as MachineReport<unknown, unknown>);
  const unchecked: string[] = [];
  if (sensitivity === undefined) unchecked.push("no change to the update was tried, so nothing shows these laws would notice a wrong update (checkMachine mutate: true)");
  if (specification.liveness.length === 0 && specification.fair.length === 0) unchecked.push("no liveness law is declared: only what must never happen is checked, not that anything eventually happens");
  if (specification.liveness.length > 0) unchecked.push(`${specification.liveness.length} declared liveness law${specification.liveness.length === 1 ? " is" : "s are"} not worded here: ${specification.liveness.map(formula => formula.name).join(", ")}`);
  if (claims.length === 0) unchecked.push("no invariant, transition or precondition is declared, so a held result says nothing");
  return {
    machine: specification.name, verdict: report.status, claims, goals, vacuity, ...sensitivity === undefined ? {} : { sensitivity: { ...sensitivity, noticedElsewhere: elsewhere } },
    scope: [...scopeOf(report as MachineReport<unknown, unknown>), ...found === undefined ? [] : found.cut.map(reason => `examples came from ${found.states} states, and the example search was not complete: ${reason}`)], unchecked,
  };
}

const show = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? String(item) : item);

function renderExample(example: LawExample): string {
  const reached = example.commands.length === 0 ? "at a start" : `after ${show(example.commands)}`;
  if (example.command === undefined) return `${show(example.state)} ${reached}`;
  return `${show(example.command)} in ${show(example.state)} (${reached}) leaves ${show(example.after)}`;
}

export function renderExplanation(explanation: Explanation): string {
  const lines = [`# ${explanation.machine}: ${explanation.verdict}`, "", "## What is claimed", ""];
  for (const claim of explanation.claims) {
    lines.push(`- ${claim.name}: ${claim.text} [${claim.evidence}]`);
    if (claim.description !== undefined) lines.push(`  - description: ${claim.description}`);
    if (claim.authority !== undefined) lines.push(`  - authority: ${claim.authority}`);
    if (claim.limits !== undefined) lines.push(`  - does not claim: ${claim.limits}`);
    for (const example of claim.examples ?? []) lines.push(`  - ${example.kind}: ${renderExample(example)}`);
    if (claim.noticed !== undefined) lines.push(claim.noticed.length === 0 ? "  - notices: none of the changes was rejected by this law" : `  - notices: ${claim.noticed.join("; ")}`);
  }
  if (explanation.goals.length > 0) lines.push("", "## Goals", "", ...explanation.goals.map(goal => `- ${goal.name}: ${goal.status}${goal.commands === undefined ? "" : ` after ${JSON.stringify(goal.commands, (_key, value) => typeof value === "bigint" ? String(value) : value)}`}`));
  if (explanation.vacuity.length > 0) lines.push("", "## Vacuity", "", ...explanation.vacuity.map(item => `- ${item}`));
  if (explanation.sensitivity !== undefined) {
    const { total, killed, equivalent, gap, undetermined, gapSentences, omitted } = explanation.sensitivity;
    lines.push("", "## Sensitivity", "", `- ${total} changes to the update were tried: ${killed} noticed, ${equivalent} changed nothing reachable, ${gap} not noticed, ${undetermined} undetermined${omitted > 0 ? ` (${omitted} more were not tried)` : ""}`);
    for (const sentence of gapSentences) lines.push(`  - ${sentence}`);
    for (const description of explanation.sensitivity.noticedElsewhere) lines.push(`  - noticed by something other than an invariant, transition or precondition (such as the state schema or a liveness check): ${description}`);
  }
  lines.push("", "## Scope", "", ...explanation.scope.map(item => `- ${item}`));
  if (explanation.unchecked.length > 0) lines.push("", "## Not checked", "", ...explanation.unchecked.map(item => `- ${item}`));
  return `${lines.join("\n")}\n`;
}
