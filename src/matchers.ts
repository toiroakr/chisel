import type { ProofReport } from "./proof.js";
import type { MachineReport, MachineTrace, MutantReport } from "./machine-check.js";

// One field per line, nested values indented, so a counterexample reads without opening the JSON.
function linesOf(value: unknown, indent: string): string[] {
  if (value === null || typeof value !== "object" || value instanceof Date || typeof (value as { toFixed?: unknown }).toFixed === "function") return [`${indent}${render(value)}`];
  if (Array.isArray(value)) return value.length === 0 ? [`${indent}[]`] : value.flatMap((item, index) => nested(`[${index}]`, item, indent));
  const entries = Object.entries(value as Record<string, unknown>);
  return entries.length === 0 ? [`${indent}{}`] : entries.flatMap(([key, item]) => nested(key, item, indent));
}
function nested(label: string, value: unknown, indent: string): string[] {
  const plain = value === null || typeof value !== "object" || value instanceof Date || typeof (value as { toFixed?: unknown }).toFixed === "function" || (Array.isArray(value) ? value.length === 0 : Object.keys(value as object).length === 0);
  return plain ? [`${indent}${label}: ${linesOf(value, "")[0]}`] : [`${indent}${label}:`, ...linesOf(value, `${indent}  `)];
}
function render(value: unknown): string {
  if (typeof value === "bigint") return `${value}n`;
  if (value instanceof Date) return value.toISOString();
  if (value !== null && typeof value === "object" && typeof (value as { toFixed?: unknown }).toFixed === "function") return String(value);
  return JSON.stringify(value) ?? "undefined";
}

// Why a `verify` report is not verified, or undefined where it is.
export function whyNotVerified(report: ProofReport): string | undefined {
  if (report.status === "verified") return undefined;
  const open = report.decisions.filter(decision => decision.status !== "verified");
  const parts = open.map(decision => [
    `decision ${decision.decision} is ${decision.status}: ${decision.reason}`,
    ...(decision.counterexample === undefined ? [] : ["  counterexample:", ...linesOf(decision.counterexample, "    ")]),
  ].join("\n"));
  return `The model is ${report.status}.\n${parts.join("\n")}`;
}

const traceLines = (trace: MachineTrace<unknown, unknown>): string[] => [
  "  from:", ...linesOf(trace.start, "    "),
  ...trace.steps.flatMap((step, index) => [`  step ${index + 1}, command:`, ...linesOf(step.command, "    "), "  state after:", ...linesOf(step.after, "    ")]),
  ...(trace.loop === undefined ? [] : [`  then repeats from command ${trace.loop + 1}`]),
];

// Why a `checkMachine` report did not hold, or undefined where it did.
export function whyMachineBroken(report: MachineReport<unknown, unknown>): string | undefined {
  if (report.status === "held") return undefined;
  return [
    `The machine ${report.status === "broken" ? "is broken" : "is undetermined"}${report.reason === undefined ? "" : `: ${report.reason}`}`,
    ...(report.counterexample === undefined ? [] : [`counterexample (${report.counterexample.reason}):`, ...traceLines(report.counterexample)]),
  ].join("\n");
}

const survived = (mutant: MutantReport<unknown, unknown>) => mutant.status !== "killed" && mutant.accepted === undefined;
// The descriptions of the mutants no property killed (an accepted gap is the caller's own decision, and left out).
export function survivingMutants(report: MachineReport<unknown, unknown>): string[] {
  return (report.mutants ?? []).filter(survived).map(mutant => mutant.description);
}
// Why a report's mutants were not all killed, or undefined where they were.
export function whyMutantsSurvived(report: MachineReport<unknown, unknown>): string | undefined {
  if (report.mutants === undefined) return "No mutants were tried: pass `mutants` (or `mutate`) to checkMachine.";
  const open = report.mutants.filter(survived);
  if (open.length === 0) return report.mutants.length === 0 ? `No mutants were tried${report.reason === undefined ? "" : `: ${report.reason}`}` : undefined;
  return [
    `${open.length} of ${report.mutants.length} mutants were not killed:`,
    ...open.flatMap(mutant => [
      `- ${mutant.description} (${mutant.status})${mutant.reason === undefined ? "" : `: ${mutant.reason}`}`,
      ...(mutant.counterexample === undefined ? [] : [...(mutant.status === "gap" ? ["  the commands that show the difference:"] : []), ...traceLines(mutant.counterexample).map(line => `  ${line}`)]),
    ]),
  ].join("\n");
}
