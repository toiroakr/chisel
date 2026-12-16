import type { ProofReport } from "./proof.js";
import type { MachineReport, MachineTrace, MutantReport } from "./machine-check.js";

// One field per line, nested values indented, so a counterexample reads without opening the JSON.
const tagOf = (value: object) => (value as { [Symbol.toStringTag]?: unknown })[Symbol.toStringTag];
// A value written on one line: what is no container, a Temporal value (told by its tag, never the global), a Date or a Decimal.
function scalar(value: unknown): string | undefined {
  if (typeof value === "bigint") return `${value}n`;
  if (typeof value === "number") return Object.is(value, -0) ? "-0" : String(value);
  if (typeof value === "function" || typeof value === "symbol") return String(value);
  if (value === null || typeof value !== "object") return JSON.stringify(value) ?? "undefined";
  if (value instanceof Date) return value.toISOString();
  if (typeof tagOf(value) === "string" && (tagOf(value) as string).startsWith("Temporal.")) return String(value);
  if (typeof (value as { toFixed?: unknown }).toFixed === "function") return String(value);
  return undefined;
}
const entriesOf = (value: object): [string, unknown][] =>
  value instanceof Map ? [...value].map((entry, index) => [`[${index}]`, entry])
  : value instanceof Set || Array.isArray(value) ? [...(value as Iterable<unknown>)].map((item, index) => [`[${index}]`, item])
  : Object.entries(value);
function linesOf(value: unknown, indent: string, seen: readonly object[] = []): string[] {
  const one = scalar(value);
  if (one !== undefined) return [`${indent}${one}`];
  const object = value as object;
  if (seen.includes(object)) return [`${indent}[Circular]`];
  const entries = entriesOf(object);
  if (entries.length === 0) return [`${indent}${Array.isArray(object) ? "[]" : "{}"}`];
  return entries.flatMap(([label, item]) => {
    const text = scalar(item);
    if (text !== undefined) return [`${indent}${label}: ${text}`];
    if (seen.includes(item as object) || item === object) return [`${indent}${label}: [Circular]`];
    return entriesOf(item as object).length === 0 ? [`${indent}${label}: ${Array.isArray(item) ? "[]" : "{}"}`] : [`${indent}${label}:`, ...linesOf(item, `${indent}  `, [...seen, object])];
  });
}

// Why a `verify` report is not verified, or undefined where it is.
export function whyNotVerified(report: ProofReport): string | undefined {
  if (typeof report?.status !== "string" || !Array.isArray(report.decisions)) throw new TypeError("toBeVerified takes an implementation or a verify report");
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
  // The commands are written whole as well as step by step: one that failed before it returned a step is in no step.
  "  commands:", ...linesOf(trace.commands, "    "),
  ...trace.steps.flatMap((step, index) => [`  step ${index + 1}, command:`, ...linesOf(step.command, "    "), "  state after:", ...linesOf(step.after, "    ")]),
  ...(trace.loop === undefined ? [] : [`  then repeats from command ${trace.loop + 1}`]),
];

// Why a `checkMachine` report did not hold, or undefined where it did.
export function whyMachineBroken(report: MachineReport<unknown, unknown>): string | undefined {
  if (!isMachineReport(report)) throw new TypeError("toBeHeld takes a checkMachine report");
  if (report.status === "held") return undefined;
  return [
    `The machine ${report.status === "broken" ? "is broken" : "is undetermined"}${report.reason === undefined ? "" : `: ${report.reason}`}`,
    ...(report.counterexample === undefined ? [] : [`counterexample (${report.counterexample.reason}):`, ...traceLines(report.counterexample)]),
  ].join("\n");
}

const isMachineReport = (value: unknown): value is MachineReport<unknown, unknown> => ["held", "broken", "undetermined"].includes((value as { status?: unknown } | null)?.status as string) && typeof (value as { states?: unknown }).states === "number" && typeof (value as { transitions?: unknown }).transitions === "number";
const MEANING = {
  gap: "every property still holds with the change: a property is missing, or the change is not one the model must refuse",
  equivalent: "it reaches the same states by the same transitions as the original, so it changes nothing: the replacement was probably written wrong",
  undetermined: "a limit cut the search, so it is neither killed nor a gap: raise the limit",
} as const;
const survived = (mutant: MutantReport<unknown, unknown>) => mutant.status !== "killed" && mutant.accepted === undefined;
// The descriptions of the mutants no property killed (an accepted gap is the caller's own decision, and left out).
export function survivingMutants(report: MachineReport<unknown, unknown>): string[] {
  return (report.mutants ?? []).filter(survived).map(mutant => mutant.description);
}
// Why a report's mutants were not all killed, or undefined where they were.
export function whyMutantsSurvived(report: MachineReport<unknown, unknown>): string | undefined {
  if (!isMachineReport(report)) throw new TypeError("toKillAllMutants takes a checkMachine report");
  if (report.mutants === undefined) return "No mutants were tried: pass `mutants` (or `mutate`) to checkMachine.";
  const open = report.mutants.filter(survived);
  const omitted = report.mutantsOmitted ?? 0;
  const untried = omitted > 0 ? [`${omitted} mutants were not tried (past maxMutants): raise it, or pass fewer mutants.`] : [];
  if (open.length === 0 && untried.length > 0) return untried.join("\n");
  if (open.length === 0) return report.mutants.length === 0 ? `No mutants were tried${report.reason === undefined ? "" : `: ${report.reason}`}` : undefined;
  return [
    ...untried,
    `${open.length} of ${report.mutants.length} mutants were not killed:`,
    ...open.flatMap(mutant => [
      `- ${mutant.description} (${mutant.status}: ${MEANING[mutant.status as keyof typeof MEANING] ?? mutant.status})${mutant.reason === undefined ? "" : `, ${mutant.reason}`}`,
      ...(mutant.counterexample === undefined ? [] : [...(mutant.status === "gap" ? ["  the commands that show the difference:"] : []), ...traceLines(mutant.counterexample).map(line => `  ${line}`)]),
    ]),
  ].join("\n");
}
