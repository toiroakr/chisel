import type { ProofReport } from "./proof.js";
import type { MachineReport, MachineTrace, MutantReport } from "./machine-check.js";
import type { SimulationReport } from "./simulate.js";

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

// What `toHavePassed` reads of a report. Each check of the real code answers one with these statuses, whose `reason` says where the code and what it is held to part.
interface Passing { readonly status: string; readonly reason?: string | undefined; readonly failure?: unknown; readonly failures?: readonly unknown[]; readonly failed?: number; readonly counterexample?: unknown }
// Enough to see whether they are of one kind; the report holds the rest.
const LISTED = 5;
type Loose = Readonly<Record<string, unknown>>;
// The steps of a replayed or recorded run, each on a line of its own.
const stepsOf = (steps: readonly unknown[]): string[] => steps.flatMap((step, index) => {
  const { command, name, side, threw } = step as Loose;
  return command !== undefined ? [`  step ${index + 1}, command:`, ...linesOf(command, "    "), ...(threw === undefined ? [] : [`    threw: ${scalar(threw) ?? String(threw)}`])]
    : name !== undefined ? [`  step ${index + 1}: ${side === undefined ? "" : `${String(side)}, `}${String(name)}`] : [];
});
function failureLines(failure: unknown): string[] {
  const { start, commands, steps, expected, reached, differences, threw, settled } = failure as Loose;
  const places = Array.isArray(expected) && Array.isArray(reached);
  return [
    ...(start === undefined ? [] : ["  from:", ...linesOf(start, "    ")]),
    ...(places ? [`  the machine: ${expected.join(", ") || "no step"}`, `  the code:    ${reached.join(", ") || "no step"}`]
      : Array.isArray(commands) ? ["  commands:", ...linesOf(commands, "    ")] : []),
    ...(Array.isArray(steps) ? stepsOf(steps) : []),
    ...(Array.isArray(differences) ? differences.flatMap(item => {
      const { place, at, expected: wanted, actual } = item as Loose;
      return [`  at ${String(place)}, ${String(at)}`, "    expected:", ...linesOf(wanted, "      "), "    actual:", ...linesOf(actual, "      ")];
    }) : []),
    ...(places && threw instanceof Error ? [`  threw: ${threw.message}`] : []),
    ...(settled === undefined ? [] : ["  settled:", ...linesOf(settled, "    ")]),
  ];
}

// Why a report of `followRuns`, `replayMachine`, `checkRecovery`, `checkConcurrency` or `replayRecording` did not pass, or undefined where it did.
export function whyNotPassed(report: Passing): string | undefined {
  if (!["passed", "failed", "undetermined"].includes(report?.status)) {
    throw new TypeError("toHavePassed takes a report of followRuns, replayMachine, checkRecovery, checkConcurrency or replayRecording, awaited");
  }
  if (report.status === "passed") return undefined;
  const failures = report.failures ?? (report.failure === undefined ? [] : [report.failure]);
  if (report.status === "undetermined" || failures.length === 0) {
    return [`The check is ${report.status}${report.reason === undefined ? "" : `: ${report.reason}`}`,
      ...(report.counterexample === undefined ? [] : ["counterexample:", ...traceLines(report.counterexample as MachineTrace<unknown, unknown>)])].join("\n");
  }
  const count = report.failed ?? failures.length;
  const reasonOf = (failure: unknown) => String((failure as Loose).reason ?? report.reason ?? "no reason given");
  return [
    count === 1 ? reasonOf(failures[0]) : `${count} failures, the first: ${reasonOf(failures[0])}`,
    ...failureLines(failures[0]),
    ...failures.slice(1, LISTED).map(failure => `also: ${reasonOf(failure)}`),
    ...(count > LISTED ? [`and ${count - LISTED} more`] : []),
  ].join("\n");
}

// Why a `simulateMachine` report found a violation, or undefined where no run broke anything. Sampling never answers that a machine holds.
export function whyViolated(report: SimulationReport<unknown, unknown>): string | undefined {
  if (typeof report?.runs !== "number" || typeof report.reproduce !== "string") throw new TypeError("toFindNoViolation takes a simulateMachine report");
  if (report.status === "undetermined") return report.runs > 0 ? undefined : `No run was simulated: ${report.reason}`;
  return [`The machine is broken: ${report.reason} (${report.reproduce})`, "counterexample:", ...traceLines(report.counterexample)].join("\n");
}

// Which goals of a machine's `reaches` a report did not show, or undefined where it showed each. `atLeast` is how many of the runs must enter each, which only drawn runs count.
export function whyNotReached(report: { readonly reached?: readonly { readonly name: string; readonly status: string; readonly observedIn?: number }[] | undefined }, atLeast = 1): string | undefined {
  if (typeof report !== "object" || report === null || !("status" in report)) throw new TypeError("toReachEveryGoal takes a report of a machine, awaited where the check is asynchronous");
  if (!Number.isSafeInteger(atLeast) || atLeast < 1) throw new TypeError(`atLeast must be a whole number from 1, but was ${atLeast}`);
  if (report.reached === undefined) return "The report lists no goal: declare `reaches` in the machine's specification, and read why where the check ended before it looked.";
  if (atLeast > 1 && report.reached.some(goal => goal.observedIn === undefined)) throw new TypeError("atLeast counts runs, which only simulateMachine and followRuns draw");
  const rare = report.reached.filter(goal => atLeast > 1 ? goal.observedIn! < atLeast : goal.status !== "reached");
  return rare.length === 0 ? undefined : [`${rare.length} of ${report.reached.length} goals ${atLeast > 1 ? `were entered by fewer than ${atLeast} runs` : "were not reached"}:`,
    ...rare.map(goal => `- ${goal.name}: ${goal.observedIn === undefined ? goal.status : `${goal.observedIn} runs`}`)].join("\n");
}
