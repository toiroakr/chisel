// Replays the runs of a machine against code that implements the same behaviour, to find where the two drift apart.
import { startsOf } from "./initial.js";
import { SpecificationError } from "./behavior.js";
import { domainOf } from "./domain.js";
import { commandSchemaOf, startingMachine, withinBounds } from "./machine-bounds.js";
import { deepEqual } from "./equal.js";
import { EvaluationLimit } from "./exact.js";
import { isMachine, positiveLimit, runMachine, runMachineOutcomes } from "./machine.js";
import type { Machine, MachineOutcome, MachineStep } from "./machine.js";
import { isMachineSpecification, specifyMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { tagOf } from "./schema.js";
import type { AnySchema } from "./schema.js";
import { checks, copyOf } from "./world.js";
import type { Carrying } from "./carrying.js";

// What the machine did to a command that the code is asked to do the same to: an effect that failed
// (`index` is its place in the command's effects) or the process dying after `after` effects. `step`
// is the place of `command` among the commands the run executed (0 is the one replayed, the rest are
// the ones it emitted), which tells apart the occurrences of a command emitted more than once.
export type ReplayFault<Command> =
  | { readonly kind: "fails"; readonly effect: string; readonly index: number; readonly command: Command; readonly step: number }
  | { readonly kind: "dies"; readonly after: number; readonly command: Command; readonly step: number };

export interface MachineSubject<State, Command> {
  // Puts the code, with its external parts faked, in `state`: a start of the machine, the first state of a trace, a state `calibrate` changed,
  // or, with `resetTo: "state"`, any state the machine reaches.
  readonly reset: (state: State) => void | Promise<void>;
  // Applies one command, injecting the faults listed. It may throw. What it answers is read only with `answers`.
  readonly run: (command: Command, faults: readonly ReplayFault<Command>[]) => unknown;
  // The state the code is in, read back after every command.
  readonly read: () => State | Promise<State>;
}

export interface ReplayStep<State, Command> {
  readonly command: Command;
  readonly faults: readonly ReplayFault<Command>[];
  readonly expected: State;
  // Absent when what the code answered is no state of the machine.
  readonly actual?: State;
  // What the code answered as its state, where it is no state of the machine.
  readonly read?: unknown;
  readonly threw?: string;
  // Only with `answers`, where `run` did not throw: what `answers` says the command answers, and what `run` answered.
  readonly answer?: { readonly expected: unknown; readonly actual: unknown };
}

export type MachineReplayReport<State, Command> = Carrying<MachineReplayReportFields<State, Command>, "failed", "failure">;
export interface MachineReplayReportFields<State, Command> {
  readonly status: "passed" | "failed" | "undetermined";
  // How many sequences were replayed, each from a reset.
  readonly replayed: number;
  readonly states: number;
  readonly reason?: string | undefined;
  // The first sequence after which the code and the machine disagree: its last step is where.
  // Present only with `calibrate`, and only where the replay did not fail.
  readonly calibration?: ReplayCalibration<State>;
  // Present only where the machine declares `reaches`: whether the states the subject was read back to entered each goal. Never changes `status`.
  readonly reached?: readonly ReplayReach[];
  readonly failure?: ReplayFailure<State, Command>;
  // Only with `maxFailures`, once the replay failed: every disagreement found, `failure` first. Each ends at another step of the machine
  // (a state, a command and its faults), or in another trace.
  readonly failures?: readonly ReplayFailure<State, Command>[];
  // Only with `maxFailures`, once the replay failed: the states found that only a step the code disagreed at leads to. Nothing was replayed
  // from them, and what lies behind them was not explored.
  readonly unreplayed?: number;
  // Present for direct resets: commands ran from modeled predecessor states, not the preceding command sequence.
  readonly resetTo?: "state";
  // Only with `where`: how many steps (a command after a sequence replayed) it left out.
  readonly leftOut?: number;
  // Only for a specification with `bounds`: how many steps led out of `bounds.state`. They were replayed, but nothing was replayed from where they led.
  readonly beyondBounds?: number;
}

// A sequence after which the code and the machine disagree: its last step is where.
export interface ReplayFailure<State, Command> {
  readonly trace?: number;
  readonly start: State;
  readonly steps: readonly ReplayStep<State, Command>[];
  readonly reason: string;
}

// A step the machine takes: the state before the command, and the command.
export interface ReplayedStep<State, Command> {
  readonly state: State;
  readonly command: Command;
}

// A command the machine has run: the state it reached and the faults injected, beside the step.
export interface AnsweredStep<State, Command> extends ReplayedStep<State, Command> {
  readonly next: State;
  readonly faults: readonly ReplayFault<Command>[];
  // The reason the machine refuses the command, where its update writes one (`{ refused: "…" }`).
  readonly refused?: string;
}

// A state of a trace the subject was reset to with one value changed, and read back equal to the state the trace holds,
// so the comparison cannot tell that value: `path` is the field (`lines[0].qty`), `to` what it was changed to (`undefined`: dropped).
export interface CalibrationGap<State> {
  readonly trace: number;
  readonly step: number;
  readonly path: string;
  readonly from: unknown;
  readonly to: unknown;
  readonly state: State;
}

export interface ReplayCalibration<State> {
  // `calibrated`: every change was rejected; `gaps`: some was accepted; `undetermined`: a trace could not be calibrated (`skipped` says why) or nothing could be changed.
  readonly status: "calibrated" | "gaps" | "undetermined";
  readonly checked: number;
  readonly gaps: readonly CalibrationGap<State>[];
  readonly skipped: readonly { readonly trace: number; readonly reason: string }[];
  readonly reason?: string;
}

// `reached`: a state the subject was read back to held the goal, in trace `trace` (absent without `traces`) after `step` commands
// (the state the subject was reset to is not read back, so a goal holding only there is not counted); `unreached`: the replay ran
// to its end and none did; `undetermined`: the replay failed or stopped early, or a goal could not be evaluated, so one may yet be entered.
export interface ReplayReach {
  readonly name: string;
  readonly status: "reached" | "unreached" | "undetermined";
  readonly trace?: number;
  readonly step?: number;
}

type Told<State, Command> = Pick<Node<State, Command>, "mayThrow" | "breaks"> & { readonly refused?: string };
const same = (a: unknown, b: unknown) => deepEqual(a, b);
const DROPPED = Symbol("dropped");

// Every state one value away from `value`, with the place and what was there: a number by one, a boolean flipped, a string or
// enum value replaced by one the machine has at that place, a field dropped.
function changesOf(value: unknown, alternatives: (path: string) => unknown[], path = ""): { path: string; from: unknown; to: unknown; whole: unknown }[] {
  const out: { path: string; from: unknown; to: unknown; whole: unknown }[] = [];
  const at = (to: unknown, pathHere: string, from: unknown, whole: (replacement: unknown) => unknown) => out.push({ path: pathHere, from, to: to === DROPPED ? undefined : to, whole: whole(to) });
  const leaf = (item: unknown, pathHere: string, whole: (replacement: unknown) => unknown) => {
    if (typeof item === "number") { at(item + 1, pathHere, item, whole); at(item - 1, pathHere, item, whole); }
    else if (typeof item === "bigint") { at(item + 1n, pathHere, item, whole); at(item - 1n, pathHere, item, whole); }
    else if (typeof item === "boolean") at(!item, pathHere, item, whole);
    else if (typeof item === "string") { for (const other of alternatives(pathHere)) if (other !== item) at(other, pathHere, item, whole); at(`${item}x`, pathHere, item, whole); }
    else if (item !== null && typeof item === "object" && typeof (item as { plus?: unknown }).plus === "function" && typeof (item as { minus?: unknown }).minus === "function") {
      const number = item as { plus(n: unknown): unknown; minus(n: unknown): unknown; constructor: new (n: bigint) => unknown };
      // a Decimal takes a number, a Rational only a Rational; one that takes neither is not changed
      for (const one of [1, new number.constructor(1n)]) {
        try { const up = number.plus(one), down = number.minus(one); at(up, pathHere, item, whole); at(down, pathHere, item, whole); break; } catch { /* try the other operand */ }
      }
    }
  };
  const walk = (item: unknown, pathHere: string, whole: (replacement: unknown) => unknown) => {
    if (Array.isArray(item)) item.forEach((element, index) => walk(element, `${pathHere}[${index}]`, replacement => whole(item.map((other, place) => place === index ? replacement : other))));
    else if (item !== null && typeof item === "object" && Object.getPrototypeOf(item) === Object.prototype) {
      for (const [key, inner] of Object.entries(item)) {
        const here = pathHere === "" ? key : `${pathHere}.${key}`;
        const rebuilt = (replacement: unknown) => whole(replacement === DROPPED
          ? Object.fromEntries(Object.entries(item).filter(([other]) => other !== key))
          : { ...item, [key]: replacement });
        at(DROPPED, here, inner, rebuilt);
        walk(inner, here, rebuilt);
      }
    } else leaf(item, pathHere, whole);
  };
  walk(value, path, replacement => replacement);
  return out;
}

interface Node<State, Command> {
  readonly state: State;
  readonly start: State;
  readonly parent?: number;
  readonly command?: Command;
  readonly faults: readonly ReplayFault<Command>[];
  readonly mayThrow: boolean;
  // The reason the machine refuses the replayed command, which the code must then refuse too.
  readonly refused?: string;
  // The commands of the run that change the state although their `requires` is false there, as a reason words them.
  readonly breaks: readonly string[];
  // How many commands lead to it.
  readonly depth: number;
}

export const show = (value: unknown) => Object.is(value, -0) ? "-0" :
  JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` :
    Object.is(item, -0) ? "-0" : typeof item === "number" && !Number.isFinite(item) ? String(item) :
      typeof item === "symbol" ? String(item) : typeof item === "function" ? Function.prototype.toString.call(item) :
        item instanceof Map ? `Map(${item.size}) ${show([...item])}` : item instanceof Set ? `Set(${item.size}) ${show([...item])}` : item) ?? "undefined";
// What the code answers may be anything, a value JSON cannot write among them.
const shown = (value: unknown) => {
  try {
    if (typeof value === "bigint") return `${value}n`;
    if (typeof value === "number" && !Number.isFinite(value)) return String(value);
    if (typeof value === "symbol") return String(value);
    if (typeof value === "function") return Function.prototype.toString.call(value);
    if (value instanceof Map) return `Map(${value.size}) ${show([...value])}`;
    if (value instanceof Set) return `Set(${value.size}) ${show([...value])}`;
    return show(value);
  }
  catch {
    try { return String(value); }
    catch {
      try { return Object.prototype.toString.call(value); }
      catch { return "[unprintable value]"; }
    }
  }
};
// A copy where the value is data; one that holds itself is kept as it is.
const kept = (value: unknown) => {
  try { return copyOf(value); }
  catch { return value; }
};
const COMMAND_SHOWN = 120;
const ANSWER_SHOWN = 1000;
const cut = (text: string, limit: number) => {
  if (text.length <= limit) return text;
  const prefix = text.slice(0, limit - 1).replace(/[\uD800-\uDBFF]$/u, "");
  return `${prefix}…`;
};

// A key that does not depend on the order fields were written in, since two states `deepEqual` takes as one may differ in it.
export const bucketOf = (value: unknown) => JSON.stringify(value, (_key, item) => {
  if (typeof item === "bigint") return `${item}n`;
  return item !== null && typeof item === "object" && !Array.isArray(item) && Object.getPrototypeOf(item) === Object.prototype
    ? Object.fromEntries(Object.entries(item).sort(([left], [right]) => left < right ? -1 : left > right ? 1 : 0))
    : item;
}) ?? "undefined";

function faultsOf<State, Command>(steps: readonly MachineStep<State, Command>[]): ReplayFault<Command>[] {
  return steps.flatMap((step, position) => [
    ...(step.performed ?? []).flatMap((item, index) => item.outcome === "failed" ? [{ kind: "fails" as const, effect: item.name, index, command: step.command, step: position }] : []),
    ...(step.died === undefined ? [] : [{ kind: "dies" as const, after: step.died.after, command: step.command, step: position }]),
  ]);
}

// Every command is replayed after the shortest sequence to each state the machine reaches, so every
// transition the model was explored through is run against the code, and the first disagreement
// found is on a shortest sequence. With `depth`, every sequence of that many commands is replayed
// first, whether or not two of them reach one state.
export async function replayMachine<State, Command>(target: Machine<State, Command> | MachineSpecification<State, Command>,
  subject: MachineSubject<NoInfer<State>, NoInfer<Command>>, options: {
    readonly faults?: boolean;
    readonly maxReplays?: number;
    readonly maxStates?: number;
    readonly maxCommands?: number;
    readonly maxOutcomes?: number;
    readonly domainLimit?: number;
    readonly traces?: readonly { readonly states: readonly Record<string, unknown>[] }[];
    // With `traces`: check that the comparison can tell each value of each state apart (see `ReplayCalibration`).
    readonly calibrate?: boolean;
    // Go on after a disagreement until this many are found (`failures`). Nothing is replayed through a step the code disagreed at,
    // so a state is replayed from only where another way leads to it. Without it the replay ends at the first.
    readonly maxFailures?: number;
    // The steps to replay: one it answers false for is left out, and so is every state only it leads to. Not with `traces`.
    readonly where?: (step: ReplayedStep<NoInfer<State>, NoInfer<Command>>) => boolean;
    // Replay every sequence of at most this many commands (each outcome of each), not only one shortest way to each state. Not with `traces`.
    readonly depth?: number;
    // Where `run` may throw although the machine runs the command: asked of each command a run executes, with the state before it.
    readonly mayThrow?: (step: ReplayedStep<NoInfer<State>, NoInfer<Command>>) => boolean;
    // "state": each command is run from a reset straight to the state before it, in place of the sequence of commands from a start that
    // leads there, so `run` is called once a replay. What the code keeps that its state does not show is then never built up. Not with
    // `traces` or `depth`.
    readonly resetTo?: "start" | "state";
    // What `run` answers for a command the machine has run: compared with what `run` returned, wherever it did not throw.
    readonly answers?: (step: AnsweredStep<NoInfer<State>, NoInfer<Command>>) => unknown;
  } = {}): Promise<MachineReplayReport<State, Command>> {
  if (!isMachine(target) && !isMachineSpecification(target)) throw new SpecificationError("replayMachine takes a machine or its specification");
  const specification = (isMachineSpecification(target) ? target : specifyMachine(target as Machine<State, Command>)) as MachineSpecification<State, Command>;
  const machine = specification.machine;
  for (const name of ["reset", "run", "read"] as const) {
    if (typeof subject[name] !== "function") throw new SpecificationError(`The subject has no ${name} function`);
  }
  if (options.faults !== undefined && typeof options.faults !== "boolean") throw new SpecificationError("faults must be a boolean");
  if (options.calibrate !== undefined && typeof options.calibrate !== "boolean") throw new SpecificationError("calibrate must be a boolean");
  if (options.calibrate === true && options.traces === undefined) throw new SpecificationError("calibrate needs traces to change a value of");
  for (const name of ["where", "mayThrow"] as const) {
    if (options[name] !== undefined && typeof options[name] !== "function") throw new SpecificationError(`${name} must be a function of a step ({ state, command }) that answers a boolean`);
  }
  if (options.answers !== undefined && typeof options.answers !== "function") throw new SpecificationError("answers must be a function of a step ({ state, command, next, faults }) that gives what run answers");
  for (const name of ["where", "depth"] as const) {
    if (options[name] !== undefined && options.traces !== undefined) throw new SpecificationError(`${name} is not used with traces, which say themselves what is replayed`);
  }
  if (options.resetTo !== undefined && options.resetTo !== "start" && options.resetTo !== "state") throw new SpecificationError('resetTo must be "start" or "state"');
  const direct = options.resetTo === "state";
  if (direct && options.traces !== undefined) throw new SpecificationError('resetTo: "state" is not used with traces, which say themselves what is replayed');
  if (direct && options.depth !== undefined) throw new SpecificationError('depth replays sequences of commands, which resetTo: "state" does not run: give one of the two');
  const asked = (name: "where" | "mayThrow", step: ReplayedStep<State, Command>): boolean => {
    const answer: unknown = options[name]!({ state: copyOf(step.state), command: copyOf(step.command) });
    if (typeof answer !== "boolean") throw new SpecificationError(`${name} must answer a boolean, but answered ${shown(answer)} for ${show(step.command)} in ${show(step.state)}`);
    return answer;
  };
  const maxFailures = positiveLimit(options.maxFailures, 1, "maxFailures");
  const everyTo = options.depth === undefined ? 0 : positiveLimit(options.depth, 1, "depth");
  const injectFaults = options.faults ?? options.traces === undefined;
  const maxReplays = positiveLimit(options.maxReplays, 10000, "maxReplays");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const commands = domainOf(commandSchemaOf(specification), domainLimit, [], { signedZero: true });

  const nodes: Node<State, Command>[] = [];
  const known = new Map<string, State[]>();
  const contains = (state: State) => (known.get(bucketOf(state)) ?? []).some(other => deepEqual(other, state));
  const remember = (state: State) => known.set(bucketOf(state), [...known.get(bucketOf(state)) ?? [], state]);
  let incomplete: string | undefined;
  let replayed = 0;
  let leftOut = 0;
  let beyondBounds = 0;
  const failures: ReplayFailure<State, Command>[] = [];
  const goals = specification.reaches.map(goal => ({ goal, found: undefined as { trace?: number; step: number } | undefined, unread: false }));
  let inTrace: number | undefined;
  const observe = (state: State, step: number) => {
    for (const goal of goals) {
      if (goal.found) continue;
      try { if (checks(goal.goal.holds, state)) goal.found = { ...inTrace === undefined ? {} : { trace: inTrace }, step }; }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        goal.unread = true;
      }
    }
  };
  const withReach = (report: MachineReplayReport<State, Command>): MachineReplayReport<State, Command> => {
    const scoped = direct ? { ...report, resetTo: "state" as const } : report;
    return goals.length === 0 ? scoped : { ...scoped,
      reached: goals.map(({ goal, found, unread }) => ({ name: goal.name,
        ...found ? { status: "reached" as const, ...found } : { status: report.status === "passed" && !unread && leftOut === 0 && specification.bounds === undefined ? "unreached" as const : "undetermined" as const } })) };
  };

  const caseOf = (command: Command) => tagOf(machine.command as never, command);
  // A command as it was issued, its case and then its fields, so that two commands of one case read apart.
  const labelOf = (command: Command) => {
    const tag = caseOf(command);
    if (tag === undefined) return cut(typeof command === "string" ? command : show(command), COMMAND_SHOWN);
    const fields = Object.entries(command as object).filter(([key]) => key !== (machine.command as { discriminant?: unknown }).discriminant);
    return cut(fields.length === 0 ? tag : `${tag} ${show(Object.fromEntries(fields))}`, COMMAND_SHOWN);
  };
  const chainTo = (index: number | undefined, last?: Node<State, Command>): Node<State, Command>[] => {
    const chain: Node<State, Command>[] = last === undefined ? [] : [last];
    for (let current = index; current !== undefined; current = nodes[current]!.parent) {
      if (nodes[current]!.parent !== undefined) chain.unshift(nodes[current]!);
    }
    return chain;
  };

  const replay = async (start: State, chain: readonly Node<State, Command>[]): Promise<MachineReplayReport<State, Command>["failure"]> => {
    await subject.reset(copyOf(start));
    const steps: ReplayStep<State, Command>[] = [];
    const fail = (reason: string) => ({ start, steps, reason });
    const from = direct ? `From ${show(start)}, ` : "";
    const after = () => `${direct ? `${from}after` : "After"} ${steps.map(step => labelOf(step.command)).join(", ")}`;
    let before = start;
    for (const item of chain) {
      let threw: string | undefined;
      let returned: unknown;
      try { returned = await subject.run(copyOf(item.command!), copyOf(item.faults)); }
      catch (error) { threw = error instanceof Error ? error.message : String(error); }
      const actualAnswer = options.answers === undefined ? undefined : kept(returned);
      const answered: unknown = await subject.read();
      const read = machine.state.parse(answered);
      const answer = options.answers === undefined || threw !== undefined ? undefined
        : { expected: kept(await options.answers({ state: copyOf(before), command: copyOf(item.command!), next: copyOf(item.state), faults: copyOf(item.faults), ...(item.refused === undefined ? {} : { refused: item.refused }) })), actual: actualAnswer };
      const step: ReplayStep<State, Command> = { command: item.command!, faults: item.faults, expected: item.state,
        ...(read.success ? { actual: read.value } : { read: kept(answered) }), ...(threw === undefined ? {} : { threw }), ...(answer === undefined ? {} : { answer }) };
      steps.push(step);
      if (read.success) observe(read.value, direct ? item.depth : steps.length);
      if (threw === undefined && item.refused !== undefined && options.answers === undefined) {
        return fail(`${from}${labelOf(item.command!)} did not throw although the machine refuses it (${item.refused})`);
      }
      if (threw !== undefined && !item.mayThrow) return fail(`${from}${labelOf(item.command!)} threw ${show(threw)} although the machine runs it`);
      if (!read.success) return fail(`${after()} the subject reads a state the machine does not allow, ${cut(shown(answered), ANSWER_SHOWN)}: ${read.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
      if (!deepEqual(item.state, read.value)) {
        return fail(`${after()} the machine reaches ${show(item.state)} but the subject reads ${show(read.value)}${item.breaks.length === 0 ? ""
          : `; the machine changes state despite an unmet requires precondition (${[...new Set(item.breaks)].join(", ")})`}`);
      }
      if (answer !== undefined && !deepEqual(answer.expected, answer.actual)) {
        return fail(`${after()} run answers ${cut(shown(answer.actual), ANSWER_SHOWN)} but answers gives ${cut(shown(answer.expected), ANSWER_SHOWN)}`);
      }
      before = item.state;
    }
    return undefined;
  };

  const outcomesOf = (state: State, command: Command): MachineOutcome<State, Command>[] => {
    if (injectFaults) return runMachineOutcomes(machine, state, command, { maxCommands, maxOutcomes, crashes: specification.crashes });
    try { return [{ result: runMachine(machine, state, command, { maxCommands }) }]; }
    catch (error) { return [{ error }]; }
  };

  // Whether the code may throw in a run (a `requires` is false in the state before a command, or `mayThrow` allows one), and the commands
  // with a false `requires` that the machine changes the state on all the same.
  const refusedIn = (steps: readonly MachineStep<State, Command>[]): Told<State, Command> => {
    const unmet = steps.filter(step => {
      const precondition = specification.requires[caseOf(step.command) as string];
      return precondition !== undefined && !checks(precondition, { state: step.before, command: step.command });
    });
    const permitted = options.mayThrow === undefined ? []
      : steps.map(step => asked("mayThrow", { state: step.before, command: step.command }));
    const refused = steps[0]?.refused;
    return { ...(refused === undefined ? {} : { refused }), breaks: unmet.filter(step => !deepEqual(step.before, step.after)).map(step => labelOf(step.command)),
      mayThrow: unmet.length > 0 || permitted.includes(true) || steps.some(step => step.refused !== undefined) };
  };

  // Puts the subject in each state of a trace with one value changed and requires the state it reads back to differ from the
  // trace's: a change it reads back equal is a value the comparison cannot tell, so a wrong observation of it would pass.
  const calibrateAll = async (replayable: readonly { number: number; states: State[] }[], skipped: readonly { trace: number; reason: string }[]): Promise<ReplayCalibration<State>> => {
    const gaps: CalibrationGap<State>[] = [];
    let checked = 0;
    let alternatives: (path: string) => unknown[] = () => [];
    let truncated: string | undefined;
    try {
      const sampled = domainOf(machine.state as AnySchema, domainLimit);
      if (!sampled.exhaustive) truncated = `The state domain could not be enumerated within domainLimit (${domainLimit}), so alternatives for strings and enums may be missing`;
      const domain = sampled.values;
      alternatives = path => [...new Set(domain.flatMap(state => changesOf(state, () => []).filter(item => item.path === path).map(item => item.from)))];
    } catch (error) { if (!(error instanceof EvaluationLimit)) throw error; }
    for (const { number, states } of replayable) {
      for (const [step, state] of states.entries()) {
        for (const change of changesOf(state, alternatives)) {
          const changed = machine.state.parse(change.whole);
          if (!changed.success || same(changed.value, state)) continue;
          checked++;
          await subject.reset(copyOf(changed.value));
          const read = machine.state.parse(await subject.read());
          if (read.success && same(read.value, state)) gaps.push({ trace: number, step, path: change.path, from: change.from, to: change.to, state });
        }
      }
    }
    const reason = truncated ?? (replayable.length === 0 ? "no trace could be calibrated" : checked === 0 ? "no value of the states could be changed to another state of the machine" : undefined);
    return { status: skipped.length > 0 || reason !== undefined ? "undetermined" : gaps.length > 0 ? "gaps" : "calibrated", checked, gaps, skipped,
      ...(reason === undefined ? {} : { reason }) };
  };

  const replayAll = async (traces: readonly { readonly states: readonly Record<string, unknown>[] }[]): Promise<MachineReplayReport<State, Command>> => {
    let total = 0;
    let why = traces.length ? undefined : "no traces";
    const calibratable: { number: number; states: State[] }[] = [];
    const unreadable: { trace: number; reason: string }[] = [];
    for (const [number, { states }] of traces.entries()) {
      let own: string | undefined;
      total += states.length;
      const all = states.map(({ "mbt::actionTaken": _action, "mbt::nondetPicks": _picks, ...rest }) => machine.state.parse(rest));
      const first = all[0];
      if (!first?.success) { why ??= `Trace ${number} starts at no state`; unreadable.push({ trace: number, reason: `Trace ${number} starts at no state` }); continue; }
      const start = first.value;
      const ch: Node<State, Command>[] = [];
      let at = "";
      let bad: string | undefined;
      try {
        for (let i = 1; i < states.length; i++) {
          const next = all[i]!;
          at = `Trace ${number}, step ${i}`;
          const action = states[i]!["mbt::actionTaken"];
          const tag = (machine.command as { discriminant?: string }).discriminant;
          const cmd = action ? machine.command.parse(tag === undefined ? action : { ...states[i]!["mbt::nondetPicks"] as object, [tag]: action }) : undefined;
          if (!next.success || !cmd?.success) { own = `${at}: ${next.success ? (action !== undefined ? `${show(action)} is not of the machine` : "the state names no command (no mbt::actionTaken; write the trace with quint run --mbt)") : "state is not of the machine"}`; why ??= own; break; }
          const { result, error } = outcomesOf(ch.at(-1)?.state ?? start, cmd.value)[0]!;
          if (result === undefined) { own = `${at}: ${error}`; why ??= own; break; }
          if (!deepEqual(result.state, next.value)) { bad = `the machine does not reach ${show(next.value)}`; break; }
          ch.push({ state: next.value, start, faults: [], command: cmd.value, ...refusedIn(result.steps), depth: ch.length + 1 });
        }
      } catch (e) {
        if (!(e instanceof EvaluationLimit)) throw e;
        own = `${at}: ${e.message}`;
        why ??= own;
      }
      inTrace = number;
      const failure = await replay(start, ch);
      if (failure !== undefined || bad !== undefined) {
        failures.push({ ...(failure ?? { start, steps: [], reason: `${at}: ${bad}` }), trace: number });
        if (failures.length === maxFailures) return { status: "failed", replayed: number + 1, states: total, failure: failures[0]!, ...options.maxFailures === undefined ? {} : { failures } };
        continue;
      }
      if (ch.length === states.length - 1 && own === undefined) calibratable.push({ number, states: [start, ...ch.map(node => node.state)] });
      else unreadable.push({ trace: number, reason: own ?? "the replay stopped before the end of the trace" });
    }
    if (failures.length > 0) return { status: "failed", replayed: traces.length, states: total, failure: failures[0]!, failures, ...(why === undefined ? {} : { reason: why }) };
    const status = why === undefined ? "passed" : "undetermined";
    const calibration = options.calibrate === true ? await calibrateAll(calibratable, unreadable) : undefined;
    return { status, replayed: traces.length, states: total, ...(why === undefined ? {} : { reason: why }), ...(calibration === undefined ? {} : { calibration }) };
  };

  if (options.traces !== undefined) {
    return withReach(await replayAll(options.traces));
  }

  const starts = startsOf(startingMachine(specification), domainLimit, { signedZero: true });
  if (starts.status === "too many") return withReach({ status: "undetermined", replayed: 0, states: 0, reason: starts.reason });
  let states = 0;
  // The states only a step the code disagreed at has led to so far.
  const behind: State[] = [];
  const ended = (reason: string | undefined): MachineReplayReport<State, Command> => {
    const counted = { replayed, states, ...(options.where === undefined ? {} : { leftOut }), ...(specification.bounds === undefined ? {} : { beyondBounds }) };
    if (failures.length > 0) {
      const unreplayed = behind.filter((state, index) => !contains(state) && behind.findIndex(other => deepEqual(other, state)) === index).length;
      return withReach({ status: "failed", ...counted, failure: failures[0]!,
        ...(options.maxFailures === undefined ? {} : { failures, unreplayed }), ...(options.maxFailures === undefined || reason === undefined ? {} : { reason }) });
    }
    return withReach(reason === undefined ? { status: "passed", ...counted } : { status: "undetermined", ...counted, reason });
  };
  for (const start of starts.states) {
    if (contains(start)) continue;
    if (states === maxStates) { incomplete ??= `Reached maxStates (${maxStates}) before exploring every initial state`; continue; }
    remember(start);
    states++;
    nodes.push({ state: start, start, faults: [], mayThrow: false, breaks: [], depth: 0 });
  }
  for (let index = 0; index < nodes.length; index++) {
    const path = nodes[index]!;
    for (const command of commands.values as Command[]) {
      if (options.where !== undefined && !asked("where", { state: path.state, command })) { leftOut++; continue; }
      for (const outcome of outcomesOf(path.state, command)) {
        if (outcome.result === undefined) {
          incomplete ??= outcome.error instanceof Error ? outcome.error.message : String(outcome.error);
          continue;
        }
        const faults = faultsOf(outcome.result.steps);
        if (faults.length > 0 && !injectFaults) continue;
        let refused: Told<State, Command>;
        try { refused = refusedIn(outcome.result.steps); }
        catch (error) {
          if (!(error instanceof EvaluationLimit)) throw error;
          incomplete ??= error.message;
          continue;
        }
        if (replayed === maxReplays) return ended(`Reached maxReplays (${maxReplays}) before replaying every sequence`);
        replayed++;
        const next: Node<State, Command> = { state: outcome.result.state, start: path.start, parent: index, command, faults, ...refused, mayThrow: faults.length > 0 || refused.mayThrow, depth: path.depth + 1 };
        const failure = direct ? await replay(path.state, [next]) : await replay(path.start, chainTo(index, next));
        if (failure !== undefined) {
          failures.push(failure);
          if (!direct) behind.push(next.state);
          if (failures.length === maxFailures) return ended(undefined);
          // Reset straight to a state, the code is where the model is whatever it did on the way there, so the replay goes on from the state the model reaches.
          if (!direct) continue;
        }
        if (!withinBounds(specification, next.state)) { beyondBounds++; continue; }
        const known = contains(next.state);
        if (known && next.depth >= everyTo) continue;
        if (!known) {
          if (states === maxStates) { incomplete ??= `Reached maxStates (${maxStates}) before exploring every reachable state`; continue; }
          remember(next.state);
          states++;
        }
        nodes.push(next);
      }
    }
  }
  if (!commands.exhaustive) incomplete ??= `Command schema could not be exhaustively enumerated within domainLimit (${domainLimit})`;
  return ended(incomplete);
}
