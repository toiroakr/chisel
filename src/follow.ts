// Runs the code once for each drawn run of a machine and compares the two at every step the run goes through, for code that does in one call what the
// machine does in many commands (a deploy, a saga). `replayMachine` asks the code for one command at a time, which such code has no way to do.
import type { Carrying } from "./carrying.js";
import { SpecificationError } from "./behavior.js";
import { domainOf } from "./domain.js";
import { deepEqual, withoutUndefined } from "./equal.js";
import { isMachine, positiveLimit, runMachine } from "./machine.js";
import type { Machine } from "./machine.js";
import { isMachineSpecification, specifyMachine } from "./machine-check.js";
import type { MachineSpecification, MachineTrace } from "./machine-check.js";
import { bucketOf, kept, show, shown } from "./replay.js";
import type { AnySchema } from "./schema.js";
import { simulateMachine } from "./simulate.js";
import type { SimulationReport } from "./simulate.js";
import { copyOf } from "./world.js";

export interface FollowSubject<State, Command, Seen> {
  // Runs the code from `run.start` to its end, calling `reached` wherever it stands at a step of the machine, with what it shows there.
  // `run.commands` and `run.steps` hold what the machine did, for code that is told which commands come or which effects fail.
  readonly run: (run: MachineTrace<State, Command>, reached: (place: string, seen?: Seen) => void) => unknown;
  // The name of the step a state is, as `reached` names it. A state it answers undefined for is one the code cannot be seen in, and is passed over.
  readonly place: (state: State) => string | undefined;
  // What the code must show there. Without it only the names and their order are compared.
  readonly shows?: (state: State) => Seen;
}

// One value the code showed at `place` otherwise than the machine: a field one side lacks is undefined there.
export interface FollowDifference {
  readonly place: string;
  readonly at: string;
  readonly expected: unknown;
  readonly actual: unknown;
}

export interface FollowFailure<State, Command> {
  // Its place among the runs drawn, from 0.
  readonly run: number;
  readonly start: State;
  readonly commands: readonly Command[];
  // The steps of the machine and those the code reached, each in order.
  readonly expected: readonly string[];
  readonly reached: readonly string[];
  readonly reason: string;
  readonly differences: readonly FollowDifference[];
  readonly threw?: unknown;
}

export interface FollowReportFields<State, Command> {
  readonly status: "passed" | "failed" | "undetermined";
  // How many different runs the code was run for. Runs drawn twice are run once.
  readonly runs: number;
  // How many of them the code disagreed with.
  readonly failed: number;
  readonly reason?: string;
  // The disagreements kept, those of the fewest steps and the smallest start first.
  readonly failure?: FollowFailure<State, Command>;
  readonly failures?: readonly FollowFailure<State, Command>[];
  // As `simulateMachine` reports them: how many of the runs drawn entered each goal the machine declares.
  readonly reached?: SimulationReport<State, Command>["reached"];
  // Only where the machine broke a law of its own, so the code was compared with nothing.
  readonly counterexample?: MachineTrace<State, Command>;
}
export type FollowReport<State, Command> = Carrying<FollowReportFields<State, Command>, "failed", "failure" | "failures">;

const messageOf = (error: unknown) => error instanceof Error ? error.message : String(error);
// Every place two values differ at, each with what either side holds there.
function compared(expected: unknown, actual: unknown, place: string): FollowDifference[] {
  const plain = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype;
  const walk = (left: unknown, right: unknown, at: string): FollowDifference[] => {
    if (deepEqual(left, right)) return [];
    const lists = Array.isArray(left) && Array.isArray(right);
    const inside = !lists && !(plain(left) && plain(right)) ? [] : [...new Set([...Object.keys(left), ...Object.keys(right)])].flatMap(key =>
      walk((left as Record<string, unknown>)[key], (right as Record<string, unknown>)[key], lists ? `${at}[${key}]` : at === "" ? key : `${at}.${key}`));
    return inside.length > 0 ? inside : [{ place, at: at === "" ? "what it shows" : at, expected: kept(left), actual: kept(right) }];
  };
  return walk(withoutUndefined(expected), withoutUndefined(actual), "");
}

export async function followRuns<State, Command, Seen = unknown>(target: Machine<State, Command> | MachineSpecification<State, Command>,
  subject: FollowSubject<NoInfer<State>, NoInfer<Command>, Seen>, options: {
    readonly runs?: number;
    // The most commands of a run, which ends before that where no command changes the state any more.
    readonly steps?: number;
    readonly seed?: number | string;
    readonly faultRate?: number;
    // The runs themselves, such as `simulateMachine` answered, in place of drawing them.
    readonly traces?: readonly MachineTrace<NoInfer<State>, NoInfer<Command>>[];
    // How many disagreements to keep. Every run is followed all the same.
    readonly maxFailures?: number;
    readonly domainLimit?: number;
  } = {}): Promise<FollowReport<State, Command>> {
  if (!isMachine(target) && !isMachineSpecification(target)) throw new SpecificationError("followRuns takes a machine or its specification");
  for (const name of ["run", "place"] as const) if (typeof subject[name] !== "function") throw new SpecificationError(`The subject has no ${name} function`);
  const specification = (isMachineSpecification(target) ? target : specifyMachine(target as Machine<State, Command>)) as MachineSpecification<State, Command>;
  const machine = specification.machine;
  const { runs, steps, seed, faultRate } = options;
  if (options.traces !== undefined) for (const [name, given] of Object.entries({ runs, steps, seed, faultRate })) {
    if (given !== undefined) throw new SpecificationError(`${name} is not used with traces, which are the runs themselves`);
  }
  const maxFailures = positiveLimit(options.maxFailures, 10, "maxFailures");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const count = positiveLimit(runs, 100, "runs");
  const simulated = options.traces !== undefined ? undefined
    : simulateMachine(specification, { runs: count, traces: count, draw: "accepted", domainLimit, ...(steps === undefined ? {} : { steps }), ...(seed === undefined ? {} : { seed }), ...(faultRate === undefined ? {} : { faultRate }) });
  const goals = simulated?.reached === undefined ? {} : { reached: simulated.reached };
  if (simulated?.status === "broken") {
    return { status: "undetermined", runs: 0, failed: 0, ...goals, counterexample: simulated.counterexample,
      reason: `The machine breaks a law of its own, so the code was not compared with it: ${simulated.reason} (${simulated.reproduce})` };
  }
  const traces = options.traces ?? simulated?.traces ?? [];

  // Whether some command still changes the state, so the run ended for want of steps and the code may go on past it.
  let commands: ReturnType<typeof domainOf> | undefined;
  const goesOn = (state: State): boolean => {
    commands ??= domainOf(machine.command as AnySchema, domainLimit);
    return !commands.exhaustive || (commands.values as Command[]).some(command => {
      try { return !deepEqual(runMachine(machine, state, command).state, state); } catch { return true; }
    });
  };
  const placed = (state: State): string | undefined => {
    const place: unknown = subject.place(copyOf(state));
    if (place !== undefined && typeof place !== "string") throw new SpecificationError(`place must answer a string or undefined, but answered ${show(place)} for ${show(state)}`);
    return place;
  };

  const seen = new Set<string>();
  const failures: FollowFailure<State, Command>[] = [];
  let [followed, short] = [0, 0];
  let late: string | undefined;
  for (const [run, trace] of traces.entries()) {
    const key = bucketOf([trace.start, trace.commands, trace.steps]);
    if (seen.has(key)) continue;
    seen.add(key);
    followed++;
    // A step that leaves the state as it is, is nowhere the code could be seen to arrive.
    const way = trace.steps.flatMap(({ before, after }) => {
      const place = deepEqual(before, after) ? undefined : placed(after);
      return place === undefined ? [] : [{ place, state: after }];
    });
    const last = trace.steps.at(-1)?.after ?? trace.start;
    const [reached, found]: [string[], FollowDifference[]] = [[], []];
    let reason: string | undefined;
    let [ended, lost, past] = [false, false, false];
    const arrive = (place: string, shownThere?: Seen) => {
      if (ended) { late ??= place; throw new SpecificationError(`reached(${show(place)}) was called after the run had ended: await what calls it`); }
      const next = way[reached.length];
      reached.push(place);
      if (lost || past) return;
      if (next === undefined && goesOn(last)) { past = true; return; }
      if (next?.place !== place) {
        lost = true;
        reason ??= next === undefined ? `The code reached ${place} after the machine's last step` : `The code reached ${place} where the machine reaches ${next.place}`;
        return;
      }
      if (subject.shows === undefined) return;
      const unlike = compared(subject.shows(copyOf(next.state)), shownThere, place);
      if (unlike.length > 0) reason ??= `At ${place}, ${unlike[0]!.at} is ${shown(unlike[0]!.actual)} where the machine has ${shown(unlike[0]!.expected)}`;
      found.push(...unlike);
    };
    let threw: { readonly error: unknown } | undefined;
    try { await subject.run(copyOf(trace), arrive); }
    catch (error) { threw = { error }; }
    ended = true;
    if (past) { if (reason === undefined) { short++; continue; } }
    else if (threw !== undefined) reason ??= `The code threw ${show(messageOf(threw.error))} ${reached.length === 0 ? "before its first step" : `after ${reached.at(-1)}`}`;
    else if (reached.length < way.length) reason ??= `The code ended ${reached.length === 0 ? "without a step" : `after ${reached.at(-1)}`} where the machine goes on to ${way[reached.length]!.place}`;
    if (reason !== undefined) failures.push({ run, start: trace.start, commands: trace.commands, expected: way.map(step => step.place), reached, reason, differences: found, ...(threw === undefined ? {} : { threw: threw.error }) });
  }
  if (late !== undefined) throw new SpecificationError(`reached(${show(late)}) was called after the run had ended: await what calls it`);

  const base = { runs: followed, failed: failures.length, ...goals };
  if (failures.length > 0) {
    const size = new Map(failures.map(failure => [failure, show(failure.start).length]));
    failures.sort((left, right) => left.expected.length - right.expected.length || size.get(left)! - size.get(right)!);
    return { ...base, status: "failed", reason: failures[0]!.reason, failure: failures[0]!, failures: failures.slice(0, maxFailures) };
  }
  if (followed === 0) return { ...base, status: "undetermined", reason: "No run was drawn whole, so the code was not run" };
  if (short > 0) return { ...base, status: "undetermined", reason: `In ${short} of ${followed} runs the code went on past the last step drawn: raise steps` };
  return { ...base, status: "passed" };
}
