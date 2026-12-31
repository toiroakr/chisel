// Runs one set of command sequences against the real thing once, keeps what it did, and holds a stand-in (a mock, a fake, a rewrite) to it.
// The model only chooses which sequences to run: what is right is what the recorded code did, never what the model says.
import { SpecificationError } from "./behavior.js";
import type { Carrying } from "./carrying.js";
import { domainOf } from "./domain.js";
import { commandSchemaOf, startingMachine, withinBounds } from "./machine-bounds.js";
import { deepEqual } from "./equal.js";
import { EvaluationLimit } from "./exact.js";
import { startsOf } from "./initial.js";
import { isMachine, positiveLimit, runMachine } from "./machine.js";
import type { Machine } from "./machine.js";
import { isMachineSpecification } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { bucketOf, show } from "./replay.js";
import type { AnySchema } from "./schema.js";
import { copyOf } from "./world.js";

export interface CommandSequence<State, Command> {
  readonly start: State;
  readonly commands: readonly Command[];
}

export interface CoveringSequences<State, Command> {
  // `complete`: every command is run in every state the machine reaches; `undetermined`: a limit cut the search (`reason`), so some are not.
  readonly status: "complete" | "undetermined";
  readonly reason?: string;
  readonly states: number;
  // How many pairs of a state and a command the sequences run at least once.
  readonly steps: number;
  // How many commands the sequences hold, the ones run again on the way to a pair not run yet among them.
  readonly commands: number;
  readonly sequences: readonly CommandSequence<State, Command>[];
}

// Sequences that run every command in every state the machine reaches, with few commands and few resets: from the state it is in, a sequence takes a
// command not run there yet, and goes the shortest way to the nearest state holding one where there is none. Every effect succeeds.
export function coveringSequences<State, Command>(target: Machine<State, Command> | MachineSpecification<State, Command>, options: {
  // The steps to run: one it answers false for is left out, and so is every state only such steps lead to.
  readonly where?: (step: { readonly state: NoInfer<State>; readonly command: NoInfer<Command> }) => boolean;
  // A sequence ends after this many commands and the next begins at a start, so that one disagreement hides less of what follows it.
  readonly maxLength?: number;
  readonly maxStates?: number;
  readonly maxCommands?: number;
  readonly domainLimit?: number;
} = {}): CoveringSequences<State, Command> {
  if (!isMachine(target) && !isMachineSpecification(target)) throw new SpecificationError("coveringSequences takes a machine or its specification");
  const specification = (isMachineSpecification(target) ? target : { machine: target }) as Pick<MachineSpecification<State, Command>, "machine" | "bounds">;
  const machine = specification.machine;
  if (options.where !== undefined && typeof options.where !== "function") throw new SpecificationError("where must be a function of a step ({ state, command }) that answers a boolean");
  const maxLength = options.maxLength === undefined ? Infinity : positiveLimit(options.maxLength, 1, "maxLength");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const domain = domainOf(commandSchemaOf(specification), domainLimit, [], { signedZero: true });
  const starts = startsOf(startingMachine(specification), domainLimit, { signedZero: true });
  if (starts.status === "too many") return { status: "undetermined", reason: starts.reason, states: 0, steps: 0, commands: 0, sequences: [] };
  let reason = domain.exhaustive ? undefined : `Command schema could not be exhaustively enumerated within domainLimit (${domainLimit})`;

  // The states found, each with the state every command left in leads to.
  interface Place { readonly state: State; readonly out: { readonly command: Command; readonly to: number }[] }
  const places: Place[] = [];
  const buckets = new Map<string, number[]>();
  const placeOf = (state: State): number | undefined => {
    const key = bucketOf(state);
    const held = buckets.get(key) ?? [];
    const found = held.find(index => deepEqual(places[index]!.state, state));
    if (found !== undefined) return found;
    if (places.length === maxStates) { reason ??= `Reached maxStates (${maxStates}) before exploring every reachable state`; return undefined; }
    places.push({ state, out: [] });
    buckets.set(key, [...held, places.length - 1]);
    return places.length - 1;
  };
  const roots = [...new Set(starts.states.map(placeOf).filter(index => index !== undefined))];
  for (let index = 0; index < places.length; index++) {
    const { state, out } = places[index]!;
    if (!withinBounds(specification, state)) continue;
    for (const command of domain.values as readonly Command[]) {
      if (options.where !== undefined) {
        const taken: unknown = options.where({ state: copyOf(state), command: copyOf(command) });
        if (typeof taken !== "boolean") throw new SpecificationError(`where must answer a boolean, but answered ${show(taken)} for ${show(command)} in ${show(state)}`);
        if (!taken) continue;
      }
      try {
        const to = placeOf(runMachine(machine, state, command, { maxCommands }).state);
        if (to !== undefined) out.push({ command, to });
      } catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        reason ??= error.message;
      }
    }
  }

  const open = places.map(place => place.out.map((_edge, index) => index));
  // The shortest way from `from` to a state with a command not run yet: the edges taken, of which none where `from` is one.
  const way = (from: readonly number[]): { readonly root: number; readonly edges: readonly { command: Command; to: number }[] } | undefined => {
    const reached = new Map<number, { readonly by?: { command: Command; to: number }; readonly before?: number }>(from.map(index => [index, {}]));
    for (const index of reached.keys()) {
      if (open[index]!.length > 0) {
        const edges: { command: Command; to: number }[] = [];
        let at = index;
        for (let step = reached.get(at)!; step.by !== undefined; step = reached.get(at)!) { edges.unshift(step.by); at = step.before!; }
        return { root: at, edges };
      }
      for (const edge of places[index]!.out) if (!reached.has(edge.to)) reached.set(edge.to, { by: edge, before: index });
    }
    return undefined;
  };
  const sequences: CommandSequence<State, Command>[] = [];
  let total = 0;
  let steps = 0;
  for (let next = way(roots); next !== undefined; next = way(roots)) {
    const commands: Command[] = [];
    let at = next.root;
    // The first way is taken whole even where it is longer than `maxLength`, since the pair at its end is reached by no shorter one.
    for (let more: typeof next | undefined = next; more !== undefined; more = way([at])) {
      if (commands.length > 0 && commands.length + more.edges.length + 1 > maxLength) break;
      for (const edge of more.edges) { commands.push(edge.command); at = edge.to; }
      const edge = places[at]!.out[open[at]!.shift()!]!;
      commands.push(edge.command);
      at = edge.to;
      steps++;
    }
    total += commands.length;
    sequences.push({ start: copyOf(places[next.root]!.state), commands: copyOf(commands) });
  }
  return { status: reason === undefined ? "complete" : "undetermined", ...(reason === undefined ? {} : { reason }), states: places.length, steps, commands: total, sequences };
}

export interface RecordingSubject<State, Command> {
  // Puts the code in the state a sequence starts from.
  readonly reset: (state: State) => void | Promise<void>;
  // Applies one command. What it answers is recorded, and so is that it threw.
  readonly run: (command: Command) => unknown;
  // What the code shows, read back after `reset` and after every command.
  readonly read: () => unknown;
}

export interface RecordedStep<Command> {
  readonly command: Command;
  // What `read` answered after the command.
  readonly state: unknown;
  // What `run` answered; absent where it answered nothing or threw.
  readonly answer?: unknown;
  // The message `run` threw with.
  readonly threw?: string;
}

export interface RecordedRun<State, Command> {
  readonly start: State;
  // What `read` answered after the reset.
  readonly state: unknown;
  readonly steps: readonly RecordedStep<Command>[];
}

// Plain JSON, to be kept in a file beside the test that replays it.
export interface Recording<State = unknown, Command = unknown> {
  readonly version: 1;
  readonly runs: readonly RecordedRun<State, Command>[];
}

const written = (value: unknown, what: string): unknown => {
  let back: unknown;
  try { back = JSON.parse(JSON.stringify(value)); }
  catch { back = undefined; }
  if (back === undefined || !deepEqual(back, value)) throw new SpecificationError(`${what} is ${shown(value)}, which JSON does not write as it is: answer plain data (strings, numbers, booleans, null, lists and records)`);
  return back;
};
const shown = (value: unknown) => { try { return show(value); } catch { return String(value); } };

const functionsOf = (subject: RecordingSubject<any, any>) => {
  for (const name of ["reset", "run", "read"] as const) {
    if (typeof subject?.[name] !== "function") throw new SpecificationError(`The subject has no ${name} function`);
  }
};

const stepOf = async <Command>(subject: RecordingSubject<any, Command>, command: Command): Promise<RecordedStep<Command>> => {
  let answer: unknown;
  let threw: string | undefined;
  try { answer = await subject.run(copyOf(command)); }
  catch (error) { threw = error instanceof Error ? error.message : String(error); }
  // The answer is written before the state is read, since the code may go on changing what it handed out.
  const kept = answer === undefined ? undefined : written(answer, `What run answers for ${show(command)}`);
  return { command, state: written(await subject.read(), `What read answers after ${show(command)}`),
    ...(answer === undefined ? {} : { answer: kept }), ...(threw === undefined ? {} : { threw }) };
};

// Runs each sequence from a reset, one command at a time, and answers what the code did.
export async function recordRuns<State, Command>(sequences: readonly CommandSequence<State, Command>[], subject: RecordingSubject<NoInfer<State>, NoInfer<Command>>): Promise<Recording<State, Command>> {
  functionsOf(subject);
  const runs: RecordedRun<State, Command>[] = [];
  for (const { start, commands } of sequences) {
    written(start, "The start of a sequence");
    await subject.reset(copyOf(start));
    const state = written(await subject.read(), "What read answers after reset");
    const steps: RecordedStep<Command>[] = [];
    for (const command of commands) {
      written(command, "A command");
      steps.push(await stepOf(subject, command));
    }
    runs.push({ start: copyOf(start), state, steps });
  }
  return { version: 1, runs };
}

// Traces of a model written elsewhere, read by `fromItf` from what Quint's `run --mbt` writes, as a recording: code replayed against it is held to
// that model, and no machine is written a second time. `state` says what the subject's `read` shows in a state of the trace.
export function recordingOf<Command = unknown>(traces: readonly { readonly states: readonly Record<string, unknown>[] }[], options: {
  readonly state: (state: Record<string, unknown>) => unknown;
  // The command of a step, from the action Quint named ("" for a branch with no name) and the values it picked.
  readonly command: (step: { readonly action: string; readonly picks: Record<string, unknown> }) => Command;
}): Recording<Record<string, unknown>, Command> {
  for (const name of ["state", "command"] as const) {
    if (typeof options?.[name] !== "function") throw new SpecificationError(`recordingOf needs a ${name} function`);
  }
  const runs = traces.map(({ states }, number) => {
    const at = (index: number) => {
      const { "mbt::actionTaken": action, "mbt::nondetPicks": picks, ...rest } = states[index]!;
      const where = `Trace ${number}, step ${index}`;
      if (index > 0 && typeof action !== "string") throw new SpecificationError(`${where}: the state names no command (no mbt::actionTaken; write the trace with quint run --mbt)`);
      return { rest, where, state: written(options.state(copyOf(rest)), `${where}: what state answers`), action: action as string, picks: (picks ?? {}) as Record<string, unknown> };
    };
    if (states.length === 0) throw new SpecificationError(`Trace ${number} holds no state`);
    const first = at(0);
    return { start: written(first.rest, first.where) as Record<string, unknown>, state: first.state, steps: states.slice(1).map((_state, index) => {
      const { where, state, action, picks } = at(index + 1);
      return { command: written(options.command({ action, picks: copyOf(picks) }), `${where}: what command answers`) as Command, state };
    }) };
  });
  return { version: 1, runs };
}

export interface RecordingDifference<Command> {
  // The run's place in the recording, and how many commands in the difference is (0: right after the reset).
  readonly run: number;
  readonly step: number;
  // The commands from the reset to the one the difference is after.
  readonly commands: readonly Command[];
  readonly on: "state" | "answer" | "throw";
  readonly recorded: unknown;
  readonly actual: unknown;
  readonly reason: string;
}

export type RecordingReport<Command> = Carrying<RecordingReportFields<Command>, "failed", "failure" | "failures">;
export interface RecordingReportFields<Command> {
  readonly status: "passed" | "failed" | "undetermined";
  readonly reason?: string;
  readonly runs: number;
  // How many recorded commands were run, and how many were not because an earlier one of their run left another state.
  readonly steps: number;
  readonly unreplayed: number;
  readonly failure?: RecordingDifference<Command>;
  // Every difference, `failure` first.
  readonly failures?: readonly RecordingDifference<Command>[];
}

// Runs a recording's commands on other code and compares what it shows, what it answers and whether it throws with what was recorded.
export async function replayRecording<State, Command>(recording: Recording<State, Command>, subject: RecordingSubject<NoInfer<State>, NoInfer<Command>>): Promise<RecordingReport<Command>> {
  functionsOf(subject);
  if (recording?.version !== 1 || !Array.isArray(recording.runs)) throw new SpecificationError("replayRecording takes what recordRuns answered, version 1");
  const failures: RecordingDifference<Command>[] = [];
  let ran = 0;
  let unreplayed = 0;
  for (const [run, { start, state, steps }] of recording.runs.entries()) {
    const commands: Command[] = [];
    const differ = (on: RecordingDifference<Command>["on"], recorded: unknown, actual: unknown, said: string) => {
      failures.push({ run, step: commands.length, commands: [...commands], on, recorded, actual,
        reason: `${commands.length === 0 ? "After the reset" : `After ${commands.map(command => show(command)).slice(-3).join(", ")}${commands.length > 3 ? ` (the last of ${commands.length} commands)` : ""}`} ${said}` });
    };
    const sameState = (recorded: unknown, actual: unknown) => {
      if (deepEqual(recorded, actual)) return true;
      differ("state", recorded, actual, `${show(recorded)} was recorded but the subject reads ${show(actual)}`);
      return false;
    };
    await subject.reset(copyOf(start));
    let agrees = sameState(state, written(await subject.read(), "What read answers after reset"));
    for (const step of steps) {
      // Once the states differ, what follows says nothing of the commands that follow.
      if (!agrees) break;
      commands.push(step.command);
      ran++;
      const actual = await stepOf(subject, step.command);
      if ((step.threw === undefined) !== (actual.threw === undefined)) {
        differ("throw", step.threw, actual.threw, step.threw === undefined ? `the subject throws ${show(actual.threw)}, which was not recorded` : `${show(step.threw)} was thrown when recorded, but the subject throws nothing`);
      } else if (!deepEqual(step.answer, actual.answer)) {
        differ("answer", step.answer, actual.answer, `${show(step.answer)} was answered when recorded, but the subject answers ${show(actual.answer)}`);
      }
      agrees = sameState(step.state, actual.state);
    }
    unreplayed += steps.length - commands.length;
  }
  const counts = { runs: recording.runs.length, steps: ran, unreplayed };
  if (failures.length > 0) return { status: "failed", ...counts, failure: failures[0]!, failures };
  return ran === 0 ? { status: "undetermined", reason: "The recording holds no command", ...counts } : { status: "passed", ...counts };
}
