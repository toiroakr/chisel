import { domainOf } from "./domain.js";
import { EvaluationLimit } from "./exact.js";
import { MachineFailure, MachineLimitError, positiveLimit, runMachine } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { isPlain, notesOfLaw, violationOf } from "./machine-check.js";
import type { MachineSpecification, MachineTrace } from "./machine-check.js";
import type { LawNotes } from "./world.js";
import { SpecificationError } from "./behavior.js";
import { deepEqual } from "./equal.js";
import type { AnySchema } from "./schema.js";
import { checks, mulberry32 } from "./world.js";
import { drawStart } from "./initial.js";
import { commandDraw } from "./command-draw.js";
import type { TriedCommands } from "./command-draw.js";
import type { Carrying } from "./carrying.js";

export type SimulationReport<State, Command> = Carrying<SimulationReportFields<State, Command>, "broken", "counterexample">;
export interface SimulationReportFields<State, Command> {
  // Sampling proves nothing, so there is no `held`: a run that found nothing is `undetermined`.
  readonly status: "broken" | "undetermined";
  readonly runs: number;
  readonly steps: number;
  readonly seed: number;
  readonly reason: string;
  readonly reproduce: string;
  readonly counterexample?: MachineTrace<State, Command>;
  // Only with `traces`: the first runs that broke nothing and were walked to their end, whole, in the order they were drawn. `toItf(trace, { status: "ok" })` writes one out.
  readonly traces?: readonly MachineTrace<State, Command>[];
  // Present when the counterexample was cut down from the walk that found it: how many commands that walk drew and how many remain.
  // `exhausted` says the search for a shorter trace stopped at `shrinkLimit` replays, so a shorter one may exist.
  readonly shrunk?: { readonly from: number; readonly to: number; readonly exhausted?: true };
  // Only where the command schema holds more than `domainLimit` commands (any id, any amount): what the runs drew of it, since the commands were chosen and not listed.
  readonly tried?: TriedCommands;
  // One entry per declared goal, absent when the machine declares none. A goal a walk entered is `reached`, with the commands of that walk up to the state
  // (not shrunk); every other goal is `undetermined`, never `unreached`, since sampling cannot show that no run gets there.
  // `observedIn` is how many of the `runs` walks entered the goal in some state, the rate Quint's `--witnesses` reports.
  readonly reached?: readonly (LawNotes & { readonly name: string; readonly status: "reached" | "undetermined"; readonly observedIn: number; readonly trace?: MachineTrace<State, Command>; readonly traces?: readonly MachineTrace<State, Command>[] })[];
}

const STUCK = "Stuck in a state that is not terminal: no command changes it";

// Replays `commands` from `start`, each effect failing or the process dying as `tapes` says (a choice past the tape is an effect that succeeds, which is as much a run of the machine as one that fails),
// and answers the first property it breaks, with the steps up to there. The same reading as the walk, so a replay is a real run.
function replayed<State, Command>(specification: MachineSpecification<State, Command>, start: State, commands: readonly Command[],
  tapes: readonly (readonly boolean[])[], maxCommands: number, stuckAt: (state: State) => boolean | undefined): { readonly reason: string; readonly steps: readonly MachineStep<State, Command>[]; readonly ran: number } | undefined {
  let state = start;
  const steps: MachineStep<State, Command>[] = [];
  for (const [index, command] of commands.entries()) {
    const tape = tapes[index]!;
    let used = 0;
    const choose = () => tape[used++] === true;
    let taken: readonly MachineStep<State, Command>[];
    try {
      const result = runMachine(specification.machine, state, command, { maxCommands, fails: choose, ...(specification.crashes ? { dies: choose } : {}) });
      taken = result.steps;
      state = result.state;
    } catch (error) {
      const done = error instanceof MachineLimitError || error instanceof MachineFailure ? error.steps as MachineStep<State, Command>[] : undefined;
      if (done === undefined) throw error;
      if (error instanceof MachineFailure) return { reason: error.message, steps: [...steps, ...done], ran: index + 1 };
      try {
        const found = violationOf(specification, done);
        return found === undefined ? undefined : { reason: found.reason, steps: [...steps, ...done], ran: index + 1 };
      } catch (inner) { if (inner instanceof EvaluationLimit) return undefined; throw inner; }
    }
    steps.push(...taken);
    try {
      const found = violationOf(specification, taken);
      if (found !== undefined) return { reason: found.reason, steps, ran: index + 1 };
    } catch (error) { if (error instanceof EvaluationLimit) return undefined; throw error; }
  }
  return commands.length > 0 && stuckAt(state) === true ? { reason: STUCK, steps, ran: commands.length } : undefined;
}

// Drops commands from a violating walk, one and then two at a time, keeping a drop when a replay from the start breaks with the same
// reason (not only the same invariant: a failed effect or a death that causes it is part of the reason). Each command keeps the faults
// it drew in the walk, so a replay is a run the walk could have taken; a replay that breaks sooner ends the trace there.
function shrunkTrace<State, Command>(specification: MachineSpecification<State, Command>, start: State, commands: readonly Command[],
  tapes: readonly (readonly boolean[])[], original: readonly MachineStep<State, Command>[], reason: string, maxCommands: number, limit: number, stuckAt: (state: State) => boolean | undefined): {
    readonly commands: readonly Command[]; readonly steps: readonly MachineStep<State, Command>[]; readonly exhausted: boolean } {
  let kept = commands.map((command, index) => ({ command, tape: tapes[index] ?? [] }));
  let steps = original;
  let replays = 0;
  // Lazy, since the pairs are quadratic in the walk and `limit` stops the search long before a long walk's list would be built.
  const candidates = function* (length: number): Generator<number[]> {
    for (let first = 0; first < length; first++) yield [first];
    for (let first = 0; first < length; first++) for (let second = first + 1; second < length; second++) yield [first, second];
  };
  for (let progress = true; progress;) {
    progress = false;
    for (const dropped of candidates(kept.length)) {
      if (replays === limit) return { commands: kept.map(item => item.command), steps, exhausted: true };
      replays++;
      const rest = kept.filter((_, index) => !dropped.includes(index));
      let found;
      try { found = replayed(specification, start, rest.map(item => item.command), rest.map(item => item.tape), maxCommands, stuckAt); }
      catch (error) { if (error instanceof SpecificationError) continue; throw error; }
      if (found?.reason !== reason) continue;
      kept = rest.slice(0, found.ran);
      steps = found.steps;
      progress = true;
      break;
    }
  }
  return { commands: kept.map(item => item.command), steps, exhausted: false };
}

// 32-bit FNV-1a, a name's own bits for the seed.
function foldedSeed(text: string): number {
  let hash = 0x811c9dc5;
  for (const byte of new TextEncoder().encode(text)) hash = Math.imul(hash ^ byte, 0x01000193) >>> 0;
  return hash;
}

// Samples random runs of a machine, for a state space too large to enumerate with `checkMachine`.
// One seeded stream drives every choice (the start, each command, each failing effect and death),
// so the same seed gives the same runs.
export function simulateMachine<State, Command>(specification: MachineSpecification<State, Command>, options: {
  readonly runs?: number;
  readonly steps?: number;
  // A string is folded into the 32-bit seed (FNV-1a), so a model can be named by its own text.
  readonly seed?: number | string;
  readonly maxCommands?: number;
  readonly domainLimit?: number;
  // Cut the counterexample down by dropping commands, one and then two at a time, while a replay breaks the same property. Default true.
  readonly shrink?: boolean;
  // The most replays the search for a shorter trace makes. Default 10000.
  readonly shrinkLimit?: number;
  // The chance that an effect fails (and, for a machine that declares `crashes`, that the process dies at a point), from 0 to 1. Default 0.2.
  readonly faultRate?: number;
  // `reached`: each goal also lists, in `traces`, the trace of every run that entered it, not only the first run's.
  // Every one is kept in memory (about runs x steps states), and a run that breaks a property ends the sampling, so only the runs up to it are listed.
  readonly collect?: "reached";
  // Keep this many of the runs that broke nothing, for a test to replay against the code the machine describes. The default keeps none.
  readonly traces?: number;
  // `accepted`: a command the machine refuses (`{ refused: "…" }` in the update; for a machine that writes no refusal, one that runs no effect and leaves the state as it was) is no step of a run, and another
  // command is drawn in its place, until none is left and the run ends there. It is still checked. The default, `any`, takes each command drawn as a step.
  readonly draw?: "any" | "accepted";
} = {}): SimulationReport<State, Command> {
  const runs = positiveLimit(options.runs, 100, "runs");
  const length = positiveLimit(options.steps, 20, "steps");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const given = options.seed ?? 1;
  const seed = typeof given === "string" ? foldedSeed(given) : given;
  // The random source reads a seed as 32 unsigned bits, so any other number would draw the runs of another seed.
  if (!Number.isInteger(seed) || seed < 0 || seed > 0xffffffff) {
    throw new SpecificationError(`seed must be an integer from 0 to 4294967295, but was ${given}`);
  }
  const shrinkLimit = positiveLimit(options.shrinkLimit, 10000, "shrinkLimit");
  const faultRate = options.faultRate ?? 0.2;
  if (!(faultRate >= 0 && faultRate <= 1)) throw new SpecificationError(`faultRate must be from 0 to 1, but was ${faultRate}`);
  if (specification.liveness.length > 0) throw new SpecificationError(`Machine ${specification.name} declares liveness (leadsTo, always, eventually or infinitelyOften), which only checkMachine reads`);
  const wanted = options.traces === undefined ? 0 : positiveLimit(options.traces, 1, "traces");
  const traces: MachineTrace<State, Command>[] = [];
  const kept = () => options.traces === undefined ? {} : { traces };
  // A function of values is not read for whether it refuses anything, so a command it does nothing for is one it did not take.
  const unread = isPlain(specification);
  const accepted = (taken: readonly MachineStep<State, Command>[]): boolean => specification.machine.refusals !== undefined && !unread ? taken[0]?.refused === undefined
    : taken[0]?.refused === undefined && taken.some(step => step.events !== undefined || step.performed !== undefined && step.performed.length > 0 || step.died !== undefined || !deepEqual(step.before, step.after));
  const reproduce = `Use seed=${typeof given === "string" ? JSON.stringify(given) : seed} to reproduce`;
  const random = mulberry32(seed);
  const domain = domainOf(specification.machine.command as AnySchema, domainLimit);
  const commands = domain.values as Command[];
  const chosen = domain.exhaustive || commands.length === 0 ? undefined : commandDraw(specification, random, maxCommands);
  const tried = () => chosen === undefined ? {} : { tried: chosen.tried() };
  // A command the machine took in no run was looked at only where it is refused, which a reader of "no violation" would not guess.
  const neverTaken = () => {
    const names = chosen === undefined ? [] : Object.entries(chosen.tried().commands).filter(([, count]) => count.accepted === 0).map(([name]) => name);
    return names.length === 0 ? "" : `; no run had the machine take ${names.join(", ")}`;
  };
  let incomplete: string | undefined;
  let total = 0;
  // A goal is looked at in every state a walk is in, so the first trace to one is the walk's own shortest.
  const goals = specification.reaches.map(goal => ({ goal, found: undefined as MachineTrace<State, Command> | undefined, observedIn: 0, lastRun: -1, traces: [] as MachineTrace<State, Command>[] }));
  // The run being walked, or -1 while the listed starts are looked at before any run, which count for no run.
  let currentRun = -1;
  const observe = (state: State, start: State, drawn: readonly Command[], steps: readonly MachineStep<State, Command>[]) => {
    for (const goal of goals) {
      if (goal.found !== undefined && (currentRun < 0 || goal.lastRun === currentRun)) continue;
      try {
        if (!checks(goal.goal.holds, state)) continue;
        if (currentRun >= 0) { goal.observedIn++; goal.lastRun = currentRun; }
        const collecting = options.collect === "reached" && currentRun >= 0;
        if (goal.found !== undefined && !collecting) continue;
        const trace = { start, commands: [...drawn], steps: [...steps], reason: `Reached ${goal.goal.name}` };
        goal.found ??= trace;
        if (collecting) goal.traces.push(trace);
      } catch (error) { if (!(error instanceof EvaluationLimit)) throw error; }
    }
  };
  const reachedOf = (): Pick<SimulationReport<State, Command>, "reached"> => goals.length === 0 ? {} : { reached: goals.map(item => ({
    name: item.goal.name, ...notesOfLaw(item.goal), observedIn: item.observedIn, ...options.collect === "reached" ? { traces: item.traces } : {}, ...item.found ? { status: "reached" as const, trace: item.found } : { status: "undetermined" as const } })) };
  // Whether no command, run with every effect succeeding, changes a state that is not terminal; undefined where that could not be read to the end.
  // A command the schema does not enumerate might be the way out, so a domain cut short claims nothing.
  const probed = new Map<string, { readonly state: State; readonly stuck: boolean | undefined }[]>();
  const stuckAt = (state: State): boolean | undefined => {
    if (specification.terminal === undefined || !domain.exhaustive) return false;
    const key = JSON.stringify(state, (_key, value) => typeof value === "bigint" ? `${value}n` : value) ?? "undefined";
    const bucket = probed.get(key) ?? [];
    probed.set(key, bucket);
    const known = bucket.find(item => deepEqual(item.state, state));
    if (known) return known.stuck;
    let stuck: boolean | undefined = true;
    try {
      if (checks(specification.terminal, state) !== false) stuck = false;
      else for (const command of commands) {
        const result = runMachine(specification.machine, state, command, { maxCommands, fails: () => false });
        if (!deepEqual(result.state, state)) { stuck = false; break; }
      }
    } catch (error) {
      if (!(error instanceof EvaluationLimit || error instanceof MachineLimitError || error instanceof MachineFailure)) throw error;
      incomplete ??= error.message;
      stuck = undefined;
    }
    bucket.push({ state, stuck });
    return stuck;
  };
  if (specification.terminal !== undefined && !domain.exhaustive) incomplete = "the command schema is not enumerated in full, so a state no command changes is not looked for";
  const report = (completed: number): SimulationReport<State, Command> => ({
    status: "undetermined", runs: completed, steps: total, seed, reproduce, ...reachedOf(), ...kept(), ...tried(),
    reason: `sampled ${completed} runs, no violation${incomplete === undefined ? "" : `, but ${incomplete}`}${neverTaken()}`,
  });
  // `commands` are the ones the simulation drew; the steps also hold the commands a machine emitted.
  const broken = (completed: number, start: State, commands: readonly Command[], steps: readonly MachineStep<State, Command>[], reason: string, tapes: readonly (readonly boolean[])[], law?: LawNotes): SimulationReport<State, Command> => {
    const base: SimulationReport<State, Command> = { status: "broken", runs: completed, steps: total, seed, reason, reproduce, ...reachedOf(), ...kept(), ...tried(), counterexample: { start, commands, steps, reason, ...notesOfLaw(law) } };
    if (options.shrink === false || commands.length < 2) return base;
    const result = shrunkTrace(specification, start, commands, tapes, steps, reason, maxCommands, shrinkLimit, stuckAt);
    if (result.commands.length === commands.length && !result.exhausted) return base;
    return { ...base, counterexample: { start, commands: result.commands, steps: result.steps, reason, ...notesOfLaw(law) },
      shrunk: { from: commands.length, to: result.commands.length, ...(result.exhausted ? { exhausted: true as const } : {}) } };
  };
  // A drawn start is held to the invariants as a listed one is, before any command is looked at.
  const startChecked = (start: State, completed: number): SimulationReport<State, Command> | "skip" | undefined => {
    let failed;
    try { failed = specification.invariants.find(item => !checks(item.holds, start)); }
    catch (error) {
      if (!(error instanceof EvaluationLimit)) throw error;
      incomplete ??= error.message;
      return "skip";
    }
    // Before the violation is read, as for a state a command reaches, so a start that is a goal and also breaks an invariant still reaches the goal.
    observe(start, start, [], []);
    if (failed) return broken(completed, start, [], [], `Initial state violates ${failed.name}`, [], failed);
    if (stuckAt(start) === true) return broken(completed, start, [], [], STUCK, []);
    return undefined;
  };
  // A machine with `initialFrom` has no list to check before the runs: each run draws its start and checks it.
  for (const start of specification.machine.initialFrom === undefined ? specification.machine.initial : []) {
    let failed;
    try { failed = specification.invariants.find(item => !checks(item.holds, start)); }
    catch (error) {
      if (!(error instanceof EvaluationLimit)) throw error;
      incomplete ??= error.message;
      continue;
    }
    if (failed) return broken(0, start, [], [], `Initial state violates ${failed.name}`, [], failed);
    observe(start, start, [], []);
    if (stuckAt(start) === true) return broken(0, start, [], [], STUCK, []);
  }
  if (commands.length === 0) {
    incomplete = "the command schema has no value to draw";
    if (specification.machine.initialFrom !== undefined) {
      const startDraw = drawStart(specification.machine, random);
      for (let run = 0; run < runs; run++) {
        currentRun = run;
        const refused = startChecked(startDraw(), run + 1);
        if (refused !== undefined && refused !== "skip") return refused;
      }
    }
    return report(specification.machine.initialFrom === undefined ? 0 : runs);
  }
  const pick = <T>(items: readonly T[]) => items[Math.floor(random() * items.length)] as T;
  const startDraw = specification.machine.initialFrom === undefined ? undefined : drawStart(specification.machine, random);
  for (let run = 0; run < runs; run++) {
    currentRun = run;
    const start = startDraw === undefined ? pick(specification.machine.initial) : startDraw();
    if (startDraw === undefined) observe(start, start, [], []);
    else {
      const refused = startChecked(start, run + 1);
      if (refused === "skip") continue;
      if (refused) return refused;
    }
    let state = start;
    chosen?.startRun();
    const steps: MachineStep<State, Command>[] = [];
    const drawn: Command[] = [];
    // What each failing effect and death of each drawn command answered, so a replay can take the same choices.
    const tapes: boolean[][] = [];
    let whole = true;
    // The commands still to draw from in this state, where only an accepted one is a step.
    let left: Command[] | undefined;
    // Commands chosen one at a time have no end to draw to, so a state where this many in a row are refused ends the run.
    let refusals = 0;
    for (let step = 0; step < length; step++) {
      let command: Command;
      if (chosen !== undefined) {
        const next = chosen.draw(state);
        if (next === undefined || refusals === 20) break;
        command = next;
      } else if (options.draw === "accepted") {
        left ??= [...commands];
        if (left.length === 0) break;
        const at = Math.floor(random() * left.length);
        command = left[at]!;
        left[at] = left[left.length - 1]!;
        left.pop();
      } else command = pick(commands);
      total++;
      drawn.push(command);
      const tape: boolean[] = [];
      tapes.push(tape);
      const choose = () => { const answer = random() < faultRate; tape.push(answer); return answer; };
      let taken: readonly MachineStep<State, Command>[];
      try {
        const result = runMachine(specification.machine, state, command, { maxCommands,
          fails: choose, ...(specification.crashes ? { dies: choose } : {}) });
        taken = result.steps;
        state = result.state;
      } catch (error) {
        if (error instanceof MachineLimitError) {
          // The steps completed before the limit may already break a property.
          const done = error.steps as MachineStep<State, Command>[];
          done.forEach((item, count) => observe(item.after, start, drawn, [...steps, ...done.slice(0, count + 1)]));
          let found: ReturnType<typeof violationOf>;
          try { found = violationOf(specification, done); }
          catch (inner) { if (!(inner instanceof EvaluationLimit)) throw inner; }
          if (found !== undefined) return broken(run + 1, start, drawn, [...steps, ...done], found.reason, tapes, found.law);
          incomplete ??= error.message;
          whole = false;
          break;
        }
        if (!(error instanceof MachineFailure)) throw error;
        const done = error.steps as MachineStep<State, Command>[];
        done.forEach((item, count) => observe(item.after, start, drawn, [...steps, ...done.slice(0, count + 1)]));
        return broken(run + 1, start, drawn, [...steps, ...error.steps as MachineStep<State, Command>[]], error.message, tapes);
      }
      steps.push(...taken);
      chosen?.note(command, accepted(taken), state);
      // Before the violation is read, so a state that is a goal and also breaks a property still reaches the goal.
      taken.forEach((item, count) => observe(item.after, start, drawn, [...steps.slice(0, steps.length - taken.length), ...taken.slice(0, count + 1)]));
      let found: ReturnType<typeof violationOf>;
      try { found = violationOf(specification, taken); }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        incomplete ??= error.message;
        whole = false;
        break;
      }
      if (found !== undefined) return broken(run + 1, start, drawn, steps, found.reason, tapes, found.law);
      if (stuckAt(state) === true) return broken(run + 1, start, drawn, steps, STUCK, tapes);
      if (options.draw === "accepted") {
        if (accepted(taken)) { left = undefined; refusals = 0; }
        else {
          refusals++;
          drawn.pop();
          tapes.pop();
          steps.length -= taken.length;
          step--;
        }
      }
    }
    if (whole && traces.length < wanted) traces.push({ start, commands: [...drawn], steps: [...steps], reason: `Sampled run ${run + 1}` });
  }
  return report(runs);
}
