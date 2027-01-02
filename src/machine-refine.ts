// Refinement: a detailed machine checked against a coarse one, so a larger machine can hold the coarse one in a field instead of the detailed one.
import { SpecificationError } from "./behavior.js";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { EvaluationLimit } from "./exact.js";
import { sampledStarts, startsOf } from "./initial.js";
import { canonicalOf, compileSymmetry, updateGap } from "./machine-symmetry.js";
import type { Symmetries, Symmetry } from "./machine-symmetry.js";
import { MachineLimitError, positiveLimit, runMachineOutcomes } from "./machine.js";
import type { Machine, MachineStep } from "./machine.js";
import type { EventLaw, MachineReport, MachineSpecification } from "./machine-check.js";
import { conditionsAsBooleans, interpret } from "./model.js";
import type { Template } from "./model.js";
import { registerAt } from "./at-term.js";
import { rootTerm } from "./rule.js";
import type { TermOf } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { Nodes, collisionBound, fingerprint, stateKeys } from "./state-key.js";
import { checks } from "./world.js";
import type { Carrying } from "./carrying.js";

// `map` takes a state of the detailed machine to a state of the coarse one. It is read as a model expression, so a choice over the detailed state is written with `choose`.
export interface Abstraction<Detailed = unknown, DetailedCommand = unknown, Coarse = unknown, CoarseCommand = unknown> {
  readonly kind: "abstraction";
  readonly name: string;
  readonly detailed: Machine<Detailed, DetailedCommand>;
  readonly coarse: Machine<Coarse, CoarseCommand>;
  // The coarse specification's `terminal`, when it was given a specification: the outcomes the detailed machine must be able to reach.
  readonly terminal?: unknown;
  // Whether the specification each machine came from explores the process dying (`crashes`), so refinement explores the same outcomes `checkMachine` does.
  readonly crashes?: { readonly detailed: boolean; readonly coarse: boolean };
  readonly map: unknown;
}

export interface Assumption {
  readonly kind: "assumption";
  // The field of the larger machine's state that holds the coarse machine's state in place of the detailed one's.
  readonly field: string;
  readonly refinement: Abstraction;
}

export const isAbstraction = (value: unknown): value is Abstraction =>
  typeof value === "object" && value !== null && (value as { kind?: unknown }).kind === "abstraction";

const machineOf = <S, C>(value: Machine<S, C> | MachineSpecification<S, C>): Machine<S, C> =>
  (value as { kind: string }).kind === "machine-specification" ? (value as MachineSpecification<S, C>).machine : value as Machine<S, C>;

export function abstracts<Detailed, DetailedCommand, Coarse, CoarseCommand>(name: string,
  detailed: Machine<Detailed, DetailedCommand> | MachineSpecification<Detailed, DetailedCommand>,
  coarse: Machine<Coarse, CoarseCommand> | MachineSpecification<Coarse, CoarseCommand>,
  options: { readonly map: (state: TermOf<Detailed>) => Template<NoInfer<Coarse>> }): Abstraction<Detailed, DetailedCommand, Coarse, CoarseCommand> {
  registerAt();
  const map = conditionsAsBooleans(options.map(rootTerm<Detailed>("state")));
  if (map === undefined) throw new SpecificationError(`Abstraction ${name} must map the state to a coarse state`);
  const terminal = (coarse as Partial<MachineSpecification<Coarse, CoarseCommand>>).terminal;
  const crashes = { detailed: (detailed as Partial<MachineSpecification<Detailed, DetailedCommand>>).crashes === true, coarse: (coarse as Partial<MachineSpecification<Coarse, CoarseCommand>>).crashes === true };
  return { kind: "abstraction", name, detailed: machineOf(detailed), coarse: machineOf(coarse), ...terminal === undefined ? {} : { terminal }, ...crashes.detailed || crashes.coarse ? { crashes } : {}, map };
}

// The coarse machine's state stands in the larger machine's `field`: `checkMachine` then also checks that the detailed machine refines the coarse one,
// and its answer is conditional on that check.
export function assumes(field: string, refinement: Abstraction): Assumption {
  if (!isAbstraction(refinement)) throw new SpecificationError(`assumes ${field} takes an abstraction made with abstracts()`);
  return { kind: "assumption", field, refinement };
}

export interface RefinementOptions {
  readonly maxStates?: number;
  readonly maxDepth?: number;
  readonly maxCommands?: number;
  readonly maxOutcomes?: number;
  readonly domainLimit?: number;
  // Interchangeable names of the detailed machine (as `checkMachine`'s `symmetry`): one state of each orbit is explored. The map must give the same coarse state
  // for a state and every permutation of it, which the search holds a sample of the states it explores to, and the machine's update must be symmetric too.
  readonly symmetry?: readonly Symmetry[];
  // Keep a 128-bit hash of each state's key in place of the key: probabilistic (`RefinementReport.fingerprint`), as `checkMachine`'s.
  readonly fingerprint?: boolean;
  // Where the detailed machine's starts are too many to list, check this many drawn from `initialFrom` (with `seed`) each on its own; the answer is never `held`.
  readonly sampleStarts?: number;
  readonly seed?: number;
}

export type RefinementFailure = "start" | "not total" | "unsound step" | "outcome";

export interface RefinementCounterexample<Detailed, DetailedCommand, Coarse> {
  readonly start: Detailed;
  readonly commands: readonly DetailedCommand[];
  readonly steps: readonly MachineStep<Detailed, DetailedCommand>[];
  readonly reason: string;
  // The coarse states the last step goes between, which no coarse command takes (an unsound step) or the start that is no coarse start.
  readonly coarse?: { readonly before?: Coarse; readonly after: Coarse };
}

export type RefinementReport<Detailed = unknown, DetailedCommand = unknown, Coarse = unknown> = Carrying<RefinementReportFields<Detailed, DetailedCommand, Coarse>, "broken", "failure">;
export interface RefinementReportFields<Detailed = unknown, DetailedCommand = unknown, Coarse = unknown> {
  readonly status: "held" | "broken" | "undetermined";
  // Detailed states reached and the steps run from them, and the coarse states the detailed ones map to.
  readonly states: number;
  readonly transitions: number;
  readonly coarseStates: number;
  readonly failure?: RefinementFailure;
  readonly reason?: string;
  readonly counterexample?: RefinementCounterexample<Detailed, DetailedCommand, Coarse>;
  // Coarse states the coarse specification calls terminal that no reachable detailed state maps to.
  readonly unreached?: readonly Coarse[];
  // Only with `symmetry`: `states` counts one state of each orbit, found by trying this many permutations of the declared names on each.
  readonly symmetry?: { readonly permutations: number };
  // Only with `fingerprint`: the answer is probabilistic, as `MachineReport.fingerprint` says.
  readonly fingerprint?: { readonly bits: 128; readonly collisionBound: number };
  // Only with `sampleStarts` where the starts were too many to list.
  readonly sample?: { readonly starts: number; readonly candidates: string; readonly seed: number };
}

// States told apart the way the search of `checkMachine` tells them: by key, and by `deepEqual` where the key is not plain data.
class Registry<T> {
  private readonly keys = stateKeys();
  private readonly exact = new Map<string, number>();
  private readonly loose = new Map<string, { state: T; index: number }[]>();
  // `canonical` takes a state to its orbit's key (and the image that stands for it), `hashed` keeps a hash of a plain key in place of the key.
  constructor(private readonly options: { readonly canonical?: Symmetries; readonly hashed?: boolean } = {}) {}
  // A state is asked about several times (is it seen, is it added, what is its image), and under a symmetry each costs a key for every permutation, so an object's identity is kept while the object lives.
  private readonly known = new WeakMap<object, { readonly key: string; readonly plain: boolean; readonly image: T }>();
  private identity(state: T): { readonly key: string; readonly plain: boolean; readonly image: T } {
    if (typeof state !== "object" || state === null) return this.identityOf(state);
    let found = this.known.get(state);
    if (found === undefined) this.known.set(state, found = this.identityOf(state));
    return found;
  }
  // How many keys were computed (and, with `hashed`, hashed): a state looked up counts whether or not it was kept, which is what a collision bound is over.
  keysComputed = 0;
  private identityOf(state: T): { readonly key: string; readonly plain: boolean; readonly image: T } {
    this.keysComputed++;
    const found = this.options.canonical === undefined ? { ...this.keys.of(state), image: state } : canonicalOf(this.options.canonical, (item: T) => this.keys.of(item), state);
    // As `checkMachine`'s fingerprint does, a state that is no plain data is told apart by its hash too, so the memory is bounded and two states with one hash are one.
    return this.options.hashed === true ? { ...found, key: fingerprint(found.key), plain: true } : found;
  }
  find(state: T): number | undefined {
    const { key, plain, image } = this.identity(state);
    return plain ? this.exact.get(key) : this.loose.get(key)?.find(other => deepEqual(other.state, image))?.index;
  }
  add(state: T, index: number): void {
    const { key, plain, image } = this.identity(state);
    if (plain) this.exact.set(key, index);
    else this.loose.set(key, [...this.loose.get(key) ?? [], { state: image, index }]);
  }
}

const textOf = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` : item) ?? "undefined";

class Cut extends Error {}

// How many of the first states explored, and then every this-many-th, the declared symmetry is held to (the update's symmetry and the map's invariance).
const SYMMETRY_SAMPLE = 64;
const SYMMETRY_STRIDE = 1021;

export function checkRefinement<Detailed, DetailedCommand, Coarse, CoarseCommand>(abstraction: Abstraction<Detailed, DetailedCommand, Coarse, CoarseCommand>,
  options: RefinementOptions = {}): RefinementReport<Detailed, DetailedCommand, Coarse> {
  const symmetries = options.symmetry === undefined ? undefined : compileSymmetry(abstraction.detailed.name, options.symmetry);
  const { hashed, ...searched } = options.sampleStarts === undefined ? refine(abstraction, options, symmetries) : sampled(abstraction, options, symmetries);
  return {
    ...searched,
    ...symmetries === undefined ? {} : { symmetry: { permutations: symmetries.all.length } },
    ...options.fingerprint ? { fingerprint: { bits: 128 as const, collisionBound: collisionBound(hashed) } } : {},
  };
}

// The starts drawn, each checked on its own as a machine with that one start; with no violation the answer is `undetermined`, since the starts not drawn were not checked.
// `hashed` is how many keys the search hashed (every state queued and every state mapped), which is what a fingerprint's collision bound counts.
type Counted<Detailed, DetailedCommand, Coarse> = RefinementReport<Detailed, DetailedCommand, Coarse> & { readonly hashed: number };

function sampled<Detailed, DetailedCommand, Coarse, CoarseCommand>(abstraction: Abstraction<Detailed, DetailedCommand, Coarse, CoarseCommand>,
  options: RefinementOptions, symmetries: Symmetries | undefined): Counted<Detailed, DetailedCommand, Coarse> {
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const listed = startsOf(abstraction.detailed, domainLimit);
  // Where the starts fit, the sample is not needed and the answer is the exact one.
  if (listed.status !== "too many") return refine(abstraction, options, symmetries);
  const count = positiveLimit(options.sampleStarts, 1, "sampleStarts");
  const seed = options.seed ?? 1;
  if (!Number.isInteger(seed) || seed < 0 || seed > 0xffffffff) throw new SpecificationError(`seed must be an integer from 0 to 4294967295, but was ${seed}`);
  const { initialFrom: _from, ...machine } = abstraction.detailed;
  const starts = sampledStarts(abstraction.detailed, count, seed);
  const sample = { starts: starts.length, candidates: listed.candidates, seed };
  let states = 0, transitions = 0, coarseStates = 0, hashed = 0;
  const cut: string[] = [];
  for (const [index, start] of starts.entries()) {
    const report = refine({ ...abstraction, detailed: { ...machine, initial: [start] } as typeof abstraction.detailed }, options, symmetries);
    states += report.states;
    transitions += report.transitions;
    hashed += report.hashed;
    coarseStates = Math.max(coarseStates, report.coarseStates);
    // A start reaches only what is reachable from it, so one that misses a terminal state says nothing about the starts not tried.
    if (report.status === "broken" && report.failure === "outcome") cut.push(`start ${index + 1} does not reach every terminal state of ${abstraction.coarse.name}: ${report.reason ?? "outcome"}`);
    else if (report.status === "broken") return { ...report, states, transitions, hashed, sample, reason: `${report.reason ?? "broken"}; found from start ${index + 1} of ${starts.length} sampled (seed ${seed})` };
    if (report.status === "undetermined") cut.push(`start ${index + 1} is cut off: ${report.reason ?? "undetermined"}`);
  }
  return { status: "undetermined", states, transitions, coarseStates, hashed, sample,
    reason: `${starts.length} sampled starts of ${listed.candidates} candidates (seed ${seed}), ${cut.length === 0 ? "each checked exhaustively" : `${cut.length} of them cut off before the check ended`}, ${states} states in all, no violation; the other starts were not checked, so this is not held${cut.length === 0 ? "" : `; ${cut.join("; ")}`}` };
}

function refine<Detailed, DetailedCommand, Coarse, CoarseCommand>(abstraction: Abstraction<Detailed, DetailedCommand, Coarse, CoarseCommand>,
  options: RefinementOptions, symmetries: Symmetries | undefined): Counted<Detailed, DetailedCommand, Coarse> {
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxDepth = options.maxDepth === undefined ? Infinity : positiveLimit(options.maxDepth, 0, "maxDepth");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const { detailed, coarse } = abstraction;
  const undetermined = (reason: string, counts = { states: 0, transitions: 0, coarseStates: 0, hashed: 0 }): Counted<Detailed, DetailedCommand, Coarse> => ({ status: "undetermined", ...counts, reason });

  const detailedStarts = startsOf(detailed, domainLimit);
  if (detailedStarts.status === "too many") return undetermined(detailedStarts.reason);
  const coarseStarts = startsOf(coarse, domainLimit);
  if (coarseStarts.status === "too many") return undetermined(coarseStarts.reason);
  const detailedCommands = domainOf(detailed.command as AnySchema, domainLimit);
  const coarseCommands = domainOf(coarse.command as AnySchema, domainLimit);
  // An absence ("no coarse command takes this step", "no detailed state maps there") is only shown over every command, so a sample cannot answer held.
  const incomplete: string[] = [];
  if (!detailedCommands.exhaustive) incomplete.push(`the commands of ${detailed.name} were not all enumerated`);
  if (!coarseCommands.exhaustive) incomplete.push(`the commands of ${coarse.name} were not all enumerated`);

  type Image = { readonly value: Coarse } | { readonly error: string };
  const imaged = new Registry<Detailed>({ ...symmetries === undefined ? {} : { canonical: symmetries }, hashed: options.fingerprint === true });
  const images: Image[] = [];
  const coarseSeen = new Registry<Coarse>();
  const coarseList: Coarse[] = [];
  const coarseIndex = (state: Coarse): number => {
    const found = coarseSeen.find(state);
    if (found !== undefined) return found;
    coarseSeen.add(state, coarseList.length);
    coarseList.push(state);
    return coarseList.length - 1;
  };
  const computed = (state: Detailed): Image => {
    let image: Image;
    try {
      const parsed = coarse.state.parse(interpret(abstraction.map, { state }));
      image = parsed.success ? { value: parsed.value } : { error: `the map gives ${textOf(interpret(abstraction.map, { state }))}, which the state of ${coarse.name} refuses: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}` };
    } catch (error) {
      if (error instanceof EvaluationLimit) throw error;
      image = { error: `the map fails: ${error instanceof Error ? error.message : String(error)}` };
    }
    return image;
  };
  const imageOf = (state: Detailed): Image => {
    const known = imaged.find(state);
    if (known !== undefined) return images[known]!;
    const image = computed(state);
    imaged.add(state, images.length);
    images.push(image);
    if ("value" in image) coarseIndex(image.value);
    return image;
  };

  // What the coarse machine does from a state: every state some outcome of some command ends in.
  const successors = new Map<number, { readonly next: Registry<Coarse>; readonly limited: boolean }>();
  const allows = (before: Coarse, after: Coarse): { readonly allowed: boolean; readonly proved: boolean } => {
    const at = coarseIndex(before);
    let known = successors.get(at);
    if (known === undefined) {
      const next = new Registry<Coarse>();
      let count = 0, limited = false;
      for (const command of coarseCommands.values as CoarseCommand[]) {
        for (const outcome of runMachineOutcomes(coarse, before, command, { maxCommands, maxOutcomes, parsed: true, crashes: abstraction.crashes?.coarse === true })) {
          if (outcome.result === undefined) {
            if (outcome.error instanceof MachineLimitError) { limited = true; incomplete.push(`a run of ${coarse.name} reached a limit (${outcome.error.message})`); }
            continue;
          }
          if (next.find(outcome.result.state) === undefined) next.add(outcome.result.state, count++);
        }
      }
      successors.set(at, known = { next, limited });
    }
    const allowed = known.next.find(after) !== undefined;
    // That no command takes a step is shown only by every command, run to its end.
    return { allowed, proved: allowed || (coarseCommands.exhaustive && !known.limited) };
  };

  // The states found, in the order found. A state of plain data waits as its key (read back when it is expanded) and its object is dropped once expanded; what a
  // step went through is not kept, since the trace to a state is rebuilt by running its commands again from the start (a counterexample is the only thing that needs it).
  const queue = new Nodes<Detailed>();
  const startStates = new Map<number, Detailed>();
  const keys = stateKeys();
  const seen = new Registry<Detailed>({ ...symmetries === undefined ? {} : { canonical: symmetries }, hashed: options.fingerprint === true });
  const enqueue = (state: Detailed, at: { readonly parent?: number; readonly command?: number; readonly outcome: number; readonly depth: number; readonly root?: number }) => {
    const { key, plain } = keys.of(state);
    return queue.push(plain ? undefined : state, { ...at, ...plain ? { key } : {} });
  };
  const stateAt = (index: number): Detailed => { const key = queue.key(index); return (key === undefined ? queue.state(index) : keys.decode(key)) as Detailed; };
  const runLimits = { maxCommands, maxOutcomes, parsed: true, crashes: abstraction.crashes?.detailed === true };
  const pathTo = (index: number): { start: Detailed; commands: DetailedCommand[]; steps: MachineStep<Detailed, DetailedCommand>[] } => {
    const chain: number[] = [];
    for (let at: number | undefined = index; at !== undefined; at = queue.parent(at)) chain.unshift(at);
    const start = startStates.get(queue.root(index))!;
    const commands: DetailedCommand[] = [], steps: MachineStep<Detailed, DetailedCommand>[] = [];
    let state: Detailed = start;
    for (const at of chain.slice(1)) {
      const command = detailedCommands.values[queue.command(at)] as DetailedCommand;
      const result = runMachineOutcomes(detailed, state, command, runLimits)[queue.outcome(at)]!.result!;
      commands.push(command);
      steps.push(...result.steps);
      state = result.state;
    }
    return { start, commands, steps };
  };
  // The declared symmetry is held, on the states explored, to what makes one state of an orbit stand for the rest: the map answers alike for a state and its images
  // (which checkRefinement alone can say), and so does the machine's update.
  const symmetryGap = (state: Detailed): string | undefined => {
    if (symmetries === undefined) return undefined;
    const here = imageOf(state);
    for (const permutation of symmetries.tested) {
      const there = computed(permutation.state(state));
      const alike = "value" in here && "value" in there ? deepEqual(here.value, there.value) : "error" in here && "error" in there;
      if (!alike) return `The map is not invariant under the declared symmetry ${permutation.label}: it gives ${"value" in here ? textOf(here.value) : here.error} for ${textOf(state)} and ${"value" in there ? textOf(there.value) : there.error} for its image ${textOf(permutation.state(state))}`;
    }
    return updateGap(symmetries, detailed, { laws: [], transitions: [], requires: {}, tagOf: () => undefined, limits: { maxCommands, maxOutcomes, crashes: abstraction.crashes?.detailed === true } }, state, detailedCommands.values as DetailedCommand[]);
  };
  let transitions = 0;
  const counts = () => ({ states: queue.length, transitions, coarseStates: coarseList.length, hashed: seen.keysComputed + imaged.keysComputed });
  const broken = (failure: RefinementFailure, counterexample: RefinementCounterexample<Detailed, DetailedCommand, Coarse>): Counted<Detailed, DetailedCommand, Coarse> =>
    ({ status: "broken", ...counts(), failure, reason: counterexample.reason, counterexample });

  try {
    const coarseStartSet = new Registry<Coarse>();
    coarseStarts.states.forEach((start, index) => coarseStartSet.add(start, index));
    let cutByStates = false, cutByDepth = false;
    for (const start of detailedStarts.states) {
      if (seen.find(start) !== undefined) continue;
      const image = imageOf(start);
      if ("error" in image) return broken("not total", { start, commands: [], steps: [], reason: `The start ${textOf(start)} maps to no coarse state: ${image.error}` });
      if (coarseStartSet.find(image.value) === undefined) {
        return broken("start", { start, commands: [], steps: [], coarse: { after: image.value }, reason: `The start ${textOf(start)} maps to ${textOf(image.value)}, which is no start of ${coarse.name}` });
      }
      // A start past the budget is still held to the start obligations; it only goes unexplored.
      if (queue.length === maxStates) { cutByStates = true; continue; }
      seen.add(start, queue.length);
      startStates.set(queue.length, start);
      enqueue(start, { outcome: 0, depth: 0 });
    }
    // A limit stops the search from taking new states, never the check of a step already reached: a violation on the boundary is still found.
    for (let index = 0; index < queue.length; index++) {
      const current = stateAt(index);
      const depth = queue.depth(index);
      if (symmetries !== undefined && (index < SYMMETRY_SAMPLE || index % SYMMETRY_STRIDE === 0)) {
        const gap = symmetryGap(current);
        if (gap !== undefined) return undetermined(gap, counts());
      }
      for (const [commandIndex, command] of (detailedCommands.values as DetailedCommand[]).entries()) {
        for (const [outcomeIndex, outcome] of runMachineOutcomes(detailed, current, command, runLimits).entries()) {
          transitions++;
          if (outcome.result === undefined) {
            if (outcome.error instanceof MachineLimitError) return undetermined(`A run of ${detailed.name} reached a limit: ${outcome.error.message}`, counts());
            return undetermined(`A command of ${detailed.name} failed, so its steps cannot be mapped: ${outcome.error instanceof Error ? outcome.error.message : String(outcome.error)}`, counts());
          }
          for (const [at, step] of outcome.result.steps.entries()) {
            // Built only for a step that fails: the trace to a state is rebuilt from its parents, never kept for every step.
            const wheres = () => { const before = pathTo(index); return { start: before.start, commands: [...before.commands, command], steps: [...before.steps, ...outcome.result!.steps.slice(0, at + 1)] }; };
            const from = imageOf(step.before), to = imageOf(step.after);
            if ("error" in to) return broken("not total", { ...wheres(), reason: `The state ${textOf(step.after)} maps to no coarse state: ${to.error}` });
            if ("error" in from) return broken("not total", { ...wheres(), reason: `The state ${textOf(step.before)} maps to no coarse state: ${from.error}` });
            if (deepEqual(from.value, to.value)) continue;
            const taken = allows(from.value, to.value);
            if (taken.allowed) continue;
            if (!taken.proved) return undetermined(`No command of ${coarse.name} that was tried takes it from ${textOf(from.value)} to ${textOf(to.value)} (the step ${textOf(step.before)} to ${textOf(step.after)}), but they were not all run to the end, so it is not shown that none does`, counts());
            return broken("unsound step", { ...wheres(), coarse: { before: from.value, after: to.value },
              reason: `The step from ${textOf(step.before)} to ${textOf(step.after)} takes ${coarse.name} from ${textOf(from.value)} to ${textOf(to.value)}, which no command of ${coarse.name} does and which is no stutter` });
          }
          const state = outcome.result.state;
          if (seen.find(state) !== undefined) continue;
          if (depth >= maxDepth) { cutByDepth = true; continue; }
          if (queue.length === maxStates) { cutByStates = true; continue; }
          seen.add(state, queue.length);
          enqueue(state, { parent: index, command: commandIndex, outcome: outcomeIndex, depth: depth + 1, root: queue.root(index) });
        }
      }
      queue.release(index);
    }
    if (cutByStates) return undetermined(`Reached maxStates (${maxStates}) before exploring every reachable state`, counts());
    if (cutByDepth) return undetermined(`Reached maxDepth (${maxDepth}) before exploring every reachable state`, counts());

    // Every coarse outcome the coarse specification calls terminal must be the image of some reachable detailed state.
    let unreached: Coarse[] | undefined;
    if (abstraction.terminal !== undefined) {
      const reachedImages = new Set<number>(images.flatMap(image => "value" in image ? [coarseIndex(image.value)] : []));
      const reachable = new Registry<Coarse>();
      const order: Coarse[] = [];
      const reach = (state: Coarse) => { if (reachable.find(state) === undefined) { reachable.add(state, order.length); order.push(state); } };
      coarseStarts.states.forEach(reach);
      for (let index = 0; index < order.length; index++) {
        if (order.length > maxStates) throw new Cut(`Reached maxStates (${maxStates}) of ${coarse.name} before every reachable coarse state was found`);
        for (const command of coarseCommands.values as CoarseCommand[]) {
          for (const outcome of runMachineOutcomes(coarse, order[index]!, command, { maxCommands, maxOutcomes, parsed: true, crashes: abstraction.crashes?.coarse === true })) {
            if (outcome.result !== undefined) reach(outcome.result.state);
            else if (outcome.error instanceof MachineLimitError) incomplete.push(`a run of ${coarse.name} reached a limit (${outcome.error.message})`);
          }
        }
      }
      unreached = order.filter(state => checks(abstraction.terminal as never, state) && !reachedImages.has(coarseIndex(state)));
      if (unreached.length > 0 && incomplete.length === 0) {
        return { status: "broken", ...counts(), failure: "outcome", unreached,
          reason: `No reachable state of ${detailed.name} maps to the terminal state${unreached.length === 1 ? "" : "s"} ${unreached.map(textOf).join(", ")} of ${coarse.name}` };
      }
    }
    if (incomplete.length > 0) return undetermined(`${[...new Set(incomplete)].join("; ")}, so what no command does cannot be told: this is not held`, counts());
    return { status: "held", ...counts() };
  } catch (error) {
    if (error instanceof EvaluationLimit || error instanceof Cut) return undetermined(error.message, counts());
    throw error;
  }
}

// What a check of a specification that holds the coarse machine in a field says, beside its own answer.
export interface AssumptionReport<Detailed = unknown, DetailedCommand = unknown, Coarse = unknown> {
  readonly field: string;
  readonly name: string;
  readonly detailed: string;
  readonly coarse: string;
  // `not run` when `refinements: false` asked for it to be left out.
  readonly status: "held" | "broken" | "undetermined" | "not run";
  readonly reason?: string;
  readonly states?: number;
  readonly counterexample?: RefinementCounterexample<Detailed, DetailedCommand, Coarse>;
}

const ANSWERED = new WeakMap<Abstraction, { readonly key: string; readonly report: RefinementReport }>();

export function refinementOf(abstraction: Abstraction, options: RefinementOptions): RefinementReport {
  const key = textOf([options.maxStates, options.maxDepth, options.maxCommands, options.maxOutcomes, options.domainLimit]);
  const known = ANSWERED.get(abstraction);
  if (known?.key === key) return known.report;
  // Only the limits: the exploration options of the check that holds the coarse machine in a field (`fingerprint`, `sampleStarts`, `symmetry`) are about the larger machine, not the detailed one.
  const limits = Object.fromEntries((["maxStates", "maxDepth", "maxCommands", "maxOutcomes", "domainLimit"] as const).flatMap(name => options[name] === undefined ? [] : [[name, options[name]]]));
  const report = checkRefinement(abstraction, limits) as RefinementReport;
  ANSWERED.set(abstraction, { key, report });
  return report;
}

// A result over the coarse machine holds only if the detailed machine refines it, so `held` is never kept without that answer: where the check did not hold
// (or was not run) the status is `undetermined` and the reason says what the result depends on. A `broken` stays: it is a run of the machine as written.
export function withAssumptions<State, Command>(specification: MachineSpecification<State, Command>,
  options: RefinementOptions & { readonly refinements?: boolean }, report: MachineReport<State, Command>): MachineReport<State, Command> {
  if (specification.assumes === undefined || specification.assumes.length === 0 || report.assumes !== undefined) return report;
  const assumes = specification.assumes.map((assumption): AssumptionReport => {
    const { refinement, field } = assumption;
    const head = { field, name: refinement.name, detailed: refinement.detailed.name, coarse: refinement.coarse.name };
    if (options.refinements === false) return { ...head, status: "not run" };
    const answer = refinementOf(refinement, options);
    return { ...head, status: answer.status, ...answer.reason === undefined ? {} : { reason: answer.reason }, states: answer.states,
      ...answer.counterexample === undefined ? {} : { counterexample: answer.counterexample } };
  });
  const open = assumes.filter(item => item.status !== "held");
  if (report.status !== "held" || open.length === 0) return { ...report, assumes };
  return { ...report, status: "undetermined", assumes,
    reason: `held only if ${open.map(item => `${item.detailed} refines ${item.coarse}`).join(" and ")}, which ${open.map(item => item.status === "not run" ? "was not checked" : `the refinement check answered ${item.status}${item.reason === undefined ? "" : ` (${item.reason})`}`).join("; ")}` };
}

// An engine that reports a result without the refinement answer refuses a specification that holds a coarse machine in a field, and one that reads the states alone refuses laws of the events.
export function refuseUnread(specification: { readonly name: string; readonly assumes?: readonly Assumption[]; readonly events?: readonly EventLaw[] }, what: string): void {
  if ((specification.events?.length ?? 0) > 0) throw new SpecificationError(`Machine ${specification.name} declares laws of the events it records (${specification.events!.map(law => law.name).join(", ")}), which only checkMachine and simulateMachine read: hand ${what} the specification without them, { ...specification, events: [] }`);
  if (specification.assumes !== undefined && specification.assumes.length > 0) {
    throw new SpecificationError(`${what} does not check the refinement that ${specification.name} assumes (${specification.assumes.map(item => item.field).join(", ")}); use checkMachine, whose answer says what the result depends on`);
  }
}
