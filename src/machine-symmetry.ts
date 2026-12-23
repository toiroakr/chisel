// Interchangeable names (`specifyMachine`'s `symmetry`): the search keeps one state of each orbit, and the declaration is held to what it claims.
import { SpecificationError } from "./behavior.js";
import { EvaluationLimit } from "./exact.js";
import { deepEqual } from "./equal.js";
import { MachineLimitError, runMachine, runMachineOutcomes } from "./machine.js";
import type { Machine } from "./machine.js";
import { constantsOf, pathsRead } from "./rule.js";
import type { Rule } from "./rule.js";
import { checks, refusedBy } from "./world.js";
import type { Transition } from "./world.js";

// A set of names that may be exchanged for one another. `keys` are paths in the state to an object or record whose keys are renamed, `values` paths
// in the state to a string (or, through `[]`, an array of them) that is renamed, and `commands` paths in a command to a string that is renamed.
// A path is field names joined by `.`; `[]` steps into every element of an array and `{}` into every value of an object.
export interface Symmetry {
  readonly names: readonly string[];
  readonly keys?: readonly string[];
  readonly values?: readonly string[];
  readonly commands?: readonly string[];
}

export interface Permutation {
  readonly label: string;
  readonly state: <T>(state: T) => T;
  readonly command: <T>(command: T) => T;
}

export interface Symmetries {
  readonly declared: readonly Symmetry[];
  readonly names: readonly string[];
  readonly all: readonly Permutation[];
  // What a sample is held against: every permutation but the identity while they are few, else the ones that exchange two neighbours (which generate the rest).
  readonly tested: readonly Permutation[];
}

// Orbits are found by trying every permutation, so a set this large is refused instead of making every state cost this many keys.
export const PERMUTATION_LIMIT = 5040;
const EXHAUSTIVE_TESTS = 24;

const isPlain = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

const segmentsOf = (path: string): string[] => path.split(".");

// `value` with `change` applied where `segments` lead, copying only the objects and arrays on the way; a path that leads nowhere in this value leaves it as it is.
function mapAt(value: unknown, segments: readonly string[], change: (found: unknown) => unknown): unknown {
  const [head, ...rest] = segments;
  if (head === undefined) return change(value);
  if (head === "[]") return Array.isArray(value) ? value.map(item => mapAt(item, rest, change)) : value;
  if (head === "{}") return isPlain(value) ? Object.fromEntries(Object.entries(value).map(([key, item]) => [key, mapAt(item, rest, change)])) : value;
  if (!isPlain(value) || !Object.hasOwn(value, head)) return value;
  return { ...value, [head]: mapAt(value[head], rest, change) };
}

function leadsTo(value: unknown, segments: readonly string[], leaf: (found: unknown) => boolean = () => true): boolean {
  const [head, ...rest] = segments;
  if (head === undefined) return leaf(value);
  if (head === "[]") return Array.isArray(value) && value.some(item => leadsTo(item, rest, leaf));
  if (head === "{}") return isPlain(value) && Object.values(value).some(item => leadsTo(item, rest, leaf));
  return isPlain(value) && Object.hasOwn(value, head) && leadsTo(value[head], rest, leaf);
}

// The keys of an object, renamed and put in order, so two renamings that give the same object give the same key text.
const renamed = (found: unknown, to: ReadonlyMap<string, string>): unknown =>
  isPlain(found) ? Object.fromEntries(Object.entries(found).map(([key, item]) => [to.get(key) ?? key, item] as const).sort(([left], [right]) => left < right ? -1 : left > right ? 1 : 0)) : found;

function permutationsOf<T>(items: readonly T[]): T[][] {
  if (items.length <= 1) return [[...items]];
  return items.flatMap((item, index) => permutationsOf([...items.slice(0, index), ...items.slice(index + 1)]).map(rest => [item, ...rest]));
}

export function compileSymmetry(machine: string, declared: readonly Symmetry[], limit = PERMUTATION_LIMIT): Symmetries {
  const seen = new Set<string>();
  let total = 1;
  declared.forEach((symmetry, index) => {
    const where = `Machine ${machine} symmetry ${index + 1}`;
    if (!Array.isArray(symmetry.names) || symmetry.names.length < 2) throw new SpecificationError(`${where} needs at least two names to exchange`);
    if (new Set(symmetry.names).size !== symmetry.names.length) throw new SpecificationError(`${where} repeats a name`);
    for (const name of symmetry.names) {
      if (typeof name !== "string") throw new SpecificationError(`${where} names ${String(name)}, which is not a string`);
      if (seen.has(name)) throw new SpecificationError(`${where} names ${name}, which another symmetry exchanges too`);
      seen.add(name);
    }
    if ((symmetry.keys?.length ?? 0) + (symmetry.values?.length ?? 0) + (symmetry.commands?.length ?? 0) === 0) throw new SpecificationError(`${where} says nowhere that its names occur: give keys, values or commands`);
    for (const list of [symmetry.keys ?? [], symmetry.values ?? [], symmetry.commands ?? []]) {
      const repeated = list.find((path, at) => list.indexOf(path) !== at);
      if (repeated !== undefined) throw new SpecificationError(`${where} lists the path ${repeated} twice, which would rename its names there and back`);
      for (const path of list) {
        if (typeof path !== "string" || segmentsOf(path).some(segment => segment === "")) throw new SpecificationError(`${where} has the path ${JSON.stringify(path)}, which is not field names joined by "."`);
        const named = segmentsOf(path).find(segment => symmetry.names.includes(segment));
        if (named !== undefined) throw new SpecificationError(`${where} has the path ${path}, which steps through ${named}, a name it exchanges: reach every value with {} instead, since a path that names one item is renamed with it`);
      }
    }
    for (let count = symmetry.names.length; count > 1; count--) total *= count;
    if (total > limit) throw new SpecificationError(`${where} brings the permutations to ${total}, more than ${limit}`);
  });
  const groups = declared.map(symmetry => permutationsOf(symmetry.names).map(order => new Map(symmetry.names.map((name, at) => [name, order[at]!] as const))));
  const build = (choice: readonly (ReadonlyMap<string, string>)[]): Permutation => {
    const moved = choice.flatMap(map => [...map].filter(([from, to]) => from !== to).map(([from, to]) => `${from}→${to}`));
    const through = (select: (symmetry: Symmetry) => readonly string[] | undefined, change: (map: ReadonlyMap<string, string>) => (found: unknown) => unknown) =>
      <T>(value: T): T => declared.reduce<unknown>((current, symmetry, index) =>
        (select(symmetry) ?? []).reduce((inner, path) => mapAt(inner, segmentsOf(path), change(choice[index]!)), current), value) as T;
    const keys = through(symmetry => symmetry.keys, map => found => renamed(found, map));
    const values = through(symmetry => symmetry.values, map => found => typeof found === "string" ? map.get(found) ?? found : found);
    const commands = through(symmetry => symmetry.commands, map => found => typeof found === "string" ? map.get(found) ?? found : found);
    return { label: moved.length === 0 ? "the identity" : moved.join(" "), state: <T>(state: T) => values(keys(state)), command: commands };
  };
  const product = groups.reduce<(readonly (ReadonlyMap<string, string>)[])[]>((rows, group) => rows.flatMap(row => group.map(map => [...row, map])), [[]]);
  const all = product.map(build);
  const identity = declared.map(symmetry => new Map(symmetry.names.map(name => [name, name] as const)));
  const neighbours = declared.flatMap((symmetry, index) => symmetry.names.slice(1).map((name, at) =>
    build(identity.map((map, other) => other !== index ? map : new Map([...map].map(([from]) => [from, from === name ? symmetry.names[at]! : from === symmetry.names[at] ? name : from] as const))))));
  return { declared, names: declared.flatMap(symmetry => symmetry.names), all, tested: all.length - 1 <= EXHAUSTIVE_TESTS ? all.slice(1) : neighbours };
}

// Whether `path` of some sample is a place a name can be (a declaration that reaches nothing would exchange nothing and say nothing).
export function unreached(declared: readonly Symmetry[], states: readonly unknown[], commands: readonly unknown[], exhaustive: { readonly states: boolean; readonly commands: boolean }): string | undefined {
  for (const symmetry of declared) {
    const text = (found: unknown) => typeof found === "string";
    for (const [what, paths, samples, leaf] of [["state", symmetry.keys, states, isPlain], ["state", symmetry.values, states, text], ["command", symmetry.commands, commands, text]] as const) {
      // A sample cut off at its limit may leave out the case that holds the path, so only a whole domain can say it leads nowhere.
      for (const path of paths ?? []) if (samples.length > 0 && (what === "state" ? exhaustive.states : exhaustive.commands) && !samples.some(sample => leadsTo(sample, segmentsOf(path), leaf))) return `${what} path ${path} leads nowhere in the ${what}s it was tried on, or not to ${leaf === isPlain ? "an object" : "a string"}`;
    }
  }
  return undefined;
}

// What a state's key is: the least key among the states its permutations give, with that image (kept to tell two states with one text apart) and the state's own key.
export function canonicalOf<State>(symmetries: Symmetries, keyOf: (state: State) => { readonly key: string; readonly plain: boolean }, state: State): { readonly key: string; readonly plain: boolean; readonly image: State } {
  let best: { key: string; plain: boolean; image: State } | undefined;
  for (const permutation of symmetries.all) {
    const image = permutation.state(state);
    const identity = keyOf(image);
    if (best === undefined || identity.key < best.key) best = { ...identity, image };
  }
  return best!;
}

interface Law { readonly kind: string; readonly name: string; readonly holds: unknown }

const RULES = new Set(["compare", "relation", "all", "any", "and", "or", "not"]);

// The declared names a law reads: as a field it steps through or a value it compares with (a model expression is read as the text it is written to).
const mentioned = (symmetries: Symmetries, holds: unknown): string => {
  let read: readonly unknown[] = [];
  try {
    const rule = holds as Rule;
    read = typeof holds === "object" && holds !== null && RULES.has(rule.kind) ? [...pathsRead(rule).flat(), ...constantsOf([rule])] : [JSON.stringify(holds)];
  } catch { /* a law that cannot be read names nothing */ }
  const items = symmetries.names.filter(name => read.some(part => part === name || (typeof part === "string" && part.includes(JSON.stringify(name)))));
  return items.length === 0 ? "" : `; it names ${items.join(", ")}`;
};

const show = (value: unknown) => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` : item);

// A law (an invariant, a goal, the terminal states) that holds of a state and fails of its image, or the other way: it tells the names apart.
export function lawGap(symmetries: Symmetries, laws: readonly Law[], state: unknown, permutation: Permutation): string | undefined {
  const image = permutation.state(state);
  for (const law of laws) {
    let was: boolean, is: boolean;
    try { was = checks(law.holds, state); is = checks(law.holds, image); }
    catch (error) {
      if (error instanceof EvaluationLimit) continue;
      throw error;
    }
    if (was !== is) return `${law.kind[0]!.toUpperCase()}${law.kind.slice(1)} ${law.name} is not symmetric under ${permutation.label}: it ${was ? "holds" : "fails"} of ${show(state)} and ${is ? "holds" : "fails"} of its image ${show(image)}${mentioned(symmetries, law.holds)}`;
  }
  return undefined;
}

// What the update, the transitions and the preconditions answer for a state and for its image under each permutation, which must be the images of one another.
export function updateGap<State, Command>(symmetries: Symmetries, machine: Machine<State, Command>, laws: {
  readonly laws: readonly Law[];
  readonly transitions: readonly Transition[];
  readonly requires: Readonly<Record<string, unknown>>;
  readonly tagOf: (command: Command) => string | undefined;
  readonly limits: { readonly maxCommands: number; readonly maxOutcomes: number; readonly crashes: boolean };
  readonly faults?: boolean;
}, state: State, commands: readonly Command[]): string | undefined {
  try {
    const found = compared(symmetries, machine, laws, state, commands);
    return found === undefined ? undefined : found.startsWith(INCOMPLETE) ? found.slice(INCOMPLETE.length) : `The declared symmetry does not hold: ${found}`;
  } catch (error) {
    if (error instanceof EvaluationLimit) return `The declared symmetry could not be compared: ${error.message}`;
    throw error;
  }
}

// Marks a comparison a limit cut short, which says nothing against the declaration but leaves the check undetermined.
const INCOMPLETE = "\u0001";

function compared<State, Command>(symmetries: Symmetries, machine: Machine<State, Command>, laws: Parameters<typeof updateGap<State, Command>>[2], state: State, commands: readonly Command[]): string | undefined {
  const outcomes = (at: State, command: Command) => {
    if (laws.faults !== false) return runMachineOutcomes(machine, at, command, laws.limits);
    try { return [{ result: runMachine(machine, at, command, { maxCommands: laws.limits.maxCommands }) }]; }
    catch (error) { return [{ error }]; }
  };
  for (const permutation of symmetries.tested) {
    const parsed = machine.state.parse(permutation.state(state));
    if (!parsed.success) return `Symmetry ${permutation.label} takes ${show(state)} to ${show(permutation.state(state))}, which the state schema refuses: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`;
    for (const command of commands) {
      const movedCommand = permutation.command(command);
      const parsedCommand = machine.command.parse(movedCommand);
      if (!parsedCommand.success) return `Symmetry ${permutation.label} takes the command ${show(command)} to ${show(movedCommand)}, which the command schema refuses`;
      const plain = outcomes(state, command);
      const mirrored = outcomes(parsed.value, parsedCommand.value);
      const where = `Command ${show(command)} from ${show(state)} under ${permutation.label}`;
      if (plain.some(outcome => outcome.error instanceof MachineLimitError) || mirrored.some(outcome => outcome.error instanceof MachineLimitError)) {
        return `${INCOMPLETE}The declared symmetry could not be compared: ${where} reached maxCommands (${laws.limits.maxCommands}) or maxOutcomes (${laws.limits.maxOutcomes}) on one side`;
      }
      if (plain.length !== mirrored.length) return `${where}: the update has ${plain.length} outcomes for the state and ${mirrored.length} for its image`;
      for (const [at, outcome] of plain.entries()) {
        const other = mirrored[at]!;
        if ((outcome.result === undefined) !== (other.result === undefined)) return `${where}: the update ${outcome.result === undefined ? "fails" : "answers"} for the state and ${other.result === undefined ? "fails" : "answers"} for its image`;
        if (outcome.result === undefined) continue;
        if (!deepEqual(permutation.state(outcome.result.state), other.result!.state)) {
          return `${where}: the update answers ${show(outcome.result.state)}, whose image is ${show(permutation.state(outcome.result.state))}, but for the image of the state it answers ${show(other.result!.state)}`;
        }
        for (const step of outcome.result.steps) {
          // An invariant is held to every state a command passes through, so an intermediate state that tells the names apart counts too.
          const between = lawGap(symmetries, laws.laws, step.after, permutation);
          if (between !== undefined) return between;
          for (const transition of laws.transitions) {
            const was = refusedBy(transition, machine.name, step.before, step.after) !== undefined;
            const is = refusedBy(transition, machine.name, permutation.state(step.before), permutation.state(step.after)) !== undefined;
            if (was !== is) return `Transition ${transition.name} is not symmetric under ${permutation.label}: it ${was ? "refuses" : "allows"} the step ${show(step.before)} to ${show(step.after)} and ${is ? "refuses" : "allows"} its image${mentioned(symmetries, transition.holds)}`;
          }
        }
      }
      const tag = laws.tagOf(command), movedTag = laws.tagOf(parsedCommand.value);
      const precondition = tag === undefined ? undefined : laws.requires[tag];
      const mirroredPrecondition = movedTag === undefined ? undefined : laws.requires[movedTag];
      if (precondition !== undefined || mirroredPrecondition !== undefined) {
        // A command's image may be another command, with a precondition of its own, so each side is held to its own.
        let was = true, is = true;
        try {
          if (precondition !== undefined) was = checks(precondition, { state, command });
          if (mirroredPrecondition !== undefined) is = checks(mirroredPrecondition, { state: parsed.value, command: parsedCommand.value });
        } catch (error) {
          if (error instanceof EvaluationLimit) continue;
          throw error;
        }
        if (was !== is) return `The precondition of ${tag ?? "the command"} is not symmetric under ${permutation.label}: it ${was ? "holds" : "fails"} for ${show(command)} in ${show(state)} and ${is ? "holds" : "fails"} for their images${mentioned(symmetries, precondition ?? mirroredPrecondition)}`;
      }
    }
  }
  return undefined;
}
