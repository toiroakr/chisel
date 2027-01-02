import { allowSteps, STEP_LIMIT, stepLimitOf } from "./step-limit.js";
import { externalWrites, type ExternalWrite } from "./external.js";
import { domainOf } from "./domain.js";
import { commandConstants, valuesWritten } from "./machine-constants.js";
import { sampledStarts, withStarts } from "./initial.js";
import { nodeOf } from "./model.js";
import { EvaluationLimit } from "./exact.js";
import { deepEqual } from "./equal.js";
import { MachineFailure, MachineLimitError, isMachine, positiveLimit, withUpdate } from "./machine.js";
import type { MachineOutcome, Machine, MachineExecution, MachineStep } from "./machine.js";
import { selectedOutcomes } from "./machine-outcomes.js";
import { findLasso } from "./liveness.js";
import type { Edge } from "./liveness.js";
import { registerAt } from "./at-term.js";
import { rootTerm, selfTerm } from "./rule.js";
import type { TermOf } from "./rule.js";
import { array, isVariantsSchema, tagOf } from "./schema.js";
import type { AnySchema, Schema } from "./schema.js";
import { checks, copyOf, isRuleOnly, lawBody, lawNotes, notesOf, pairable, refusedBy } from "./world.js";
import type { Invariant, Law, LawNotes, Transition } from "./world.js";
import { SpecificationError } from "./behavior.js";
import { mutatedMachine, mutationsOf, sitesOf } from "./mutate.js";
import { declarationsOfReplacement } from "./mutation-site.js";
import { Nodes, collisionBound, fingerprint, stateKeys } from "./state-key.js";
import { installFastPaths } from "./machine-fast.js";
import { compiledSteps, lawOf } from "./machine-step.js";
import { simulateMachine } from "./simulate.js";
import { withAssumptions } from "./machine-refine.js";
import type { Assumption, AssumptionReport } from "./machine-refine.js";
import { sliceOf } from "./machine-slice.js";
import type { SliceReport } from "./machine-slice.js";
import { groupStarts } from "./machine-groups.js";
import { spaceTracker } from "./machine-space.js";
import type { StateSpaceReport } from "./machine-space.js";
import type { StartGroups } from "./machine-groups.js";
import { canonicalOf, compileSymmetry, lawGap, unreached, updateGap } from "./machine-symmetry.js";
import type { Symmetries, Symmetry } from "./machine-symmetry.js";
import type { Carrying } from "./carrying.js";

export type { Symmetry } from "./machine-symmetry.js";

installFastPaths();

export interface MachineSpecification<State, Command, Event = unknown> {
  readonly kind: "machine-specification";
  readonly name: string;
  readonly machine: Machine<State, Command, Event>;
  readonly invariants: readonly Invariant[];
  readonly transitions: readonly Transition[];
  // What holds of each step and the events it records (`events`).
  readonly events?: readonly EventLaw[];
  readonly reaches: readonly Reach[];
  // Where the machine may rest: a state that is not terminal and that no command changes is stuck (`checkMachine`).
  readonly terminal?: unknown;
  readonly liveness: readonly Temporal[];
  // The tags of the commands that must eventually run, with every effect succeeding, while they stay enabled (`checkMachine`'s weak fairness).
  readonly fair: readonly string[];
  // The tags of the commands that must run again and again if they are enabled again and again (strong fairness).
  readonly strongFair: readonly string[];
  readonly requires: Readonly<Record<string, unknown>>;
  // Conditions the author gave a name (`conditions`): a state diagram words an arrow by them, and says what each stands for in a table of definitions.
  readonly conditions: readonly NamedCondition[];
  readonly columns: readonly string[];
  readonly crashes: boolean;
  readonly interleavings?: { readonly copies: readonly Command[]; readonly starts?: readonly State[]; readonly maxCopies?: number; readonly faults?: boolean; readonly external?: readonly ExternalWrite<State>[] };
  // Names that may be exchanged for one another (`checkMachine` keeps one state of each orbit).
  readonly symmetry?: readonly Symmetry[];
  // State fields that hold a coarse machine's state in place of a detailed one's (`assumes`): `checkMachine` also checks the refinement and says what its result depends on.
  readonly assumes?: readonly Assumption[];
}

// A condition over a step: the state before, the command, the state after and the events recorded (none, for a command that records nothing or is refused).
export interface EventLaw extends LawNotes {
  readonly kind: "event";
  readonly name: string;
  readonly holds: unknown;
}
export type EventLaws<State, Command, Event> = {
  readonly [name: string]: (step: { readonly before: TermOf<State>; readonly command: TermOf<Command>; readonly after: TermOf<State>; readonly events: TermOf<readonly Event[]> }) => Law;
};

// A condition over a state and a command that the specification gives a name: the name is written once, here, and every diagram that words an arrow by it reads it back.
export interface NamedCondition {
  readonly name: string;
  readonly holds: unknown;
}

// The conditions of a specification by name, each over the state and the command (`{ "stock is missing": state => state.stocked.$eq(false) }`). A record keyed by the name rather than a free `named(name, condition)` function: the condition is typed against the machine it is written in, as `requires` is, and a name cannot be given twice.
export type Conditions<State, Command> = {
  readonly [name: string]: (state: TermOf<State>, command: TermOf<Command>) => unknown;
};

// A state the machine must be able to reach: a named predicate over the state, held by some reachable state.
export interface Reach extends LawNotes {
  readonly kind: "reach";
  readonly name: string;
  readonly holds: unknown;
}

// "Whenever the premise holds the conclusion holds then or later": a named pair of predicates over the state, checked on the settled states.
export interface LeadsTo {
  readonly kind: "leadsTo";
  readonly name: string;
  readonly premise: unknown;
  readonly conclusion: unknown;
}

// "Every settled state holds it": a violation is a finite run, so its counterexample has no loop.
export interface Always {
  readonly kind: "always";
  readonly name: string;
  readonly holds: unknown;
}

// "Every run from an initial state reaches a state that holds it."
export interface Eventually {
  readonly kind: "eventually";
  readonly name: string;
  readonly holds: unknown;
}

// "Every run from an initial state holds it again and again": a violation holds it only finitely often.
export interface InfinitelyOften {
  readonly kind: "infinitelyOften";
  readonly name: string;
  readonly holds: unknown;
}

// A temporal formula over the state predicates of a machine, read on the settled states.
export type Temporal = LeadsTo | Always | Eventually | InfinitelyOften;

export function always<T>(name: string, holds: (state: TermOf<T>) => unknown): Always {
  return { kind: "always", name, holds: lawBody(holds(selfTerm<T>())) };
}

export function eventually<T>(name: string, holds: (state: TermOf<T>) => unknown): Eventually {
  return { kind: "eventually", name, holds: lawBody(holds(selfTerm<T>())) };
}

export function infinitelyOften<T>(name: string, holds: (state: TermOf<T>) => unknown): InfinitelyOften {
  return { kind: "infinitelyOften", name, holds: lawBody(holds(selfTerm<T>())) };
}

export function leadsTo<T>(name: string, premise: (state: TermOf<T>) => unknown, conclusion: (state: TermOf<T>) => unknown): LeadsTo {
  return { kind: "leadsTo", name, premise: lawBody(premise(selfTerm<T>())), conclusion: lawBody(conclusion(selfTerm<T>())) };
}

export function reach<T>(name: string, condition: (state: TermOf<T>) => Law, notes?: LawNotes): Reach;
export function reach<T>(name: string, condition: (state: TermOf<T>) => unknown, notes?: LawNotes): Reach;
export function reach<T>(name: string, condition: (state: TermOf<T>) => unknown, notes?: LawNotes): Reach {
  const kept = lawNotes(name, notes);
  return { kind: "reach", name, holds: lawBody(condition(selfTerm<T>())), ...kept };
}

// The key every command carries as a literal: the tag that tells the commands apart.
type DiscriminantOf<Command> = { [Key in keyof Command]-?: Command[Key] extends string ? (string extends Command[Key] ? never : Key) : never }[keyof Command];
type CommandTags<Command> = Command[DiscriminantOf<Command>] & string;
type CommandCase<Command, Tag extends string, Key = DiscriminantOf<Command>> =
  Command extends unknown ? (Key extends keyof Command ? (Tag extends Command[Key] ? Command : never) : never) : never;

// A command's precondition: the states and commands in which it is meant to change the state.
export type Requires<State, Command> = {
  readonly [Tag in CommandTags<Command>]?: (state: TermOf<State>, command: TermOf<CommandCase<Command, Tag>>) => unknown;
};

export function specifyMachine<State, Command, Event = unknown>(machine: Machine<State, Command, Event>, properties: {
  readonly name?: string;
  readonly invariants?: readonly Invariant[];
  readonly transitions?: readonly Transition[];
  // Laws of what a command records, by name, each over one step: `{ "the lines balance": ({ events }) => events.$all(event => …) }`. Unlike a transition law, each is asked of every
  // step, one that leaves the state as it was or is refused included, so `after` need not differ from `before`.
  readonly events?: EventLaws<State, Command, Event>;
  // States some run must reach (`reach(name, state => …)`): `checkMachine` reports each as reached, with the shortest commands to it, or not.
  readonly reaches?: readonly Reach[];
  // The states the machine may end in (`state => state.phase.$eq("closed")`). With it, `checkMachine` reports as `broken`, with the shortest commands to it,
  // a reachable state that is not terminal and that no command changes.
  readonly terminal?: (state: TermOf<State>) => unknown;
  // `leadsTo(name, premise, conclusion)`: `checkMachine` reports as `broken`, with a lasso (the commands to a state where the premise holds and the conclusion
  // does not, then commands that repeat forever without the conclusion), a run that never reaches the conclusion once the premise has held.
  // `always`, `eventually` and `infinitelyOften` are the other temporal formulas, over one predicate each.
  readonly liveness?: readonly Temporal[];
  // The commands (by tag) a run may not put off forever while they could change the state with every effect succeeding.
  readonly fair?: readonly NoInfer<CommandTags<Command>>[];
  // The commands (by tag) a run may not put off forever while they could change the state again and again, even if they are disabled in between.
  readonly strongFair?: readonly NoInfer<CommandTags<Command>>[];
  readonly requires?: Requires<State, Command>;
  // Named conditions over a state and a command (`{ "stock is missing": state => state.stocked.$eq(false) }`). A state diagram words an arrow by them where they tell the arrows of one command apart, and lists what each stands for.
  readonly conditions?: Conditions<NoInfer<State>, NoInfer<Command>>;
  readonly columns?: readonly (keyof State & string)[];
  // Also explore the process dying before the first effect of a command and after each effect.
  readonly crashes?: boolean;
  // Also check copies of the machine running at once on one shared state (`checkInterleavings`),
  // one copy per command listed.
  readonly interleavings?: { readonly copies: readonly NoInfer<Command>[]; readonly starts?: readonly NoInfer<State>[]; readonly maxCopies?: number; readonly faults?: boolean; readonly external?: readonly ExternalWrite<NoInfer<State>>[] };
  // Interchangeable names, as `{ names: ["A", "B", "C"], keys: ["tables"], values: ["current"], commands: ["table"] }`: the keys of the object at the
  // state path `tables`, the string at the state path `current` and the string at the command path `table` are each one of the names, and exchanging
  // them (every permutation of `names`) gives a state, a command and an update that behave the same. `checkMachine` explores one state of each orbit
  // and checks the declaration: a law that tells the names apart is refused here, and an update that does is reported by the check as `undetermined`.
  readonly symmetry?: readonly Symmetry[];
  // `assumes("approval", abstraction)`: the state field `approval` holds the coarse machine of `abstraction` (`abstracts(name, detailed, coarse, { map })`) where the
  // detailed machine would be. `checkMachine` checks that the detailed machine refines the coarse one and reports it in `assumes`; a `held` it cannot back with a `held` refinement is `undetermined`.
  readonly assumes?: readonly Assumption[];
} = {}): MachineSpecification<State, Command, Event> {
  const events = Object.entries(properties.events ?? {}).map(([name, condition]): EventLaw => {
    if (machine.event === undefined) throw new SpecificationError(`Machine ${machine.name} declares no event, so law ${name} has none to read`);
    if (properties.symmetry !== undefined) throw new SpecificationError(`Machine ${machine.name} declares laws of its events, which are not checked with symmetry: a step stands for those of its whole orbit`);
    registerAt();
    const holds = lawBody((condition as (step: unknown) => unknown)(Object.fromEntries(["before", "command", "after", "events"].map(root => [root, rootTerm(root)]))));
    return { kind: "event", name, holds };
  });
  const names = [...properties.invariants ?? [], ...properties.transitions ?? [], ...events, ...properties.reaches ?? [], ...properties.liveness ?? []].map(item => item.name);
  const repeated = names.find((item, index) => names.indexOf(item) !== index);
  if (repeated !== undefined) throw new SpecificationError(`Machine ${machine.name} names property ${repeated} more than once`);
  for (const transition of properties.transitions ?? []) {
    if (transition.each) pairable(machine.name, machine.state as AnySchema, transition);
  }
  const commandSchema = machine.command as AnySchema;
  const tags = isVariantsSchema(commandSchema) ? commandSchema.variantTags : [];
  for (const [field, listed] of [["fair", properties.fair], ["strongFair", properties.strongFair]] as const) {
    if ((listed?.length ?? 0) > 0 && (properties.liveness?.length ?? 0) === 0) throw new SpecificationError(`Machine ${machine.name} declares ${field} without liveness to state it for`);
    for (const tag of listed ?? []) {
      if (isVariantsSchema(commandSchema) && !tags.includes(tag)) throw new SpecificationError(`Machine ${machine.name} declares no command ${tag}`);
    }
  }
  const conditions: NamedCondition[] = [];
  for (const [name, condition] of Object.entries(properties.conditions ?? {}) as [string, (state: unknown, command: unknown) => unknown][]) {
    if (name.trim() === "") throw new SpecificationError(`Machine ${machine.name} has a condition with no name`);
    // `not <name>` is how an arrow writes a condition that does not hold, so a name that starts so would read like the negation of another.
    if (/^not\s/i.test(name)) throw new SpecificationError(`Machine ${machine.name} names condition ${JSON.stringify(name)} starting with "not ", which an arrow writes for a condition that does not hold`);
    // A name is drawn on an arrow with its white space collapsed, so two names that differ only there would read alike, and a line break would end a `//` comment line of the diagram.
    if (name !== name.replace(/\s+/g, " ").trim()) throw new SpecificationError(`Machine ${machine.name} names condition ${JSON.stringify(name)} with a line break, a tab, a doubled space, or a space at either end`);
    registerAt();
    const holds = condition(rootTerm("state"), rootTerm("command"));
    if (!isRuleOnly(holds)) throw new SpecificationError(`Machine ${machine.name} condition ${name} must be a comparison, such as state.paid.$eq(true), or a combination of them`);
    conditions.push({ name, holds });
  }
  const requires: Record<string, unknown> = {};
  for (const [tag, precondition] of Object.entries(properties.requires ?? {}) as [string, (state: unknown, command: unknown) => unknown][]) {
    if (!tags.includes(tag)) throw new SpecificationError(`Machine ${machine.name} declares no command ${tag}`);
    registerAt();
    requires[tag] = lawBody(precondition(rootTerm("state"), rootTerm("command")));
  }
  const stateSchema = machine.state as AnySchema;
  const fields = isVariantsSchema(stateSchema) ? [stateSchema.discriminant] : Object.keys((stateSchema as { shape?: object }).shape ?? {});
  // A field of a sum state is one every case declares.
  const caseFields = isVariantsSchema(stateSchema) ? Object.values(stateSchema.variants as Record<string, { shape?: object }>).map(item => Object.keys(item.shape ?? {})) : [];
  const shared = caseFields.length === 0 ? [] : caseFields[0]!.filter(name => caseFields.every(other => other.includes(name)));
  for (const column of properties.columns ?? []) {
    if (!fields.includes(column)) throw new SpecificationError(`Machine ${machine.name} has no state field ${column} to use as a column`);
  }
  for (const assumption of properties.assumes ?? []) {
    if (!fields.includes(assumption.field) && !shared.includes(assumption.field)) throw new SpecificationError(`Machine ${machine.name} has no state field ${assumption.field} to hold ${assumption.refinement.coarse.name}`);
    // The field must be able to hold the coarse machine's states: each of its listed starts parses with the field's schema.
    const held = (stateSchema as { shape?: Record<string, AnySchema> }).shape?.[assumption.field];
    if (held !== undefined) for (const start of assumption.refinement.coarse.initial) {
      const parsed = held.parse(start);
      if (!parsed.success) throw new SpecificationError(`Machine ${machine.name} state field ${assumption.field} does not hold a state of ${assumption.refinement.coarse.name}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    }
  }
  if (properties.interleavings !== undefined) {
    if (properties.interleavings.copies.length === 0) throw new SpecificationError(`Machine ${machine.name} has no copy to run`);
    if (properties.interleavings.starts?.length === 0) throw new SpecificationError(`Machine ${machine.name} has no state to start from`);
    externalWrites(machine.state, properties.interleavings.external);
    properties.interleavings.starts?.forEach((start, index) => {
      const parsed = machine.state.parse(start);
      if (!parsed.success) throw new SpecificationError(`Start ${index}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    });
    properties.interleavings.copies.forEach((command, index) => {
      const parsed = machine.command.parse(command);
      if (!parsed.success) throw new SpecificationError(`Copy ${index}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    });
  }
  if (properties.symmetry !== undefined) {
    if ((properties.liveness?.length ?? 0) > 0) throw new SpecificationError(`Machine ${machine.name} declares liveness, which cannot be checked with symmetry: its graph needs every state, not one of each orbit`);
    if ((properties.columns?.length ?? 0) > 0) throw new SpecificationError(`Machine ${machine.name} declares columns, which cannot be tabulated with symmetry: a state stands for its whole orbit`);
    rejectAsymmetricLaws(machine, properties.symmetry, [
      ...(properties.invariants ?? []), ...(properties.reaches ?? []),
      ...properties.terminal === undefined ? [] : [{ kind: "Terminal states", name: "terminal", holds: lawBody(properties.terminal(selfTerm<State>())) }],
    ]);
  }
  return { kind: "machine-specification", name: properties.name ?? machine.name, machine,
    invariants: properties.invariants ?? [], transitions: properties.transitions ?? [], ...events.length === 0 ? {} : { events }, reaches: properties.reaches ?? [],
    liveness: properties.liveness ?? [], fair: [...new Set(properties.fair ?? [])], strongFair: [...new Set(properties.strongFair ?? [])],
    ...(properties.terminal === undefined ? {} : { terminal: lawBody(properties.terminal(selfTerm<State>())) }), requires, conditions, columns: properties.columns ?? [], crashes: properties.crashes ?? false,
    ...(properties.interleavings === undefined ? {} : { interleavings: properties.interleavings }),
    ...(properties.assumes === undefined || properties.assumes.length === 0 ? {} : { assumes: properties.assumes }),
    ...(properties.symmetry === undefined ? {} : { symmetry: properties.symmetry.map(item => ({ names: [...item.names], ...item.keys === undefined ? {} : { keys: [...item.keys] }, ...item.values === undefined ? {} : { values: [...item.values] }, ...item.commands === undefined ? {} : { commands: [...item.commands] } })) }) };
}

const SYMMETRY_SAMPLE = 64;

// Whether a sum is anywhere in the schema: a sample cut off at its limit may skip a case of one, but a schema with none shows every path in any sample.
function containsVariants(schema: unknown, seen = new Set<unknown>()): boolean {
  if (typeof schema !== "object" || schema === null || seen.has(schema)) return false;
  seen.add(schema);
  if (isVariantsSchema(schema as AnySchema)) return true;
  return Object.values(schema).some(inner => containsVariants(inner, seen));
}
const COMPILED = new WeakMap<readonly Symmetry[], Symmetries>();
const symmetriesOf = (specification: { readonly name: string; readonly symmetry?: readonly Symmetry[] }): Symmetries | undefined => {
  if (specification.symmetry === undefined) return undefined;
  let found = COMPILED.get(specification.symmetry);
  if (found === undefined) COMPILED.set(specification.symmetry, found = compileSymmetry(specification.name, specification.symmetry));
  return found;
};

// The laws are held against the states the machine starts from and a sample of the state schema's values and their images, so a law naming one name is refused where it is declared.
function rejectAsymmetricLaws<State, Command>(machine: Machine<State, Command>, declared: readonly Symmetry[],
  laws: readonly { readonly kind: string; readonly name: string; readonly holds: unknown }[]) {
  const symmetries = compileSymmetry(machine.name, declared);
  const stateDomain = domainOf(machine.state as AnySchema, SYMMETRY_SAMPLE, [], { signedZero: true });
  const commandDomain = domainOf(machine.command as AnySchema, SYMMETRY_SAMPLE, [], { signedZero: true });
  const states = [...machine.initial, ...stateDomain.values as State[]];
  const commands = commandDomain.values;
  const nowhere = unreached(declared, states, commands, { states: stateDomain.exhaustive || !containsVariants(machine.state), commands: commandDomain.exhaustive || !containsVariants(machine.command) });
  if (nowhere !== undefined) throw new SpecificationError(`Machine ${machine.name} symmetry: ${nowhere}`);
  for (const state of states) {
    for (const permutation of symmetries.tested) {
      const parsed = machine.state.parse(permutation.state(state));
      if (!parsed.success) throw new SpecificationError(`Machine ${machine.name} symmetry ${permutation.label} takes a state to one the state schema refuses: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
      const gap = lawGap(symmetries, laws, state, permutation);
      if (gap !== undefined) throw new SpecificationError(`Machine ${machine.name} declares a symmetry, but ${gap}`);
    }
  }
}

// Written with `@toiroakr/chisel/plain`: functions of values, which are run and never read.
export const isPlain = (specification: { readonly machine: { readonly update: unknown } }): boolean => nodeOf(specification.machine.update)?.kind === "native";
export function isMachineSpecification(value: unknown): value is MachineSpecification<unknown, unknown> {
  if (typeof value !== "object" || value === null) return false;
  const candidate = value as Partial<MachineSpecification<unknown, unknown>>;
  return candidate.kind === "machine-specification" && isMachine(candidate.machine) &&
    Array.isArray(candidate.invariants) && Array.isArray(candidate.transitions);
}

export interface MachineTrace<State, Command> extends LawNotes {
  readonly start: State;
  readonly commands: readonly Command[];
  readonly steps: readonly MachineStep<State, Command>[];
  readonly reason: string;
  // A lasso: the commands from this index on repeat forever.
  readonly loop?: number;
  // The index of the state (0 is `start`, n the state after steps[n - 1]) the lasso returns to: a command that emits others takes more than one step, so `loop` alone does not say it.
  readonly loopState?: number;
}

// "unknown" is a cell no command run reached, such as one cut off by a limit.
export type Occurrence = "always" | "sometimes" | "never" | "unknown";

// What each command does in the states that share the values of the columns.
export interface MachineMatrix<Command> {
  readonly columns: readonly string[];
  readonly rows: readonly {
    readonly state: Readonly<Record<string, unknown>>;
    readonly cells: readonly { readonly command: Command; readonly changes: Occurrence; readonly precondition?: Occurrence }[];
  }[];
}

export type MachineReport<State, Command> = Carrying<MachineReportFields<State, Command>, "broken", "counterexample">;
export interface MachineReportFields<State, Command> {
  readonly status: "held" | "broken" | "undetermined";
  readonly states: number;
  readonly transitions: number;
  readonly reason?: string;
  readonly counterexample?: MachineTrace<State, Command>;
  // Only with `counterexamples`, once the machine is broken: the runs found, in the order the search met them, `counterexample` first.
  readonly counterexamples?: readonly MachineTrace<State, Command>[];
  // Only with `faults: false`: no effect was failed and no process died in the search, so `held` says nothing of a run where one does.
  readonly faults?: false;
  // Only with `where`: how many steps (a command in a state reached) it left out of the search, so `held` says nothing of them.
  readonly leftOut?: number;
  readonly matrix?: MachineMatrix<Command>;
  // One entry per declared goal. `unreached` only after the search was exhaustive; a cut-off search, or a violation that ended it, leaves it `undetermined`.
  readonly reached?: readonly (LawNotes & { readonly name: string; readonly status: "reached" | "unreached" | "undetermined"; readonly trace?: MachineTrace<State, Command> })[];
  // Only with `mutate`: one entry per change tried (the original must be `held`, or it is empty and `reason` says why).
  readonly mutants?: readonly MutantReport<State, Command>[];
  // Mutants left untried past `maxMutants`.
  readonly mutantsOmitted?: number;
  // The entries of `accepted` that matched no gap of this run (the change no longer exists, or no longer goes unnoticed), so a stale entry is not kept.
  readonly acceptedNotUsed?: readonly string[];
  // Only with `fingerprint`: the search kept a 128-bit hash of each state instead of the state, so it is probabilistic. A state whose hash another
  // state shares is never explored, so `held` and `unreached` hold unless that happened, which has probability at most `collisionBound`
  // (n (n - 1) / 2^129 for the n states and transitions seen, if the hash spreads the states uniformly). A counterexample is never in doubt: it is a real run, if not a shortest one.
  readonly fingerprint?: { readonly bits: 128; readonly collisionBound: number };
  // Only when the starts fell into more than one group (they differ in a field no command changes): each group was searched on its own, and its states dropped
  // when it was done. `largest` is the most states one group reached, which is what the search held at once.
  readonly groups?: { readonly count: number; readonly largest: number };
  // Only with `symmetry`: the states are one of each orbit (`states` counts orbits), found by trying this many permutations of the declared names on each state.
  // The declaration was held to a sample of the states, not proved: `held` holds on the condition that it is true of the machine.
  readonly symmetry?: { readonly permutations: number };
  // Only with `sampleStarts` where the starts were too many to list: the starts drawn (distinct, of `candidates` before `where`) and the seed that draws them again.
  // Each was searched exhaustively on its own, so a `broken` is a real counterexample and anything else is `undetermined`: the other starts were not searched.
  readonly sample?: { readonly starts: number; readonly candidates: string; readonly seed: number };
  // Only with `stateSpace`: how many values each field took in the states reached, how many times it multiplies them, which fields nothing reads, and a line of advice for each field that can be left out.
  readonly stateSpace?: StateSpaceReport;
  // Only with `slice`: the fields the states were told apart by (`kept`) and the ones left out of the key because no checked law can depend on them (`dropped`);
  // where the code could not be read to prove that, every field is kept and `reason` says why. `states` counts the sliced states.
  readonly slice?: SliceReport;
  // Only for a specification that declares `assumes`: for each, whether the detailed machine refines the coarse one and what the check answered. The result above
  // depends on it: with anything but `held` here a search that held is `undetermined`, and `broken` is a run of the machine as written, which the detailed machine may not realise.
  readonly assumes?: readonly AssumptionReport[];
}

// A change to the machine's update and what checking it says (`checkMachine` with `mutate`).
export interface MutantReport<State, Command> {
  readonly description: string;
  // killed: a property fails (`broken`); equivalent: the mutant reaches the same states by the same transitions as the original, so no gap;
  // gap: it differs and every property still holds; undetermined: a limit cut the search, never a gap.
  readonly status: "killed" | "equivalent" | "gap" | "undetermined";
  readonly reason?: string;
  // A gap the caller accepted (`accepted`): the reason it wrote. The status stays `gap`, since the change still goes unnoticed; only the caller's count of failures leaves it out.
  readonly accepted?: string;
  // Killed: the commands that break a property; gap: the shortest commands after which the mutant does something the original does not.
  readonly counterexample?: MachineTrace<State, Command>;
  // The random runs tried on an undetermined mutant, none of which broke a property: "not killed in N runs", which says nothing of a gap.
  readonly runs?: number;
}

// The description, authority and limits of a declared law, as its report carries them.
export const notesOfLaw = notesOf;

export function violation<State, Command>(specification: MachineSpecification<State, Command>, steps: readonly MachineStep<State, Command>[]): string | undefined {
  return violationOf(specification, steps)?.reason;
}

// A failed effect or a crash can stop a permitted command before its first write.
export function preconditionFailure(condition: unknown, state: unknown, command: unknown, after: unknown, stopped: boolean) {
  const held = checks(condition, { state, command });
  const changed = !deepEqual(state, after);
  if (!held && changed) return "forbidden";
  if (held && !changed && !stopped) return "required";
  return undefined;
}

// What `violation` says, with the invariant or transition broken, so a report can name what it protects.
export function violationOf<State, Command>(specification: MachineSpecification<State, Command>, steps: readonly MachineStep<State, Command>[]): { readonly reason: string; readonly law?: Invariant | Transition | EventLaw } | undefined {
  const first = violationsOf(specification, steps, false)[0];
  return first === undefined ? undefined : first.law === undefined ? { reason: first.reason } : { reason: first.reason, law: first.law };
}

// A law a step breaks: `broke` names the law, and `at` is what of the step broke it (the state after it for an invariant, the step for the others).
interface Violation {
  readonly reason: string;
  readonly law?: Invariant | Transition | EventLaw;
  readonly broke: string;
  readonly at: readonly unknown[];
}

// How many states, written with their fields in an order of their own, a search remembers beside the states themselves.
const WRITTEN_LIMIT = 1_000_000;

const NO_VIOLATION: readonly Violation[] = [];

// The laws the steps break, in the order `violationOf` reads them: the first only, or every one. The invariants of `judged`, the state a search is expanding, were read when it was found
// (or as a start), so a command that leaves it as it is, as most commands of a wide schema do, does not read them again.
function violationsOf<State, Command>(specification: MachineSpecification<State, Command>, steps: readonly MachineStep<State, Command>[], every: boolean, limited?: (reason: string) => void, judged?: { readonly state: State }, asks: (condition: unknown, state: unknown) => boolean = checks): readonly Violation[] {
  let found: Violation[] | undefined;
  const unread = Symbol("unread law");
  const read = <T>(law: () => T): T | typeof unread => {
    try { return law(); }
    catch (error) {
      if (!every || limited === undefined || !(error instanceof EvaluationLimit)) throw error;
      limited(error.message);
      return unread;
    }
  };
  for (const step of steps) {
      const failed = step.performed?.find(item => item.outcome === "failed");
      const stopped = failed !== undefined || step.died !== undefined;
      const tag = tagOf(specification.machine.command as never, step.command);
      const cause = failed !== undefined ? `${failed.name} failed` : step.died === undefined ? undefined
        : `${tag ?? (typeof step.command === "string" ? step.command : "the command")} died ${step.died.after === 0 ? "before its first effect" : `after effect ${step.died.after} (${step.performed![step.died.after - 1]!.name})`}`;
      const after = (reason: string) => cause === undefined ? reason : `${reason} after ${cause}`;
      if (judged === undefined || !deepEqual(step.after, judged.state)) for (const invariant of specification.invariants) {
        const held = read(() => asks(invariant.holds, step.after));
        if (held === unread || held) continue;
        (found ??= []).push({ reason: after(`Invariant ${invariant.name} failed`), law: invariant, broke: `invariant ${invariant.name}`, at: [step.after] });
        if (!every) return found;
      }
      for (const transition of specification.transitions) {
        const reason = read(() => refusedBy(transition, specification.name, step.before, step.after));
        if (reason === unread || reason === undefined) continue;
        (found ??= []).push({ reason: after(reason), law: transition, broke: `transition ${transition.name}`, at: [step.before, step.after] });
        if (!every) return found;
      }
      for (const law of specification.events ?? []) {
        const recorded = step.events ?? [];
        // A law that rebuilds the state may come to one its schema refuses: the events do not say what the command did, and the run is the counterexample.
        let stopped = "";
        const held = read(() => {
          try { return checks(law.holds, { before: step.before, command: step.command, after: step.after, events: recorded }); }
          catch (error) {
            if (error instanceof EvaluationLimit) throw error;
            stopped = `: ${error instanceof Error ? error.message : String(error)}`;
            return false;
          }
        });
        if (held === unread || held) continue;
        (found ??= []).push({ reason: after(`Event law ${law.name} failed at ${tag ?? "a command"}, which recorded ${recorded.length === 0 ? "nothing" : startText(recorded)}${stopped}`), law, broke: `event ${law.name}`, at: [step.before, step.command, step.after] });
        if (!every) return found;
      }
      const precondition = tag === undefined ? undefined : specification.requires[tag];
      if (precondition !== undefined) {
        const failure = read(() => preconditionFailure(precondition, step.before, step.command, step.after, stopped));
        if (failure === unread) continue;
        if (failure === "forbidden") (found ??= []).push({ reason: after(`${tag} changed the state although its precondition was false`), broke: `requires ${tag} forbidden`, at: [step.before, step.command, step.after] });
        if (failure === "required") (found ??= []).push({ reason: `${tag} left the state unchanged although its precondition held`, broke: `requires ${tag} required`, at: [step.before, step.command] });
        if (failure !== undefined && !every) return found!;
      }
  }
  return found ?? NO_VIOLATION;
}

// A step the search may take: a state reached, and a command.
export interface SearchedStep<State, Command> {
  readonly state: State;
  readonly command: Command;
}

// `State` and `Command` default to `any` so that the options of one machine pass through the search, which reads `where` as a function of any step.
interface MachineCheckOptions<State = any, Command = any> {
  readonly maxStates?: number;
  readonly maxDepth?: number;
  readonly maxCommands?: number;
  readonly maxOutcomes?: number;
  readonly domainLimit?: number;
  // Also change the machine's guards one at a time (a comparison flipped, a constant moved by one, a guard deleted) and say, for each change,
  // whether a property fails (killed), the machine is unchanged (equivalent), or every property still holds (gap). Off by default.
  readonly mutate?: boolean;
  readonly maxMutants?: number;
  // Gaps found by `mutate` that are fine as they are, by the change's description (`MutantReport.description`) and the reason, which must not be empty. An accepted gap is
  // still reported as `gap`, with `accepted` set; one that is not a gap in this run is listed in `MachineReport.acceptedNotUsed`.
  readonly accepted?: Readonly<Record<string, string>>;
  // Changes written by hand: each is named, and says what replaces each place the machine named with `mutationSite`. A mutant is expected to be killed
  // (a property fails): `gap` means every property still holds, `equivalent` that the replacement changes nothing reachable, so the mutant was written
  // wrong. They are tried without `mutate`, ahead of its changes when both are given, and `maxMutants` does not limit them.
  readonly mutants?: Readonly<Record<string, Readonly<Record<string, unknown>>>>;
  // Stop, answering `undetermined` with the number of states reached, once the heap in use passes this many bytes (`process.memoryUsage().heapUsed`,
  // read every 256 states expanded; it counts garbage not yet collected, so a run may stop a little early, never late by more than that).
  readonly maxMemory?: number;
  // Keep a 128-bit hash of each state instead of the state's key, as TLC does: a state then costs its hash and its queue entry only, and the answer is
  // probabilistic (`MachineReport.fingerprint`). Not with liveness, whose graph needs the states themselves.
  readonly fingerprint?: boolean;
  // Where the starts of `initialFrom` are too many to list (past `domainLimit`), draw this many of them (the draw `simulateMachine` makes, from `seed`,
  // default 1) and search each exhaustively, each with its own `maxStates`. A violation from any of them is `broken`; otherwise the answer is `undetermined`,
  // never `held`, and `MachineReport.sample` and the reason say what was covered. No effect where the starts fit within `domainLimit`.
  readonly sampleStarts?: number;
  readonly seed?: number;
  // Also break the states reached down by field (`MachineReport.stateSpace`). Searches the starts in one queue (no start groups), and says nothing for a machine with
  // symmetry or states that are not records. Off by default, and without it no answer, counterexample or count changes; with it a broken search of grouped starts can count fewer states and transitions than the grouped search, since it ends at the first violation of one queue.
  readonly stateSpace?: boolean;
  // Know a state by the fields the checked laws can come to depend on only (`MachineReport.slice`): an invariant, a goal or a transition reads a field, or the update
  // of a field read does (guards and command choices count as reads). Proved from terms the code can read; an unreadable update or law, or a machine with
  // requires, terminal, liveness, columns, symmetry or interleavings, keeps every field and the report says why. A counterexample is a run of the full machine.
  // Searches the starts in one queue (no start groups). Off by default, and without it nothing changes.
  readonly slice?: boolean;
  // With `assumes`, check the refinements (default true); `false` leaves them out and the report says `not run`, so a search that held is `undetermined`.
  readonly refinements?: boolean;
  // With `false`, each command is run only with every effect succeeding and the process alive, as `replayMachine` does with it, and the report says `faults: false`. Default true.
  readonly faults?: boolean;
  // Go on after a violation, through the state that broke a law, and list in `MachineReport.counterexamples` the shortest run that breaks `each law` (an invariant, a transition
  // law, either half of a precondition, the terminal states, a liveness formula, a command the machine fails on), or the shortest run to `each state` that breaks one (each step,
  // for a law over a step). Searches the starts in one queue (no start groups). Default `first`: the search ends at the first violation.
  readonly counterexamples?: "first" | "each law" | "each state";
  // With `counterexamples`, how many to list before the search stops (default 100).
  readonly maxCounterexamples?: number;
  // The steps to search: one it answers false for is left out, and so is every state only such steps lead to, as `replayMachine` reads its `where`. The laws are then held
  // over the steps left in (`MachineReport.leftOut` counts the others), a stuck state is one no command left in changes, and an unfound goal is `undetermined` if any steps were left out.
  // Searches the starts in one queue (no start groups). Not with `mutate`, `mutants`, `slice` or a declared symmetry.
  readonly where?: (step: SearchedStep<State, Command>) => boolean;
}

const collects = (options: MachineCheckOptions) => options.counterexamples !== undefined && options.counterexamples !== "first";

function validateFaults(options: Pick<MachineCheckOptions, "faults">): void {
  if (options.faults !== undefined && typeof options.faults !== "boolean") throw new SpecificationError("faults must be a boolean");
}

// Breadth-first search gives the shortest command sequence to a failure.
export function checkMachine<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions<NoInfer<State>, NoInfer<Command>> = {}): MachineReport<State, Command> {
  validateFaults(options);
  if (options.where !== undefined) {
    if (typeof options.where !== "function") throw new SpecificationError("where must be a function of a step ({ state, command }) that answers a boolean");
    const other = options.mutate ? "mutate" : options.mutants !== undefined ? "mutants" : options.accepted !== undefined ? "accepted" : options.slice ? "slice" : undefined;
    if (other !== undefined) throw new SpecificationError(`where is not used with ${other}, which ${other === "slice" ? "knows a state by some of its fields only" : "judges a change over every step"}`);
    if (specification.symmetry !== undefined) throw new SpecificationError(`where is not used with the symmetry ${specification.name} declares, which a choice of steps need not keep`);
  }
  if (options.counterexamples !== undefined && !["first", "each law", "each state"].includes(options.counterexamples)) throw new SpecificationError(`counterexamples must be "first", "each law" or "each state", but was ${JSON.stringify(options.counterexamples)}`);
  if (options.maxCounterexamples !== undefined && !collects(options)) throw new SpecificationError(`maxCounterexamples is read with counterexamples: "each law" or "each state"`);
  if (options.accepted !== undefined) {
    const { accepted, ...rest } = options;
    for (const [change, reason] of Object.entries(accepted)) if (reason.trim() === "") throw new SpecificationError(`Accepted change ${change} needs a reason`);
    const report = checkMachine(specification, rest);
    const used = new Set<string>();
    const mutants = report.mutants?.map(item => {
      if (item.status !== "gap" || !Object.hasOwn(accepted, item.description)) return item;
      used.add(item.description);
      return { ...item, accepted: accepted[item.description]! };
    });
    // Nothing is said of an entry where the changes were not all tried (a broken machine tries none, `maxMutants` cuts the rest off): it may be a gap that was not reached.
    // Nor where the original did not hold, or a mutant could not be judged: an `undetermined` one may be the gap the entry names.
    const complete = report.status === "held" && report.mutantsOmitted === undefined && !(report.mutants ?? []).some(item => item.status === "undetermined");
    const unused = complete ? Object.keys(accepted).filter(change => !used.has(change)) : [];
    return { ...report, ...mutants === undefined ? {} : { mutants }, ...unused.length === 0 ? {} : { acceptedNotUsed: unused } };
  }
  if (options.mutants !== undefined) {
    const { mutants, ...rest } = options;
    const sites = checkedSites(specification, mutants);
    return withCustomMutants(specification, checkMachine(specification, rest), rest, mutants, sites);
  }
  return finished(specification, options, search(specification, options));
}

// What every search adds to its report once it is done.
function finished<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions, found: MachineReport<State, Command>): MachineReport<State, Command> {
  const orbits = symmetriesOf(specification);
  const symmetric = orbits === undefined ? found : { ...found, symmetry: { permutations: orbits.all.length } };
  const report = options.faults === false ? { ...symmetric, faults: false as const } : symmetric;
  // Counted over every state a transition led to, those skipped as seen included, since a skipped one may be a collision.
  return withAssumptions(specification, options, options.fingerprint ? { ...report, fingerprint: { bits: 128, collisionBound: collisionBound(report.states + report.transitions) } } : report);
}

function search<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions): MachineReport<State, Command> {
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed && options.sampleStarts !== undefined) return searchSample(specification, options, listed.candidates);
  if ("reason" in listed) return { status: "undetermined", states: 0, transitions: 0, reason: listed.reason, ...specification.reaches.length === 0 ? {} : { reached: specification.reaches.map(goal => ({ name: goal.name, ...notesOfLaw(goal), status: "undetermined" as const })) } };
  const declared = specification.machine;
  specification = listed.specification;
  if (options.mutate && isPlain(specification)) throw new SpecificationError(`Machine ${specification.name} is written as a function of values, which is run and never read, so there is nothing in it to mutate`);
  if (options.mutate) {
    const { mutate: _mutate, maxMutants, ...rest } = options;
    return withMutants(specification, checkMachine(specification, rest), rest, positiveLimit(maxMutants, 100, "maxMutants"));
  }
  const grouped = groupStarts(specification.machine);
  if (grouped === undefined || options.stateSpace || options.slice || collects(options) || options.where !== undefined || specification.symmetry !== undefined || specification.liveness.length > 0 || specification.columns.length > 0) return explore(specification, options, [], declared);
  // Only the summary of each group is kept; the report of the groups the answer needs is searched again, so a million groups hold a million small records, not a million reports.
  const parts: Part<State, Command>[] = [];
  for (let index = 0; index < grouped.groups.length; index++) {
    const report = exploreGroup(specification, grouped, index, options);
    if (report === undefined) return explore(specification, options);
    parts.push({ summary: summaryOf(specification, report), report: searchedAgain(() => exploreGroup(specification, grouped, index, options)) });
  }
  return mergedParts(specification, parts, options) ?? explore(specification, options);
}

// The starts drawn, each searched on its own as a machine with that one start; the first violation (in the order drawn) is the answer, and with none the answer is
// `undetermined` however every start ended, since the starts not drawn were not searched.
function searchSample<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions, candidates: string): MachineReport<State, Command> {
  const count = positiveLimit(options.sampleStarts, 1, "sampleStarts");
  const seed = options.seed ?? 1;
  if (!Number.isInteger(seed) || seed < 0 || seed > 0xffffffff) throw new SpecificationError(`seed must be an integer from 0 to 4294967295, but was ${seed}`);
  if (options.mutate) throw new SpecificationError("sampleStarts is not used with mutate, which needs every start searched");
  if (options.stateSpace) throw new SpecificationError("stateSpace is not used with sampleStarts, whose states are a sample of the starts and not the space");
  const { sampleStarts: _count, seed: _seed, ...rest } = options;
  const { initialFrom: _from, ...machine } = specification.machine;
  const starts = sampledStarts(specification.machine, count, seed);
  const sample = { starts: starts.length, candidates, seed };
  // A shared BFS queue finds shortest witnesses across sampled starts and applies one global cap.
  if (collects(options)) {
    const report = search({ ...specification, machine: { ...machine, initial: starts } }, rest);
    const reason = `${report.reason ?? report.status}; ${starts.length} sampled starts of ${candidates} candidates (seed ${seed}); other starts were not searched`;
    const reached = report.reached?.map(goal => goal.status === "reached" ? goal : { ...goal, status: "undetermined" as const });
    const goals = reached === undefined ? {} : { reached };
    return report.status === "broken" ? { ...report, ...goals, sample, reason } : { ...report, ...goals, status: "undetermined", sample, reason };
  }
  let states = 0, transitions = 0, leftOut = 0;
  const left = () => options.where === undefined ? {} : { leftOut };
  const cut: string[] = [];
  const goals = specification.reaches.map(() => undefined as MachineTrace<State, Command> | undefined);
  let slice: SliceReport | undefined;
  const reached = () => specification.reaches.length === 0 ? {} : { reached: specification.reaches.map((goal, at) => ({ name: goal.name, ...notesOfLaw(goal),
    ...goals[at] === undefined ? { status: "undetermined" as const } : { status: "reached" as const, trace: goals[at] } })) };
  for (const [index, start] of starts.entries()) {
    const report = search({ ...specification, machine: { ...machine, initial: [start] } }, rest);
    states += report.states;
    transitions += report.transitions;
    leftOut += report.leftOut ?? 0;
    slice ??= report.slice;
    report.reached?.forEach((goal, at) => { if (goal.trace !== undefined) goals[at] ??= goal.trace; });
    if (report.status === "broken") return { ...report, states, transitions, ...left(), ...reached(), sample, reason: `${report.reason ?? report.counterexample?.reason ?? "broken"}; found from start ${index + 1} of ${starts.length} sampled (seed ${seed})` };
    if (report.status === "undetermined") cut.push(`start ${index + 1} ${startText(start)} is cut off: ${report.reason ?? "undetermined"}`);
  }
  return { status: "undetermined", states, transitions, ...left(), ...reached(), sample, ...slice === undefined ? {} : { slice },
    reason: `${starts.length} sampled starts of ${candidates} candidates (seed ${seed}), ${cut.length === 0 ? "each searched exhaustively" : `${cut.length} of them cut off before the search ended`}, ${states} states in all, no violation; the other starts were not searched, so this is not held${cut.length === 0 ? "" : `; ${cut.join("; ")}`}` };
}

function startText(start: unknown): string {
  const text = JSON.stringify(start, (_key, value) => typeof value === "bigint" ? `${value}n` : value) ?? "undefined";
  return text.length > 200 ? `${text.slice(0, 200)}…` : text;
}

// What a search of `specification` as given finds, the starts in one queue.
function explore<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions, held: readonly string[] = [], declared: Machine<State, Command> = specification.machine): MachineReport<State, Command> {
  // The starts were listed from `initialFrom`, which listing drops; what it reads still reads the fields.
  const space = options.stateSpace ? spaceTracker({ ...specification, machine: { ...specification.machine, ...declared.initialFrom === undefined ? {} : { initialFrom: declared.initialFrom } } }) : undefined;
  const slicing = options.slice ? sliceOf(specification) : undefined;
  const sliced = slicing === undefined || "off" in slicing ? undefined : slicing;
  const left = options.where === undefined ? undefined : { out: 0 };
  const searched = exploreQueue(specification, options, held, space?.add, sliced?.project, left);
  const report = left === undefined ? searched : { ...searched, leftOut: left.out };
  const found = space?.report(report.status === "held");
  const withSpace = found === undefined ? report : { ...report, stateSpace: found };
  if (slicing === undefined) return withSpace;
  const names = Object.keys((specification.machine.state as { shape?: object }).shape ?? {});
  return { ...withSpace, slice: "off" in slicing ? { kept: names, dropped: [], reason: slicing.off } : { kept: slicing.kept, dropped: slicing.dropped } };
}

function exploreQueue<State, Command>(specification: MachineSpecification<State, Command>, options: MachineCheckOptions, held: readonly string[], counted?: (state: State) => void, project?: (state: unknown) => unknown,
  left?: { out: number }): MachineReport<State, Command> {
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxDepth = options.maxDepth === undefined ? Infinity : positiveLimit(options.maxDepth, 0, "maxDepth");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const liveness = specification.liveness.length > 0;
  const faults = options.faults !== false;
  const limits = { maxCommands, maxOutcomes, crashes: specification.crashes };
  const collecting = collects(options);
  const maxCounterexamples = positiveLimit(options.maxCounterexamples, 100, "maxCounterexamples");
  const maxMemory = options.maxMemory === undefined ? undefined : positiveLimit(options.maxMemory, 1, "maxMemory");
  const heapUsed = () => (globalThis as { process?: { memoryUsage?: () => { heapUsed: number } } }).process?.memoryUsage?.().heapUsed;
  if (maxMemory !== undefined && heapUsed() === undefined) throw new SpecificationError("maxMemory needs process.memoryUsage, which this runtime does not have");
  if (options.fingerprint && specification.liveness.length > 0) throw new SpecificationError(`Machine ${specification.name} declares liveness, which cannot be checked with fingerprint: its graph needs the states themselves`);
  const plain = domainOf(specification.machine.command as AnySchema, domainLimit, [], { signedZero: true });
  // The values the laws and the update name matter only where the commands could not all be listed; adding them to a domain that was exhaustive could only push it past the limit.
  const commands = plain.exhaustive ? plain : domainOf(specification.machine.command as AnySchema, domainLimit,
    [...commandConstants([...specification.invariants.map(item => item.holds), ...specification.transitions.map(item => item.holds), ...(specification.events ?? []).map(item => item.holds),
      ...Object.values(specification.requires), ...specification.reaches.map(goal => goal.holds)], specification.machine.initial, Math.floor(domainLimit / 8)),
      // What the update itself turns on, an amount or an id: a rule that changes at 1,000,000 is met only by a command near it.
      ...valuesWritten(specification)], { signedZero: true });
  const commandList = commands.values as Command[];
  // A state is kept as its key and the way back to it (parent, command, and which of the command's outcomes), not its history: a state of plain data
  // is only a key in `exactSeen` (its index); any other is kept whole in `looseSeen` to tell two with one JSON text apart by `deepEqual`, as before.
  const exactSeen = new Map<string, number>();
  const looseSeen = new Map<string, { state: State; index: number }[]>();
  let stateCount = 0;
  // A state of plain data waits in the queue as its key, which reads back to it, and a state of any other kind as its object, dropped once it is
  // expanded; liveness reads every state again, so it keeps the objects.
  const queue = new Nodes<State>();
  const starts = new Map<number, State>();
  const startOf = (index: number) => starts.get(queue.root(index))!;
  const keys = stateKeys();
  const symmetries = symmetriesOf(specification);
  // With a symmetry a state is known by its orbit: the key of the least image, and that image where the state is not plain data. The queue still holds the state itself.
  const keyOf = (state: State): { readonly key: string; readonly plain: boolean; readonly image?: State } => project !== undefined ? (projected => ({ ...keys.of(projected), image: projected as State }))(project(state)) : symmetries === undefined ? keys.of(state) : canonicalOf(symmetries, keys.of, state);
  const indexOf = (state: State, { key, plain, image = state } = keyOf(state)) => {
    if (options.fingerprint) return exactSeen.get(fingerprint(key));
    return plain ? exactSeen.get(key) : looseSeen.get(key)?.find(other => deepEqual(other.state, image))?.index;
  };
  const contains = (state: State) => indexOf(state) !== undefined;
  // Called just before the state is pushed on the queue, so its index is the queue's length.
  const remember = (state: State, { key, plain, image = state } = keyOf(state)) => {
    if (options.fingerprint) exactSeen.set(fingerprint(key), queue.length);
    else if (plain) exactSeen.set(key, queue.length);
    else looseSeen.set(key, [...looseSeen.get(key) ?? [], { state: image, index: queue.length }]);
    counted?.(state);
    stateCount++;
  };
  // What `queue.push` keeps of a state: its key where that reads back to it, else the object.
  const kept = (state: State, identity = keyOf(state)) => {
    const { key, plain } = symmetries === undefined ? identity : keys.of(state);
    return plain && !liveness && project === undefined ? { stored: undefined, key } : { stored: state, key: undefined };
  };
  const stateAt = (index: number) => { const key = queue.key(index); return (key === undefined ? queue.state(index) : keys.decode(key)) as State; };
  // The commands and steps from the start to a state, rebuilt by running the commands again from the start: the machine answers the same
  // outcome every time it is given the same state, command and effect tape, and `outcome` names which one.
  const pathTo = (index: number) => {
    const chain: number[] = [];
    for (let current = index, parent = queue.parent(current); parent !== undefined; current = parent, parent = queue.parent(current)) chain.unshift(current);
    const steps: MachineStep<State, Command>[] = [];
    let state: State = startOf(index);
    for (const link of chain) {
      const outcome = selectedOutcomes(specification.machine, state, commandList[queue.command(link)]!, limits, faults)[queue.outcome(link)]!;
      steps.push(...outcome.result!.steps);
      state = outcome.result!.state;
    }
    return { commands: chain.map(link => commandList[queue.command(link)]!), steps };
  };
  const trace = (index: number, command: Command, steps: readonly MachineStep<State, Command>[]) => {
    const path = pathTo(index);
    return { commands: [...path.commands, command], steps: [...path.steps, ...steps] };
  };
  let incomplete: string | undefined;
  const knownAt = (rule: unknown, node: number): boolean | undefined => {
    try { return checks(rule, stateAt(node)); }
    catch (error) {
      if (!(error instanceof EvaluationLimit)) throw error;
      incomplete ??= error.message;
      return undefined;
    }
  };
  // With `counterexamples`: the runs found, and what each was found for (a law, or a law and what broke it), so the same is not listed twice.
  const collected: MachineTrace<State, Command>[] = [];
  const told = new Map<string, (readonly unknown[])[]>();
  // Set once a run was found that the list had no room for.
  let over = false;
  const collect = (broke: string, at: readonly unknown[], found: () => MachineTrace<State, Command>) => {
    const key = options.counterexamples === "each law" ? broke : `${broke} ${at.map(startText).join(" ")}`;
    const others = told.get(key) ?? [];
    if (others.length > 0 && (options.counterexamples === "each law" || others.some(other => deepEqual(other, at)))) return;
    if (collected.length === maxCounterexamples) { over = true; return; }
    told.set(key, [...others, at]);
    collected.push(found());
  };
  // An invariant or a goal that works out values, read once into a program (`lawOf`): it is asked of every state found. Where that does not read it, or a run of it
  // has no answer, it is read as it is written, which also says why it has none. A plain rule is held by a program already, and a search with columns reads every law as written.
  const laws = new Map<unknown, ReturnType<typeof lawOf>>();
  const asks = (condition: unknown, state: unknown): boolean => {
    if (specification.columns.length > 0 || isRuleOnly(condition)) return checks(condition, state);
    if (!laws.has(condition)) laws.set(condition, lawOf(condition, {}, specification.machine.state as AnySchema));
    return laws.get(condition)?.(state) ?? checks(condition, state);
  };
  const goals = specification.reaches.map(goal => ({ goal, found: undefined as MachineTrace<State, Command> | undefined, unread: false }));
  // A state is looked at as it is first found, so the first trace to a goal is a shortest one.
  const observe = (state: State, start: State, how: () => { commands: readonly Command[]; steps: readonly MachineStep<State, Command>[] }) => {
    for (const goal of goals) {
      if (goal.found) continue;
      try { if (asks(goal.goal.holds, state)) goal.found = { start, ...how(), reason: `Reached ${goal.goal.name}` }; }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        goal.unread = true;
      }
    }
  };
  const reachedOf = (exhaustive: boolean): Pick<MachineReport<State, Command>, "reached"> => goals.length === 0 ? {} : { reached: goals.map(goal => ({
    name: goal.goal.name, ...notesOfLaw(goal.goal), ...goal.found ? { status: "reached" as const, trace: goal.found } : { status: exhaustive && !goal.unread && !left?.out ? "unreached" as const : "undetermined" as const } })) };
  const leftIn = (state: State, command: Command): boolean => {
    if (left === undefined) return true;
    const answer: unknown = options.where!({ state: copyOf(state), command: copyOf(command) });
    if (typeof answer !== "boolean") throw new SpecificationError(`where must answer a boolean, but answered ${startText(answer)} for ${startText(command)} in ${startText(state)}`);
    if (!answer) left.out++;
    return answer;
  };
  const stuck = `Stuck in a state that is not terminal: no command ${left === undefined ? "" : "that where leaves in "}changes it`;
  for (const start of specification.machine.initial) {
    if (over) break;
    if (collecting) {
      for (const invariant of specification.invariants) {
        try {
          if (!asks(invariant.holds, start)) collect(`invariant ${invariant.name}`, [start], () => ({ start, commands: [], steps: [], reason: `Initial state violates ${invariant.name}`, ...notesOfLaw(invariant) }));
        } catch (error) {
          if (!(error instanceof EvaluationLimit)) throw error;
          incomplete ??= error.message;
        }
        if (over) break;
      }
      if (over) break;
    } else {
      let broken: Invariant | undefined;
      try { broken = specification.invariants.find(invariant => !asks(invariant.holds, start)); }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        incomplete ??= error.message;
        continue;
      }
      if (broken) return ranked({ status: "broken", states: 0, transitions: 0,
        counterexample: { start, commands: [], steps: [], reason: `Initial state violates ${broken.name}`, ...notesOfLaw(broken) }, ...reachedOf(false) }, -1, start);
    }
    if (contains(start)) continue;
    if (stateCount === maxStates) {
      incomplete ??= `Reached maxStates (${maxStates}) before exploring every initial state`;
      continue;
    }
    remember(start);
    observe(start, start, () => ({ commands: [], steps: [] }));
    starts.set(queue.length, start);
    const stored = kept(start);
    queue.push(stored.stored, { depth: 0, outcome: 0, ...stored.key === undefined ? {} : { key: stored.key } });
  }
  const tabulated = new Map<string, { state: Record<string, unknown>; cells: { changes: Set<boolean>; precondition: Set<boolean> }[] }>();
  const tabulate = (state: State, commandIndex: number, changed: boolean, precondition: boolean | undefined) => {
    const projected = Object.fromEntries(specification.columns.map(column => [column, (state as Record<string, unknown>)[column]]));
    const key = keys.of(projected).key;
    const row = tabulated.get(key) ?? { state: projected, cells: commandList.map(() => ({ changes: new Set<boolean>(), precondition: new Set<boolean>() })) };
    tabulated.set(key, row);
    row.cells[commandIndex]!.changes.add(changed);
    if (precondition !== undefined) row.cells[commandIndex]!.precondition.add(precondition);
  };
  const occurrence = (seen: Set<boolean>): Occurrence => seen.size === 2 ? "sometimes" : seen.has(true) ? "always" : seen.has(false) ? "never" : "unknown";
  const matrix = (): { matrix?: MachineMatrix<Command> } => specification.columns.length === 0 ? {} : { matrix: {
    columns: specification.columns,
    rows: [...tabulated.values()].map(row => ({ state: row.state, cells: row.cells.map((cell, index) => ({
      command: commandList[index]!, changes: occurrence(cell.changes),
      ...(cell.precondition.size === 0 ? {} : { precondition: occurrence(cell.precondition) }),
    })) })),
  } };
  let transitions = 0;
  const alwaysFormulas = specification.liveness.filter((formula): formula is Always => formula.kind === "always");
  let brokenAlways: { readonly name: string; readonly found: { readonly start: State; readonly commands: readonly Command[]; readonly steps: readonly MachineStep<State, Command>[] } } | undefined;
  const graph: Edge<{ command: Command; steps: readonly MachineStep<State, Command>[] }>[][] = [];
  const unreadNodes: boolean[] = [];
  const nameOf = (command: Command) => tagOf(specification.machine.command as never, command) ?? (typeof command === "string" ? command : undefined);
  const fair = specification.fair ?? [];
  const strongFair = specification.strongFair ?? [];
  if (liveness && commands.exhaustive) {
    const unknown = [...fair, ...strongFair].find(tag => !commandList.some(command => nameOf(command) === tag));
    if (unknown !== undefined) throw new SpecificationError(`Machine ${specification.name} declares no command ${unknown}`);
  }
  // The reason to stop for memory, if the heap in use is past `maxMemory` (after a collection, where `gc` is exposed, since `heapUsed` counts garbage too).
  const memoryStop = (index: number): string | undefined => {
    if (maxMemory === undefined) return undefined;
    let used = heapUsed()!;
    if (used > maxMemory) { (globalThis as { gc?: () => void }).gc?.(); used = heapUsed()!; }
    return used > maxMemory ? `Reached maxMemory (${maxMemory} bytes, ${used} in use) after reaching ${stateCount} states, ${queue.length - index} of them not yet expanded` : undefined;
  };
  let stopped = false;
  const symmetricLaws = [...specification.invariants, ...specification.reaches, ...specification.terminal === undefined ? [] : [{ kind: "Terminal states", name: "terminal", holds: specification.terminal }]];
  if (liveness && !over) {
    for (const formula of alwaysFormulas) {
      for (let node = 0; node < queue.length; node++) {
        if (queue.parent(node) !== undefined || knownAt(formula.holds, node) !== false) continue;
        if (collecting) {
          collect(`always ${formula.name}`, [stateAt(node)], () => ({ start: startOf(node), ...pathTo(node), reason: alwaysBroken(formula.name) }));
          if (over) break;
        } else return { status: "broken", states: stateCount, transitions,
          counterexample: { start: startOf(node), ...pathTo(node), reason: alwaysBroken(formula.name) }, ...reachedOf(false) };
      }
      if (over) break;
    }
  }
  // Most steps of a search leave the state as it is or lead to a state it has found already, and all there is to ask of those is the transition laws and the
  // command's precondition: each is told by the compiled step alone. `undefined` where the step is to be run and read in full: a new state, a law that breaks.
  const stateSchema = specification.machine.state as AnySchema;
  let recorded: unknown;
  const quick = symmetries !== undefined || project !== undefined || options.fingerprint === true || liveness || specification.columns.length > 0 ? undefined : compiledSteps(specification.machine, commandList, events => { recorded = events; });
  const eventSchema = specification.machine.event === undefined ? undefined : array(specification.machine.event as AnySchema);
  const quickEvents = (specification.events ?? []).map(item => eventSchema === undefined ? undefined : lawOf(item.holds, { before: stateSchema, command: specification.machine.command as AnySchema, after: stateSchema, events: eventSchema }));
  const quickLaws = specification.transitions.map(item => item.each === undefined ? lawOf(item.holds, { before: stateSchema, after: stateSchema }) : undefined);
  const quickRequires = quick === undefined ? [] : commandList.map(command => {
    const tag = tagOf(specification.machine.command as never, command);
    const condition = tag === undefined ? undefined : specification.requires[tag];
    return condition === undefined ? undefined : lawOf(condition, { state: stateSchema, command: specification.machine.command as AnySchema }) ?? (() => undefined);
  });
  // A state as an update writes it may name its fields in another order than the schema, so the key it has is remembered beside the state it was read as, whose order is what a law is given.
  const written = new Map<string, { readonly to: number; readonly state: State }>();
  const settledAt = (wrote: unknown, current: State, index: number, commandIndex: number): number | undefined => {
    if (wrote === undefined) return undefined;
    let to = index, next: unknown = wrote;
    if (!Object.is(next, current)) {
      const { key, plain } = keyed(next);
      let known = plain ? exactSeen.get(key) : undefined;
      if (plain && known === undefined) {
        const before = written.get(key);
        if (before !== undefined) { known = before.to; next = before.state; }
      }
      // A state that is no plain data (it holds a rational, or a field written as `undefined`) is looked up as its schema reads it.
      if (!plain) {
        const read = parsedWith(specification.machine.state, next);
        if (read?.success) { next = read.value; known = indexOf(read.value); }
      }
      if (known === undefined) return undefined;
      to = known;
    }
    const required = quickRequires[commandIndex];
    if (required !== undefined && required(current, commandList[commandIndex]) !== (to !== index)) return undefined;
    if (to !== index) for (const law of quickLaws) if (law?.(current, next) !== true) return undefined;
    if (recorded !== undefined || quickEvents.length > 0) {
      // An event its schema refuses is worded by the run of the command, as a broken law is.
      const events = eventSchema === undefined ? undefined : parsedWith(eventSchema, recorded === undefined ? [] : recorded);
      if (!events?.success) return undefined;
      for (const law of quickEvents) if (law?.(current, commandList[commandIndex], next, events.value) !== true) return undefined;
    }
    return to;
  };
  // What a function answers may hold itself, which has no key; its schema says what is wrong with it.
  const keyed = (next: unknown): { readonly key: string; readonly plain: boolean } => { try { return keys.of(next); } catch { return { key: "", plain: false }; } };
  // A schema of the caller's own may throw, which the run reports.
  const parsedWith = <T>(schema: Schema<T>, value: unknown) => { try { return schema.parse(value); } catch { return undefined; } };
  const parsedCommands = quick === undefined ? [] : commandList.map(command => parsedWith(specification.machine.command as Schema<Command>, command));
  // The run of a command the compiled step reads whole: it leaves another state and nothing else (no effect, no command emitted), so it has the one outcome.
  const ranAs = (next: unknown, current: State, commandIndex: number): MachineOutcome<State, Command>[] | undefined => {
    if (next === undefined || Object.is(next, current) || recorded !== undefined) return undefined;
    const command = parsedCommands[commandIndex], after = parsedWith(specification.machine.state, next);
    if (!command?.success || !after?.success || deepEqual(after.value, current)) return undefined;
    return [{ result: { state: after.value, steps: [{ command: command.value, before: current, after: after.value }] } }];
  };
  const rememberWritten = (next: unknown, state: State, to: number) => {
    if (next === undefined || written.size >= WRITTEN_LIMIT) return;
    const { key, plain } = keyed(next);
    if (plain && !exactSeen.has(key) && !written.has(key) && deepEqual(next, state)) written.set(key, { to, state });
  };
  for (let index = 0; !over && index < queue.length; index++) {
    if (index % 256 === 0) {
      const over = memoryStop(index);
      if (over !== undefined) {
        incomplete ??= over;
        for (let rest = index; rest < queue.length; rest++) { graph[rest] = []; unreadNodes[rest] = true; }
        break;
      }
    }
    const current = stateAt(index);
    const start = startOf(index);
    if (symmetries !== undefined && (index < SYMMETRY_SAMPLE || index % 1021 === 0)) {
      const tagOfCommand = (command: Command) => tagOf(specification.machine.command as never, command);
      const unsymmetric = symmetries.tested.map(permutation => lawGap(symmetries, symmetricLaws, current, permutation)).find(found => found !== undefined);
      const gap = unsymmetric !== undefined ? `The declared symmetry does not hold: ${unsymmetric}` :
        updateGap(symmetries, specification.machine, { laws: symmetricLaws, transitions: specification.transitions, requires: specification.requires, tagOf: tagOfCommand, limits, faults }, current, commandList);
      if (gap !== undefined) {
        if (collected.length > 0) return { status: "broken", states: stateCount, transitions, counterexample: collected[0]!, counterexamples: collected,
          reason: gap, ...matrix(), ...reachedOf(false) };
        return { status: "undetermined", states: stateCount, transitions, reason: gap, ...reachedOf(false) };
      }
    }
    if (!liveness) queue.release(index);
    // Whether some command, run with every effect succeeding, changes the state; undefined once a run could not be read to the end.
    let moves: boolean | undefined = false;
    const edges: Edge<{ command: Command; steps: readonly MachineStep<State, Command>[] }>[] = [];
    graph[index] = edges;
    // A transition dropped at maxDepth or maxStates may have been the one that takes a fair command.
    let omitted = false;
    for (const [commandIndex, command] of commandList.entries()) {
      if (!leftIn(current, command)) continue;
      const wrote = quick?.(current, commandIndex);
      const settled = settledAt(wrote, current, index, commandIndex);
      if (settled !== undefined) {
        transitions++;
        if (settled !== index && moves === false) moves = true;
        if (transitions % 1024 === 0) {
          const over = memoryStop(index);
          if (over !== undefined) { incomplete ??= over; stopped = true; omitted = true; break; }
        }
        continue;
      }
      for (const [outcomeIndex, outcome] of (ranAs(wrote, current, commandIndex) ?? selectedOutcomes(specification.machine, current, command, { ...limits, parsed: true }, faults)).entries()) {
        transitions++;
        // One state with many commands and outcomes can queue enough states to fill the heap before the next state is reached, so the bound is read here too.
        if (transitions % 1024 === 0) {
          const over = memoryStop(index);
          if (over !== undefined) { incomplete ??= over; stopped = true; omitted = true; break; }
        }
        const result = outcome.result;
        const failure = outcome.error;
        const steps: readonly MachineStep<State, Command>[] = result?.steps ??
          (failure instanceof MachineFailure || failure instanceof MachineLimitError ? failure.steps as MachineStep<State, Command>[] : []);
        let violations: readonly Violation[];
        try { violations = violationsOf(specification, steps, collecting, reason => { incomplete ??= reason; moves = undefined; }, { state: current }, asks); }
        catch (error) {
          if (!(error instanceof EvaluationLimit)) throw error;
          incomplete ??= error.message;
          moves = undefined;
          continue;
        }
        const broken = violations[0];
        if (collecting) {
          for (const item of violations) collect(item.broke, item.at, () => ({ start, ...trace(index, command, steps), reason: item.reason, ...notesOfLaw(item.law) }));
          if (failure && !(failure instanceof MachineLimitError)) {
            collect(`failure ${commandIndex}`, [current, command], () => ({ start, ...trace(index, command, steps), reason: failure instanceof Error ? failure.message : String(failure) }));
            moves = undefined;
            if (!over) continue;
          }
          if (over) { stopped = true; omitted = true; break; }
        } else if (broken || (failure && !(failure instanceof MachineLimitError))) return ranked({
          status: "broken", states: stateCount, transitions,
          counterexample: { start: start, ...trace(index, command, steps),
            reason: broken?.reason ?? (failure instanceof Error ? failure.message : String(failure)), ...notesOfLaw(broken?.law) },
          ...reachedOf(false),
        }, queue.depth(index), start);
        if (failure instanceof MachineLimitError) {
          incomplete ??= failure.message;
          moves = undefined;
          continue;
        }
        if (result === undefined) continue;
        const clean = steps.every(step => step.died === undefined && !step.performed?.some(item => item.outcome === "failed"));
        const unchanged = deepEqual(current, result.state);
        if (clean && !unchanged && moves === false) moves = true;
        if (specification.columns.length > 0) {
          const tag = tagOf(specification.machine.command as never, command);
          const precondition = tag === undefined ? undefined : specification.requires[tag];
          tabulate(current, commandIndex, !deepEqual(current, result.state),
            precondition === undefined ? undefined : checks(precondition, { state: current, command }));
        }
        const next = result.state;
        // An outcome the depth or state limit keeps from the queue is still a settled state `always` must hold in.
        if (alwaysFormulas.length > 0 && (collecting || brokenAlways === undefined)) {
          for (const formula of alwaysFormulas) {
            try {
              if (checks(formula.holds, next) !== false) continue;
              if (collecting) collect(`always ${formula.name}`, [next], () => ({ start, ...trace(index, command, steps), reason: alwaysBroken(formula.name) }));
              else { brokenAlways = { name: formula.name, found: { start: start, ...trace(index, command, steps) } }; break; }
            }
            catch (error) {
              if (!(error instanceof EvaluationLimit)) throw error;
              incomplete ??= error.message;
            }
            if (over) break;
          }
          if (over) { stopped = true; omitted = true; break; }
        }
        const edge = (to: number) => { if (liveness) edges.push({ from: index, to, command: nameOf(command), taking: clean && !unchanged, unchanged, payload: { command, steps } }); };
        // Every state a command passes through counts, as an invariant is held to each, so a goal an earlier effect met and a later one overwrote is reached.
        steps.forEach((step, count) => observe(step.after, start, () => trace(index, command, steps.slice(0, count + 1))));
        // A state equal to the one being expanded is that one, already seen: its key need not be written again.
        if (unchanged) { edge(index); continue; }
        const identity = keyOf(next);
        const known = indexOf(next, identity);
        if (known !== undefined) { rememberWritten(wrote, next, known); edge(known); continue; }
        if (queue.depth(index) === maxDepth) {
          incomplete ??= `No violation within ${maxDepth} commands; states remain beyond that depth`;
          omitted = true;
          continue;
        }
        if (stateCount === maxStates) {
          incomplete ??= `Reached maxStates (${maxStates}) before exploring every reachable state`;
          omitted = true;
          continue;
        }
        if (held.length > 0 && !held.every(key => deepEqual((next as Record<string, unknown>)[key], (start as Record<string, unknown>)[key]))) throw new GroupEscape();
        remember(next, identity);
        const stored = kept(next, identity);
        queue.push(stored.stored, { depth: queue.depth(index) + 1, root: queue.root(index), parent: index, command: commandIndex, outcome: outcomeIndex, ...stored.key === undefined ? {} : { key: stored.key } });
        rememberWritten(wrote, next, queue.length - 1);
        edge(queue.length - 1);
      }
      if (stopped) break;
    }
    unreadNodes[index] = moves === undefined || omitted;
    if (stopped) {
      for (let rest = index + 1; rest < queue.length; rest++) { graph[rest] = []; unreadNodes[rest] = true; }
      break;
    }
    if (moves === false && specification.terminal !== undefined && commands.exhaustive) {
      let terminal: boolean | undefined;
      try { terminal = checks(specification.terminal, current); }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        incomplete ??= error.message;
      }
      if (terminal === false && collecting) {
        collect("terminal", [current], () => ({ start, ...pathTo(index), reason: stuck }));
        if (over) { for (let rest = index + 1; rest < queue.length; rest++) { graph[rest] = []; unreadNodes[rest] = true; } break; }
      } else if (terminal === false) return ranked({ status: "broken", states: stateCount, transitions,
        counterexample: { start: start, ...pathTo(index), reason: stuck }, ...reachedOf(false) }, queue.depth(index), start);
    }
  }
  if (liveness && !over) {
    // A state breaking `always` is a finite run. Initial states were collected before successors so their zero-command witnesses stay shortest.
    if (!collecting && brokenAlways) return { status: "broken", states: stateCount, transitions,
      counterexample: { ...brokenAlways.found, reason: alwaysBroken(brokenAlways.name) }, ...reachedOf(false) };
    for (const property of specification.liveness) {
      if (property.kind === "always") continue;
      if (!commands.exhaustive) continue;
      const condition = property.kind === "leadsTo" ? property.conclusion : property.holds;
      const nodes = Array.from({ length: queue.length }, (_, node) => node);
      const initial = (node: number) => queue.parent(node) === undefined;
      const premise = property.kind === "leadsTo" ? nodes.map(node => knownAt(property.premise, node) === true) : nodes.map(initial);
      const avoided = nodes.map(node => knownAt(condition, node) === false);
      const search = (fair: readonly string[], strong: readonly string[]) =>
        findLasso({ edges: graph, unread: unreadNodes, fair, strong, premise, avoided, anywhere: property.kind === "infinitelyOften" });
      const lasso = search(fair, strongFair);
      if (lasso === undefined) continue;
      const prefix = pathTo(lasso.start);
      const walked = [...lasso.approach, ...lasso.cycle];
      const stalled = lasso.cycle.every(edge => edge.unchanged);
      // The commands whose fairness alone would remove this run: weak first, since strong fairness asks more of the machine.
      const tags = [...new Set(commandList.map(command => nameOf(command)).filter((tag): tag is string => tag !== undefined))];
      const weak = tags.filter(tag => !fair.includes(tag) && !strongFair.includes(tag) && search([...fair, tag], strongFair) === undefined);
      const stronger = weak.length > 0 ? [] : tags.filter(tag => !strongFair.includes(tag) && search(fair.filter(other => other !== tag), [...strongFair, tag]) === undefined);
      const removing = weak.length > 0
        ? `; it holds if ${weak.map(tag => `${tag}`).join(" or ")} is declared in fair (weak fairness)`
        : stronger.length > 0 ? `; it holds if ${stronger.join(" or ")} is declared in strongFair (strong fairness), weak fairness is not enough` : "";
      const what = property.kind === "leadsTo" ? "the premise holds and the conclusion never does" : property.kind === "eventually" ? "it never holds" : "it holds only finitely often";
      const label = property.kind === "leadsTo" ? "Liveness" : property.kind === "eventually" ? "Eventually" : "InfinitelyOften";
      const looping: MachineTrace<State, Command> = { start: startOf(lasso.start), commands: [...prefix.commands, ...walked.map(edge => edge.payload.command)],
        steps: [...prefix.steps, ...walked.flatMap(edge => edge.payload.steps)], loop: prefix.commands.length + lasso.approach.length,
        loopState: prefix.steps.length + lasso.approach.flatMap(edge => edge.payload.steps).length,
        reason: `${label} ${property.name} broken: ${what} if the last ${lasso.cycle.length} command${lasso.cycle.length === 1 ? "" : "s"} repeat forever` +
          (stalled ? `; they leave the state as it is, as when a command is never run or its effect keeps failing${removing === "" && fair.length === 0 ? " (declare the command in fair to require that it runs)" : ""}` : "") + removing };
      if (!collecting) return { status: "broken", states: stateCount, transitions, counterexample: looping, ...reachedOf(false) };
      collect(`liveness ${property.name}`, [], () => looping);
      if (over) break;
    }
  }
  if (over) incomplete ??= `Reached maxCounterexamples (${maxCounterexamples}); the search stopped there`;
  if (!commands.exhaustive) incomplete ??= `Command schema could not be exhaustively enumerated within domainLimit (${domainLimit})`;
  if (collected.length > 0) return { status: "broken", states: stateCount, transitions, counterexample: collected[0]!, counterexamples: collected,
    ...incomplete === undefined ? {} : { reason: incomplete }, ...matrix(), ...reachedOf(incomplete === undefined) };
  return incomplete === undefined
    ? { status: "held", states: stateCount, transitions, ...matrix(), ...reachedOf(true) }
    : { status: "undetermined", states: stateCount, transitions, reason: incomplete, ...matrix(), ...reachedOf(false) };
}

const alwaysBroken = (name: string) => `Always ${name} broken: it does not hold after these commands, which is a finite run, so there is no loop`;

// A group is only searched alone while the update leaves the constant fields as the analysis read it; a state that differs in one sends the search back to the one queue.
class GroupEscape extends Error {}

// Where a violation was found, to put two groups' in the order the one queue finds them: the depth of the state being expanded (-1 for a start) and the start it comes from.
const RANKS = new WeakMap<object, { readonly depth: number; readonly start: unknown }>();
function ranked<Report extends object>(report: Report, depth: number, start: unknown): Report {
  RANKS.set(report, { depth, start });
  return report;
}

function exploreGroup<State, Command>(specification: MachineSpecification<State, Command>, grouped: StartGroups<State>, index: number, options: MachineCheckOptions): MachineReport<State, Command> | undefined {
  try { return explore({ ...specification, machine: { ...specification.machine, initial: grouped.groups[index]! } }, options, grouped.constants); }
  catch (error) {
    if (error instanceof GroupEscape) return undefined;
    throw error;
  }
}

// What a group's search found, as plain data (it crosses a worker's boundary). A rank is [depth, index of the start in `initial`].
export interface GroupSummary {
  readonly status: MachineReport<unknown, unknown>["status"];
  readonly states: number;
  readonly transitions: number;
  readonly rank?: readonly [number, number];
  readonly goals: readonly { readonly status: "reached" | "unreached" | "undetermined"; readonly rank?: readonly [number, number] }[];
}

// Where a start is in `initial`: a table built once per list, since every broken group asks and `indexOf` would make a million of them quadratic.
const POSITIONS = new WeakMap<readonly unknown[], Map<unknown, number>>();
function positionOf(initial: readonly unknown[], start: unknown): number {
  let table = POSITIONS.get(initial);
  if (table === undefined) {
    table = new Map();
    initial.forEach((item, at) => { if (!table!.has(item)) table!.set(item, at); });
    POSITIONS.set(initial, table);
  }
  return table.get(start) ?? -1;
}

function summaryOf<State, Command>(specification: MachineSpecification<State, Command>, report: MachineReport<State, Command>): GroupSummary {
  const order = (start: unknown) => positionOf(specification.machine.initial, start);
  const found = report.status === "broken" ? RANKS.get(report) : undefined;
  return { status: report.status, states: report.states, transitions: report.transitions,
    ...found === undefined ? {} : { rank: [found.depth, order(found.start)] as const },
    goals: (report.reached ?? []).map(goal => ({ status: goal.status,
      ...goal.trace === undefined ? {} : { rank: [goal.trace.commands.length - 1, order(goal.trace.start)] as const } })) };
}

// `report` searches the group again, once; undefined where that search does not end as the first did (a memory bound reached since).
interface Part<State, Command> { readonly summary: GroupSummary; readonly report: () => MachineReport<State, Command> | undefined }

function searchedAgain<State, Command>(search: () => MachineReport<State, Command> | undefined): () => MachineReport<State, Command> | undefined {
  let done: { readonly report: MachineReport<State, Command> | undefined } | undefined;
  return () => (done ??= { report: search() }).report;
}

const before = (left: readonly [number, number], right: readonly [number, number]) => left[0] < right[0] || (left[0] === right[0] && left[1] < right[1]);

// The report of the one queue, from the groups' (undefined where only the one queue can say: a group cut off by a limit, or states past maxStates in all).
function mergedParts<State, Command>(specification: MachineSpecification<State, Command>, parts: readonly Part<State, Command>[], options: MachineCheckOptions): MachineReport<State, Command> | undefined {
  if (parts.some(part => part.summary.status === "undetermined")) return undefined;
  const states = parts.reduce((sum, part) => sum + part.summary.states, 0);
  if (states > positiveLimit(options.maxStates, 10000, "maxStates")) return undefined;
  const transitions = parts.reduce((sum, part) => sum + part.summary.transitions, 0);
  const winner = parts.filter(part => part.summary.status === "broken").reduce<Part<State, Command> | undefined>((best, part) =>
    best === undefined || before(part.summary.rank!, best.summary.rank!) ? part : best, undefined);
  const exhaustive = winner === undefined;
  let lost = false;
  const reached = specification.reaches.length === 0 ? {} : { reached: specification.reaches.map((goal, at) => {
    // A goal found after the violation, in the one queue, was never found.
    const finds = parts.filter(part => part.summary.goals[at]?.status === "reached" && (winner === undefined || part === winner || before(part.summary.goals[at]!.rank!, winner.summary.rank!)));
    const first = finds.reduce<Part<State, Command> | undefined>((best, part) => best === undefined || before(part.summary.goals[at]!.rank!, best.summary.goals[at]!.rank!) ? part : best, undefined);
    if (first !== undefined) {
      const trace = first.report()?.reached?.[at]?.trace;
      if (trace === undefined) lost = true;
      else return { name: goal.name, ...notesOfLaw(goal), status: "reached" as const, trace };
    }
    return { name: goal.name, ...notesOfLaw(goal), status: exhaustive && parts.every(part => part.summary.goals[at]?.status === "unreached") ? "unreached" as const : "undetermined" as const };
  }) };
  const groups = { count: parts.length, largest: parts.reduce((most, part) => Math.max(most, part.summary.states), 0) };
  const counterexample = winner?.report()?.counterexample;
  if (lost || (winner !== undefined && counterexample === undefined)) return undefined;
  if (winner !== undefined) return { status: "broken", states, transitions, counterexample: counterexample!, ...reached, groups };
  return { status: "held", states, transitions, ...reached, groups };
}

// One group's search, for a worker that was handed the specification and the index: `undefined` where this machine has no groups (or the group's states left the constants), and the caller searches it whole.
export function checkMachineGroup<State, Command>(specification: MachineSpecification<State, Command>, index: number, options: MachineCheckOptions = {}): GroupSummary | undefined {
  validateFaults(options);
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed) return undefined;
  const grouped = groupStarts(listed.specification.machine);
  if (grouped === undefined || collects(options) || options.where !== undefined || listed.specification.symmetry !== undefined || listed.specification.liveness.length > 0 || listed.specification.columns.length > 0) return undefined;
  const report = exploreGroup(listed.specification, grouped, index, options);
  return report === undefined ? undefined : summaryOf(listed.specification, report);
}

// `checkMachine` with the groups searched in parallel: `run(index)` searches one group elsewhere (a worker running `checkMachineGroup`) and the
// winning violation and the goals' traces are then rebuilt here by searching only the groups they come from, so the report is the same whatever `jobs` is.
export async function checkMachineParallel<State, Command>(specification: MachineSpecification<State, Command>,
  options: MachineCheckOptions & { readonly jobs: number }, run: (index: number) => Promise<GroupSummary | undefined>): Promise<MachineReport<State, Command>> {
  validateFaults(options);
  const { jobs, ...rest } = options;
  positiveLimit(jobs, 1, "jobs");
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed || options.mutate || options.stateSpace || options.slice || collects(options) || options.where !== undefined || jobs === 1) return checkMachine(specification, rest);
  const grouped = groupStarts(listed.specification.machine);
  if (grouped === undefined || listed.specification.symmetry !== undefined || listed.specification.liveness.length > 0 || listed.specification.columns.length > 0) return checkMachine(specification, rest);
  const summaries: (GroupSummary | undefined)[] = new Array(grouped.groups.length).fill(undefined);
  let next = 0;
  await Promise.all(Array.from({ length: Math.min(jobs, grouped.groups.length) }, async () => {
    while (next < summaries.length) { const index = next++; summaries[index] = await run(index); }
  }));
  const parts = summaries.map((summary, index) => summary === undefined ? undefined : { summary, report: searchedAgain(() => exploreGroup(listed.specification, grouped, index, rest)) });
  const merged = parts.some(part => part === undefined) ? undefined : mergedParts(listed.specification, parts as Part<State, Command>[], rest);
  return finished(specification, options, merged ?? explore(listed.specification, rest));
}

// The first command, after the shortest commands, at which the mutant does something other than the original, or whether there is none:
// both are walked over the original's reachable states, so a difference anywhere is first seen at the earliest state it shows.
function firstDifference<State, Command>(original: MachineSpecification<State, Command>, mutant: MachineSpecification<State, Command>,
  options: { readonly maxStates?: number; readonly maxCommands?: number; readonly maxOutcomes?: number; readonly domainLimit?: number; readonly faults?: boolean }):
  { readonly status: "same" } | { readonly status: "differs"; readonly counterexample: MachineTrace<State, Command> } | { readonly status: "undetermined"; readonly reason: string } {
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const commands = domainOf(original.machine.command as AnySchema, positiveLimit(options.domainLimit, 10000, "domainLimit"), [], { signedZero: true });
  if (!commands.exhaustive) return { status: "undetermined", reason: "Command schema could not be exhaustively enumerated" };
  const keyOf = (state: State) => JSON.stringify(state, (_key, value) => typeof value === "bigint" ? `${value}n` : value) ?? "undefined";
  const seen = new Map<string, State[]>();
  const queue: { state: State; start: State; commands: readonly Command[]; steps: readonly MachineStep<State, Command>[] }[] = [];
  const add = (item: (typeof queue)[number]) => {
    const others = seen.get(keyOf(item.state)) ?? [];
    if (others.some(other => deepEqual(other, item.state))) return true;
    if (queue.length === maxStates) return false;
    seen.set(keyOf(item.state), [...others, item.state]);
    queue.push(item);
    return true;
  };
  const outcomesOf = (specification: MachineSpecification<State, Command>, state: State, command: Command) =>
    selectedOutcomes(specification.machine, state, command, { maxCommands, maxOutcomes, crashes: specification.crashes }, options.faults !== false).map(outcome => ({
      ...outcome.result === undefined ? {} : { state: outcome.result.state, steps: outcome.result.steps },
      ...outcome.error === undefined ? {} : { error: outcome.error instanceof Error ? outcome.error.message : String(outcome.error) },
      ...outcome.error instanceof MachineLimitError ? { limit: true } : {} }));
  for (const start of original.machine.initial) if (!add({ state: start, start, commands: [], steps: [] })) return { status: "undetermined", reason: `Reached maxStates (${maxStates})` };
  try {
    for (let index = 0; index < queue.length; index++) {
      const path = queue[index]!;
      for (const command of commands.values as Command[]) {
        const before = outcomesOf(original, path.state, command);
        const after = outcomesOf(mutant, path.state, command);
        if (before.some(outcome => outcome.limit) || after.some(outcome => outcome.limit)) return { status: "undetermined", reason: `A run of ${String(tagOf(original.machine.command as never, command) ?? "a command")} reached maxCommands (${maxCommands}) or maxOutcomes (${maxOutcomes})` };
        if (!deepEqual(before, after)) return { status: "differs", counterexample: { start: path.start, commands: [...path.commands, command],
          steps: [...path.steps, ...after.find((outcome, at) => !deepEqual(outcome, before[at]))?.steps ?? []],
          reason: `The mutant answers ${JSON.stringify(after.map(outcome => outcome.state ?? outcome.error), (_key, value) => typeof value === "bigint" ? `${value}n` : value)}, the original ${JSON.stringify(before.map(outcome => outcome.state ?? outcome.error), (_key, value) => typeof value === "bigint" ? `${value}n` : value)}` } };
        for (const outcome of before) {
          if (outcome.state !== undefined && !add({ state: outcome.state, start: path.start, commands: [...path.commands, command], steps: [...path.steps, ...outcome.steps ?? []] })) {
            return { status: "undetermined", reason: `Reached maxStates (${maxStates}) before exploring every reachable state` };
          }
        }
      }
    }
  } catch (error) {
    if (!(error instanceof EvaluationLimit)) throw error;
    return { status: "undetermined", reason: error.message };
  }
  return { status: "same" };
}

// The mistakes of the source a machine was read from (`mutants` in `lift.ts`), by its update: one of them is one mistake, where a change of the terms is one of the many
// places a line of the source comes to stand at.
export const sourceMutants = new WeakMap<object, () => Iterable<{ readonly description: string; readonly machine: unknown; readonly assumes: readonly unknown[] }>>();
function withMutants<State, Command>(specification: MachineSpecification<State, Command>, report: MachineReport<State, Command>,
  options: MachineCheckOptions, maxMutants: number): MachineReport<State, Command> {
  if (report.status === "broken") return { ...report, mutants: [], reason: "The machine is broken, so changes to it are not tried" };
  const mutants: MutantReport<State, Command>[] = [], written = sourceMutants.get(specification.machine.update as object);
  let omitted = 0;
  if (written !== undefined) for (const { description, machine, assumes } of written()) {
    if (mutants.length === maxMutants) { omitted++; continue; }
    const judgedAs = judged(specification, report, { ...specification, machine: machine as Machine<State, Command> }, description, options);
    // The model read does not stop where the changed source throws, so one that reaches the same states is not shown to be the same.
    mutants.push(assumes.length === 0 ? judgedAs : judgedAs.status === "gap" ? { ...judgedAs, reason: `${judgedAs.reason}; the changed source may also stop with an error, which is not searched for` }
      : judgedAs.status === "equivalent" ? { ...judgedAs, status: "undetermined", reason: "It reaches the same states, but the changed source may stop with an error, which is not searched for" } : judgedAs);
  } else {
    const template = specification.machine.recording ?? specification.machine.update, all = mutationsOf(template), steps = stepLimitOf(template);
    // The changed update may take as many steps as the one it was made of.
    const changed = (update: unknown) => {
      const machine = withUpdate(specification.machine, update);
      if (steps !== STEP_LIMIT) for (const one of [machine.update, machine.recording]) allowSteps(one, steps);
      return machine;
    };
    mutants.push(...all.slice(0, maxMutants).map(mutation => judged(specification, report, { ...specification, machine: changed(mutation.update) }, mutation.description, options)));
    omitted = all.length - mutants.length;
  }
  return { ...report, mutants, ...omitted > 0 ? { mutantsOmitted: omitted } : {} };
}

// What checking `mutant` says against the original: killed when a property fails, otherwise whether it does anything the original does not. `original` has its
// starts listed; the mutant's are listed here, since a change to `initialFrom` changes them.
function judged<State, Command>(original: MachineSpecification<State, Command>, report: MachineReport<State, Command>, mutant: MachineSpecification<State, Command>,
  description: string, all: MachineCheckOptions): MutantReport<State, Command> {
  // A mutant is killed by its first violation.
  const { counterexamples: _counterexamples, maxCounterexamples: _maxCounterexamples, ...options } = all;
  const checked = checkMachine(mutant, options);
  if (checked.status === "broken") return { description, status: "killed", ...checked.counterexample === undefined ? {} : { counterexample: checked.counterexample },
    ...checked.counterexample === undefined ? {} : { reason: checked.counterexample.reason } };
  if (checked.status === "held" && report.status === "held") {
    const listed = withStarts(mutant, positiveLimit(options.domainLimit, 10000, "domainLimit"));
    if ("reason" in listed) return { description, status: "undetermined", reason: listed.reason };
    const start = listed.specification.machine.initial.find(item => !original.machine.initial.some(other => deepEqual(other, item)))
      ?? original.machine.initial.find(item => !listed.specification.machine.initial.some(other => deepEqual(other, item)));
    if (start !== undefined) {
      const counterexample: MachineTrace<State, Command> = { start, commands: [], steps: [], reason: `The mutant starts from a state the original does not, or the original from one the mutant does not: ${JSON.stringify(start, (_key, value) => typeof value === "bigint" ? `${value}n` : value)}` };
      return { description, status: "gap", reason: counterexample.reason, counterexample };
    }
    const difference = firstDifference(original, listed.specification, options);
    if (difference.status === "same") return { description, status: "equivalent" };
    if (difference.status === "differs") return { description, status: "gap", reason: difference.counterexample.reason, counterexample: difference.counterexample };
    return { description, status: "undetermined", reason: difference.reason };
  }
  const reason = checked.status === "held" ? "The original was not searched to the end, so the two cannot be compared" : checked.reason ?? "The search was cut off";
  // Sampling does not read what a machine may rest in, which only the exhaustive search checks.
  const { terminal: _terminal, ...sampledSpecification } = mutant;
  const sampled = simulateMachine(sampledSpecification, { ...options.maxCommands === undefined ? {} : { maxCommands: options.maxCommands }, ...options.domainLimit === undefined ? {} : { domainLimit: options.domainLimit },
    ...options.faults === false ? { faultRate: 0 } : {} });
  if (sampled.status === "broken" && sampled.counterexample !== undefined) return { description, status: "killed", reason: sampled.counterexample.reason, counterexample: sampled.counterexample };
  return { description, status: "undetermined", reason: `${reason}; not killed in ${sampled.runs} runs`, runs: sampled.runs };
}

// The named places of the machine, after each mutant is checked to name some and only places the machine declares: refused before anything is searched, whether
// or not the machine holds.
function checkedSites<State, Command>(specification: MachineSpecification<State, Command>, declared: NonNullable<MachineCheckOptions["mutants"]>) {
  const machine = specification.machine;
  const sites = sitesOf(machine.recording ?? machine.update, machine.initialFrom?.where, machine.initialFrom?.derive);
  for (const [name, replacements] of Object.entries(declared)) {
    const places = Object.keys(replacements);
    if (places.length === 0) throw new SpecificationError(`Mutant ${name} replaces no mutation site`);
    for (const place of places) {
      if (!sites.has(place)) throw new SpecificationError(`Mutant ${name} replaces ${place}, which the machine does not declare as a mutation site (it declares: ${[...sites.keys()].join(", ") || "none"})`);
      const made = declarationsOfReplacement(replacements[place]);
      const placed = new Set(sites.get(place)!.map(at => at.declaration).filter(declaration => declaration !== undefined));
      if (placed.size > 1) throw new SpecificationError(`Mutation site ${place} is declared twice in the machine, so its context could have two types; declare it once and use that value`);
      if (made !== undefined && placed.size === 1 && ![...placed].some(declaration => made.has(declaration))) throw new SpecificationError(`Mutant ${name} replaces ${place} with a replacement made for another declaration of ${place}`);
    }
  }
  return sites;
}

// The mutants written by hand (`mutants`), each the machine with the named places replaced.
function withCustomMutants<State, Command>(specification: MachineSpecification<State, Command>, report: MachineReport<State, Command>,
  options: MachineCheckOptions, declared: NonNullable<MachineCheckOptions["mutants"]>, sites: ReturnType<typeof checkedSites>): MachineReport<State, Command> {
  const { mutate: _mutate, maxMutants: _maxMutants, ...plain } = options;
  const machine = specification.machine;
  if (report.status === "broken") return report.mutants !== undefined ? report : { ...report, mutants: [], reason: "The machine is broken, so changes to it are not tried" };
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  // Where the starts are too many to list, `original` is not read: the original did not hold (it is `undetermined` at best), so a mutant is killed by a violation (a real
  // counterexample, from the starts `sampleStarts` draws) or undetermined, never a gap.
  const custom = Object.entries(declared).map(([name, replacements]): MutantReport<State, Command> =>
    judged("reason" in listed ? specification : listed.specification, report, { ...specification, machine: mutatedMachine(machine, sites, replacements) as never }, name, plain));
  return { ...report, mutants: [...custom, ...report.mutants ?? []] };
}
