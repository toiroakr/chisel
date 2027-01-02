// A machine written with values instead of terms: `update`, its laws and what a start is computed from are ordinary functions, so conditions are `&&`, `===` and `?:`,
// a value that may be absent is an optional field, and TypeScript narrows it. The functions are run and never read, so what runs a machine takes one (`checkMachine`,
// `simulateMachine`, `runMachine`, `replayMachine`), and what reads one (a proof, a translation, a mutant) refuses it until `terms` (`lift.ts`) has read the source.
import { SpecificationError } from "./behavior.js";
import { deepEqual, withoutUndefined } from "./equal.js";
import { effect as writtenEffect, machine as written } from "./machine.js";
import type { Effect, Machine } from "./machine.js";
import { specifyMachine } from "./machine-check.js";
import type { MachineSpecification, Reach } from "./machine-check.js";
import { expressionOf } from "./model.js";
import type { Decimal } from "decimal.js";
import { isDecimal } from "./rule.js";
import type { Schema } from "./schema.js";
import { fields as writtenFields } from "./fields.js";
import { set as writtenSet } from "./set.js";
import type { Invariant, Transition } from "./world.js";

type Deep<T> = T extends string | number | bigint | boolean | null | undefined | Decimal | Date | ((...args: never[]) => unknown) ? T
  : T extends readonly (infer E)[] ? readonly Deep<E>[] : T extends object ? { readonly [K in keyof T]: Deep<T[K]> } : T;
export type Given<T> = Deep<T>;
// What a function answers for a value: a field that may be left out may be written as `undefined` too, which is read as left out, also where the compiler tells the two apart.
type Answered<T> = T extends string | number | bigint | boolean | null | undefined | Decimal | Date | ((...args: never[]) => unknown) ? T
  : T extends readonly (infer E)[] ? readonly Answered<E>[]
  : T extends object ? { readonly [K in keyof T]: {} extends Pick<T, K> ? Answered<T[K]> | undefined : Answered<T[K]> } : T;

export type Update<State, Command, Event = unknown> =
  | { readonly state: Answered<State>; readonly commands?: readonly Answered<Command>[]; readonly events?: readonly Answered<Event>[]; readonly effects?: never; readonly refused?: never }
  | { readonly effects: readonly Effect<Answered<State>>[]; readonly commands?: readonly Answered<Command>[]; readonly state?: never; readonly refused?: never; readonly events?: never }
  | { readonly refused: string; readonly state?: never; readonly effects?: never; readonly commands?: never; readonly events?: never };

// An option written as undefined is one left out: `{ failure: due ? late : undefined }`.
export const effect = <State>(name: string, state: State, options: { readonly failure?: NoInfer<State> | undefined; readonly ifUnchanged?: boolean; readonly writes?: readonly string[] } = {}): Effect<State> =>
  writtenEffect(name, state as never, Object.fromEntries(Object.entries(options).filter(([, option]) => option !== undefined)) as never) as unknown as Effect<State>;

const SETTERS = Object.getOwnPropertyNames(Date.prototype).filter(name => name.startsWith("set"));
// A state handed to a function is the one the search keeps, so changing it in place would change what was reached.
function frozen<T>(value: T): T {
  if (typeof value !== "object" || value === null || Object.isFrozen(value)) return value;
  // Freezing a Date leaves the moment it holds to its setters, so they are taken away from this one.
  if (value instanceof Date) {
    for (const name of SETTERS) Object.defineProperty(value, name, { value: () => { throw new TypeError(`A Date of a state or a command is not changed in place (${name}): make another`); } });
    return Object.freeze(value);
  }
  // A Decimal keeps its digits in a list of its own.
  if (isDecimal(value)) { Object.freeze((value as unknown as { d: unknown }).d); return Object.freeze(value) as T; }
  const prototype = Object.getPrototypeOf(value) as unknown;
  if (prototype !== Object.prototype && prototype !== null && !Array.isArray(value)) return value;
  Object.values(value).forEach(frozen);
  return Object.freeze(value);
}

// What `lift.ts` reads: the functions a machine and its laws were written with, and which of the helpers here it knows.
const WRITTEN = Symbol.for("chisel.written"), LIFT = Symbol.for("chisel.lift");
const keeping = <T extends object>(to: T, functions: object): T => Object.defineProperty(to, WRITTEN, { value: functions });
const known = <F extends object>(name: string, fn: F, names?: readonly string[]): F => Object.defineProperty(fn, LIFT, { value: { name, names } });

const native = (run: (scope: never) => unknown) => expressionOf<never>({ kind: "native", run });
// An answer that is no boolean (a `&&` that ended in a value or in undefined) is a mistake in the law, not a law that holds.
const answered = (label: string, value: unknown): boolean => {
  if (typeof value !== "boolean") throw new SpecificationError(`${label} answers ${value === undefined ? "undefined" : typeof value === "function" ? "a function" : JSON.stringify(value)}, not true or false`);
  return value;
};

// As in `machine.ts`: resolved to the schemas' types before what the functions answer is read, so `{ at: "Start" }` is a value of a sum and not a `string`.
type Settled<State, Written> = unknown extends State ? Written : Written;
export function machine<State, Command, Drawn = State, Event = unknown>(name: string, definition: {
  readonly description?: string;
  readonly state: Schema<State>;
  readonly command: Schema<Command>;
  // What a command records: the update then answers `{ state, events: [...] }`.
  readonly event?: Schema<Event>;
  readonly initial?: readonly NoInfer<State>[];
  // The starts: what is drawn (or listed whole, where it is few enough), which of it is taken, and the state made of it.
  readonly initialFrom?: {
    readonly schema: Schema<Drawn>;
    readonly where?: (drawn: Given<NoInfer<Drawn>>) => boolean;
    readonly state: Settled<State, (drawn: Given<NoInfer<Drawn>>) => Answered<State>>;
  };
  readonly update: Settled<State, (state: Given<State>, command: Given<Command>) => Update<NoInfer<State>, NoInfer<Command>, NoInfer<Event>>>;
}): Machine<State, Command, Event> {
  const { update, initialFrom, initial, ...rest } = definition;
  if ((initial === undefined) === (initialFrom === undefined)) throw new SpecificationError(`Machine ${name} gives exactly one of initial and initialFrom`);
  type Scope = { readonly state: State; readonly command: Command };
  const run = (scope: Scope) => {
    const answer = update(frozen(scope.state) as Given<State>, frozen(scope.command) as Given<Command>) as unknown;
    if (typeof answer === "object" && answer !== null) {
      const forms = ["state", "effects", "refused"].filter(key => (answer as Record<string, unknown>)[key] !== undefined);
      if (forms.length > 1) throw new SpecificationError(`Machine ${name} answers ${forms.join(" and ")} together: an update answers the next state, the effects that lead to it, or why it refuses`);
      const { refused } = answer as { refused?: unknown };
      if (refused !== undefined && refused !== null && (typeof refused !== "string" || refused.trim() === "")) throw new SpecificationError(`Machine ${name} refuses a command for a reason that is no text: ${JSON.stringify(refused)}`);
      if (forms[0] === "refused" && (answer as { commands?: unknown }).commands !== undefined) throw new SpecificationError(`Machine ${name} refuses a command and emits commands: a refused command does nothing`);
      if (forms[0] !== "state" && (answer as { events?: unknown }).events !== undefined) throw new SpecificationError(`Machine ${name} answers events beside ${forms[0] ?? "no state"}: events are written beside a state only`);
    }
    return answer;
  };
  const refusal = (answer: unknown): unknown => typeof answer === "object" && answer !== null && "refused" in answer ? (answer as { refused: unknown }).refused ?? null : null;
  const made = (start: unknown) => {
    if (start === undefined) throw new SpecificationError(`Machine ${name} initialFrom.state answers no state`);
    return start;
  };
  // `machine` checks a list of starts; the drawn ones are put in after it, being no states.
  const taken = (scope: Scope) => { const answer = run(scope); return refusal(answer) === null ? answer : { state: scope.state }; };
  const machine = written(name, {
    ...rest,
    ...(initialFrom === undefined ? { initial } : { initialFrom: { schema: definition.state } }),
    // What reads the states only is answered no events.
    update: () => native(definition.event === undefined ? taken : (scope: Scope) => { const { events: _events, ...answer } = taken(scope) as { events?: unknown }; return answer; }),
  } as never) as Machine<State, Command, Event>;
  return keeping({
    ...machine,
    ...(definition.event === undefined ? {} : { recording: native(taken) }),
    refusals: native((scope: Scope) => refusal(run(scope))),
    ...(initialFrom === undefined ? {} : { initialFrom: { schema: initialFrom.schema as never, build: native(({ state: drawn }: { state: never }) => {
      const given = frozen(drawn);
      return initialFrom.where === undefined || answered(`${name} initialFrom.where`, initialFrom.where(given)) ? made(initialFrom.state(given)) : undefined;
    }) } }),
  }, { update });
}

// The command of each case, by the literal that names it.
type NameOf<Command> = { [Key in keyof Command]-?: Command[Key] extends string ? (string extends Command[Key] ? never : Key) : never }[keyof Command];
type Case<Command, Tag, Key = NameOf<Command>> = Command extends unknown ? Key extends keyof Command ? Tag extends Command[Key] ? Command : never : never : never;
type Rest<State, Command> = Omit<NonNullable<Parameters<typeof specifyMachine<State, Command>>[1]>, "invariants" | "transitions" | "events" | "terminal" | "reaches" | "requires">;
export function specify<State, Command, Event = unknown>(definition: Machine<State, Command, Event>, laws: Rest<State, Command> & {
  readonly invariants?: Readonly<Record<string, (state: Given<State>) => boolean>>;
  readonly transitions?: Readonly<Record<string, (before: Given<State>, after: Given<State>) => boolean>>;
  // Laws of one step and what it records, asked of every step, one that changes nothing or is refused included.
  readonly events?: Readonly<Record<string, (step: { readonly before: Given<State>; readonly command: Given<Command>; readonly after: Given<State>; readonly events: readonly Given<Event>[] }) => boolean>>;
  // States some run must reach.
  readonly reaches?: Readonly<Record<string, (state: Given<State>) => boolean>>;
  readonly terminal?: (state: Given<State>) => boolean;
  // The states and commands in which a command is meant to change the state.
  readonly requires?: { readonly [Tag in Command[NameOf<Command>] & string]?: (state: Given<State>, command: Given<Case<Command, Tag>>) => boolean };
}): MachineSpecification<State, Command, Event> {
  const { invariants = {}, transitions = {}, events = {}, reaches = {}, requires = {}, terminal, ...rest } = laws;
  const ofState = (label: string, holds: (state: Given<State>) => boolean) => native(state => answered(label, holds(frozen(state))));
  return keeping(specifyMachine(definition, {
    ...rest,
    invariants: Object.entries(invariants).map(([name, holds]): Invariant => ({ kind: "invariant", name, holds: ofState(`Invariant ${name}`, holds) })),
    transitions: Object.entries(transitions).map(([name, holds]): Transition => ({ kind: "transition", name, holds: native(({ before, after }: { before: never; after: never }) => answered(`Transition ${name}`, holds(frozen(before), frozen(after)))) })),
    events: Object.fromEntries(Object.entries(events).map(([name, holds]) => [name, () => native((step: never) => answered(`Event law ${name}`, holds(frozen(step))))])),
    reaches: Object.entries(reaches).map(([name, holds]): Reach => ({ kind: "reach", name, holds: ofState(`Goal ${name}`, holds) })),
    requires: Object.fromEntries(Object.entries(requires as Readonly<Record<string, (state: never, command: never) => boolean>>).map(([tag, holds]) =>
      [tag, () => native(({ state, command }: { state: never; command: never }) => answered(`Precondition of ${tag}`, holds(frozen(state), frozen(command))))])),
    ...(terminal === undefined ? {} : { terminal: () => ofState("terminal", terminal) }),
  } as never), laws);
}

// Whether two values hold the same, as the search tells two states apart.
export const same = (left: unknown, right: unknown): boolean => deepEqual(withoutUndefined(left), withoutUndefined(right));

export type Members<Name extends string> = Readonly<Record<Name, boolean>>;
// `c.set` over the values themselves: the same value and the same operations, each answered at once.
export function set<const Name extends string>(names: readonly [Name, ...Name[]]) {
  const each = (holds: (name: Name) => boolean) => Object.fromEntries(names.map(name => [name, holds(name)])) as Members<Name>;
  const operations = {
    of: (...held: readonly Name[]) => each(name => held.includes(name)),
    where: each,
    members: (set: Members<Name>) => names.filter(name => set[name]),
    union: (...sets: readonly Members<Name>[]) => each(name => sets.some(set => set[name])),
    intersection: (...sets: readonly Members<Name>[]) => each(name => sets.every(set => set[name])),
    difference: (from: Members<Name>, taken: Members<Name>) => each(name => from[name] && !taken[name]),
    isEmpty: (set: Members<Name>) => !names.some(name => set[name]),
    isSubset: (part: Members<Name>, whole: Members<Name>) => names.every(name => !part[name] || whole[name]),
  };
  for (const [name, fn] of Object.entries(operations)) known(`set.${name}`, fn, names);
  return Object.assign(writtenSet(names) as unknown as Schema<Record<Name, boolean>>, operations);
}

// `c.fields`, whose fields are optional where the schema they share is.
export const fields = <const Name extends string, T>(names: readonly Name[], schema: Schema<T>) =>
  writtenFields(names, schema) as unknown as Schema<undefined extends T ? { [K in Name]?: Exclude<T, undefined> } : Record<Name, T>>;

// An object with one value for each name, `{ A: build("A"), B: build("B") }`.
export const each = <const Name extends string, Value>(names: readonly Name[], build: (name: Name) => Value): Record<Name, Value> =>
  Object.fromEntries(names.map(name => [name, build(name)])) as Record<Name, Value>;

// A type whose optional fields must be written too, as `undefined` where there is none, so leaving one out does not type-check.
export type Whole<T> = { readonly [K in keyof Required<T>]: T[K] };
// The next state written from scratch: `{ ...keep(state, ["history"]), step, tables }` holds only the fields it names, so a field neither kept nor written does not type-check,
// where `{ ...state, step }` carries it over without a word.
// A name the type does not tell (one of several, or one of a list whose length it does not tell) may be any of them, so each field it names is one that may not be there.
type OneOf<Name, All = Name> = Name extends unknown ? [All] extends [Name] ? false : true : never;
type Told<Names extends readonly unknown[]> = number extends Names["length"] ? never : { [Index in keyof Names]: true extends OneOf<Names[Index]> ? never : Names[Index] }[number];
type Kept<T, Names extends readonly (keyof T)[]> = Whole<Pick<T, Extract<Told<Names>, keyof T>>> & Partial<Pick<T, Exclude<Names[number], Told<Names>>>>;
export const keep = <T extends object, const Names extends readonly (keyof T)[]>(from: T, names: Names): Kept<T, Names> =>
  Object.fromEntries(names.filter(name => Object.hasOwn(from, name)).map(name => [name, from[name]])) as unknown as Kept<T, Names>;

known("effect", effect); known("same", same); known("each", each); known("keep", keep);
