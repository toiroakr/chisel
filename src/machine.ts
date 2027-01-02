// A single executable expression describes both production transitions and
// the graph checked by exhaustive exploration. No second model can drift from
// the code that runs. Completeness requires a finite command domain.
import { SpecificationError } from "./behavior.js";
import { EvaluationLimit } from "./exact.js";
import { childrenOf, conditionsAsBooleans, expressionOf, interpret, nodeOf } from "./model.js";
import type { Template } from "./model.js";
import { fast } from "./fast.js";
import { registerAt } from "./at-term.js";
import { spreading } from "./spread.js";
import { copyOf, isTerm, rootTerm } from "./rule.js";
import { deepEqual } from "./equal.js";
import type { Rule, TermOf } from "./rule.js";
import type { Schema } from "./schema.js";

// An effect names a write to something outside the machine and the state the machine is
// in once it has succeeded. A failure leaves the state as it was before the effect (the
// writes before it stay), unless `failure` names another state.
//
// When several runs of the machine share one state, an effect writes only the fields it changes
// from what its run last saw (or the fields `writes` names) onto the state as it is by then, and
// `ifUnchanged` makes the write apply only if nothing was written since the run read the state.
export interface Effect<State> {
  readonly kind: "effect";
  readonly name: string;
  readonly state: State;
  readonly failure?: State;
  readonly ifUnchanged?: boolean;
  readonly writes?: readonly string[];
}

// The records `effect` makes, told apart from a state or command that happens to hold `kind: "effect"`: by being one of these, and no field a user's value may carry. Kept on the global object since a specification is loaded in a module graph of its own.
const RECORDS = ((globalThis as Record<symbol, unknown>)[Symbol.for("chisel.effect.records")] ??= new WeakSet<object>()) as WeakSet<object>;
export const copiedEffectRecord = (original: object, copy: object): void => { if (RECORDS.has(original)) RECORDS.add(copy); };
export const isEffectRecord = (value: unknown): boolean => typeof value === "object" && value !== null && RECORDS.has(value);

export function effect<State>(name: string, state: Template<NoInfer<State>>, options: {
  readonly failure?: Template<NoInfer<State>>;
  readonly ifUnchanged?: boolean;
  readonly writes?: readonly string[];
} = {}): Template<Effect<State>> {
  const record = { kind: "effect", name, state,
    ...(Object.hasOwn(options, "failure") ? { failure: options.failure } : {}),
    ...(options.ifUnchanged === undefined ? {} : { ifUnchanged: options.ifUnchanged }),
    ...(options.writes === undefined ? {} : { writes: options.writes }) };
  RECORDS.add(record);
  return record as Template<Effect<State>>;
}

export type MachineCommand<State, Command> = Template<{
  // The state after the command, or, with `effects`, the state after the last of them.
  readonly state: State;
  // Each emitted command runs through this same transition function, in order.
  readonly commands?: readonly Command[];
} | {
  readonly effects: readonly Effect<State>[];
  readonly commands?: readonly Command[];
}>;

// One template of every form, not a union of templates: a chosen or bound update may answer any of them, which is a value of the union and of no member alone.
export type WrittenUpdate<State, Command, Event = unknown> = Template<{
  readonly state: State;
  readonly commands?: readonly Command[];
  // What the caller is to record of the command, for a machine that declares `event`: values of that schema, in order. Nothing is written by the machine itself.
  readonly events?: readonly Event[];
} | {
  readonly effects: readonly Effect<State>[];
  readonly commands?: readonly Command[];
} | {
  // The command is refused, for the reason written: the state stays as it was, and nothing is performed or emitted.
  // Read in the state and the command it refuses, so it may name them: `c.concat("only an open order is paid, and this one is ", state.status)`.
  readonly refused: string;
}>;

export interface Machine<State, Command, Event = unknown> {
  readonly kind: "machine";
  readonly name: string;
  readonly description?: string;
  readonly state: Schema<State>;
  readonly command: Schema<Command>;
  // What a command records, where the machine says so.
  readonly event?: Schema<Event>;
  // The listed starts; empty for a machine that gives `initialFrom` instead.
  readonly initial: readonly State[];
  // A start drawn from a schema, kept as the condition the starts must meet (`where`, written over a term of the state).
  readonly initialFrom?: { readonly schema: Schema<State>; readonly where?: unknown; readonly derive?: Readonly<Record<string, unknown>>;
    // The state made of a drawn value of `schema`, which is then no state itself (`plain.ts`); undefined where the drawn value is no start.
    readonly build?: unknown };
  readonly update: MachineCommand<State, Command>;
  // `update` with the events written beside each state; absent where it writes none. The analyses of the state read `update`, and what runs the machine reads this one.
  readonly recording?: unknown;
  // The choices of `update` with the reason written where it refuses the command and null elsewhere; absent where it refuses none. `update` itself leaves the state as it was there.
  readonly refusals?: unknown;
}

// An update refuses a command by writing `{ refused: "why" }` in place of a state. Every analysis reads `update`, where that is a command that leaves the state as it was; the reasons stand apart, in the same choices.
function refusalsOf(name: string, written: unknown, state: unknown): { readonly update: unknown; readonly refusals: unknown } {
  const read = (template: unknown): { readonly update: unknown; readonly refusals: unknown } => {
    const node = nodeOf(template);
    if (node?.kind === "choose") {
      const yes = read(node.yes), no = read(node.no);
      if (yes.refusals === null && no.refusals === null) return { update: template, refusals: null };
      return { update: expressionOf({ ...node, yes: yes.update, no: no.update }), refusals: expressionOf({ ...node, yes: yes.refusals, no: no.refusals }) };
    }
    if (node?.kind === "bind") {
      const body = read(node.body);
      if (body.refusals === null) return { update: template, refusals: null };
      return { update: expressionOf({ ...node, body: body.update }), refusals: expressionOf({ ...node, body: body.refusals }) };
    }
    if (node !== undefined || typeof template !== "object" || template === null || isTerm(template) || !Object.hasOwn(template, "refused")) return { update: template, refusals: null };
    const { refused, ...rest } = template as { refused: unknown };
    if (hasCall(refused)) throw new SpecificationError(`Machine ${name} cannot call external dependencies in the reason it refuses a command for`);
    if (nodeOf(refused) === undefined && !isTerm(refused) && (typeof refused !== "string" || refused.trim() === "")) throw new SpecificationError(`Machine ${name} refuses a command without saying why: write the reason as a text, { refused: "already shipped" }, or an expression that answers one`);
    if (Object.keys(rest).length > 0) throw new SpecificationError(`Machine ${name} refuses a command (${refused}) and writes ${Object.keys(rest).join(", ")} beside it: a refused command leaves the state as it was and does nothing else`);
    return { update: { state }, refusals: refused };
  };
  return read(written);
}

// The update as the analyses of the state read it: the same choices, with no events beside the states. The template itself where it writes none.
function withoutEvents(name: string, template: unknown): unknown {
  const node = nodeOf(template);
  if (node?.kind === "choose") {
    const yes = withoutEvents(name, node.yes), no = withoutEvents(name, node.no);
    return yes === node.yes && no === node.no ? template : expressionOf({ ...node, yes, no });
  }
  if (node?.kind === "bind") {
    const body = withoutEvents(name, node.body);
    return body === node.body ? template : expressionOf({ ...node, body });
  }
  if (node !== undefined || typeof template !== "object" || template === null || isTerm(template) || !Object.hasOwn(template, "events")) return template;
  const { events: _events, ...rest } = template as { events: unknown };
  if (Object.hasOwn(rest, "effects")) throw new SpecificationError(`Machine ${name} writes events beside effects: which of the effects succeed decides what happened, so events are written beside a state only`);
  return rest;
}

// The machine with another update in place of its own, `written` with its events: what a mutant is.
export function withUpdate<M extends { readonly name?: string; readonly update: unknown; readonly recording?: unknown }>(machine: M, written: unknown): M {
  const update = withoutEvents(machine.name ?? "", written), { recording: _recording, ...rest } = machine;
  return { ...rest, update, ...(update === written ? {} : { recording: written }) } as unknown as M;
}

// The state and the command are the ones the schemas declare, never what the starts or the update happen to write. TypeScript reads a callback's result against
// its expected type as that type stands, so `update` and `derive` are typed through a conditional type, which is resolved to the schemas' types before the callback is read:
// `{ status: "paid" }` is then a value of an enum field and not a `string`.
type Settled<State, Written> = unknown extends State ? Written : Written;
export function machine<State, Command, Event = unknown>(name: string, definition: {
  // What the machine is, drawn as the title of its state diagram and written under its heading by `chisel docs`.
  readonly description?: string;
  readonly state: Schema<State>;
  readonly command: Schema<Command>;
  // What a command records (a row of a history, the lines of a journal entry): the update then writes `{ state, events: [...] }`, and `decideMachine` answers them for the caller to store.
  readonly event?: Schema<Event>;
  readonly initial?: readonly NoInfer<State>[];
  // The start as a schema and an optional constraint instead of a list: the machine is simulated from a start drawn at random and checked
  // over every start the schema holds when they are few enough (`domainLimit`). A machine gives `initial` or `initialFrom`, never both.
  // `derive` names fields of the state that are computed from the drawn ones instead of drawn (`derive: { tables: s => s.h.$at(s.cp) }`): `schema` stays the whole state, the
  // derived fields are left out of the draw and of the candidate count, each is set from the drawn fields, and `where` is checked on the full start.
  readonly initialFrom?: { readonly schema: Schema<State>; readonly where?: (state: TermOf<State>) => unknown; readonly derive?: Settled<State, { readonly [K in keyof State]?: (drawn: TermOf<State>) => Template<State[K]> }> };
  readonly update: Settled<State, (state: TermOf<State>, command: TermOf<Command>) => WrittenUpdate<State, Command, Event>>;
}): Machine<State, Command, Event> {
  registerAt();
  if (Object.hasOwn(definition, "invariants") || Object.hasOwn(definition, "transitions")) {
    throw new SpecificationError(`Machine ${name} verification properties belong in a separate specifyMachine declaration`);
  }
  if (definition.description !== undefined && definition.description.trim().length === 0) throw new SpecificationError(`${name}: description must be a non-empty string`);
  if ((definition.initial === undefined) === (definition.initialFrom === undefined)) throw new SpecificationError(`Machine ${name} gives exactly one of initial and initialFrom`);
  if (definition.initial?.length === 0) throw new SpecificationError(`Machine ${name} starts from no state`);
  const initial = (definition.initial ?? []).map((value, index) => parse(definition.state, value, `Initial state ${index + 1}`));
  const spreads = spreading(`Machine ${name}`);
  const stateFields = spreads.of("state", "its state", definition.state);
  const { update: taken, refusals } = refusalsOf(name, conditionsAsBooleans(definition.update(rootTerm<State>("state", stateFields), rootTerm<Command>("command", spreads.of("command", "its command", definition.command))), copiedEffectRecord), rootTerm<State>("state")) as { readonly update: unknown; readonly refusals: unknown };
  const update = withoutEvents(name, taken) as MachineCommand<State, Command>;
  if (update !== taken && definition.event === undefined) throw new SpecificationError(`Machine ${name} writes events but declares no event: give the schema of one, event: c.variants(...)`);
  if (!update || (!nodeOf(update) && !Object.hasOwn(update, "state") && !Object.hasOwn(update, "effects"))) throw new SpecificationError(`Machine ${name} must return a state`);
  if (hasCall(taken)) throw new SpecificationError(`Machine ${name} cannot call external dependencies in a transition`);
  const from = definition.initialFrom;
  const where = from?.where?.(rootTerm<State>("state"));
  if (from?.where !== undefined && where === undefined) throw new SpecificationError(`Machine ${name} initialFrom.where must return a condition`);
  const derive = from?.derive === undefined ? undefined : Object.fromEntries(Object.entries(from.derive).map(([key, build]) => {
    if (!Object.hasOwn((from.schema as { shape?: object }).shape ?? {}, key)) throw new SpecificationError(`Machine ${name} initialFrom.derive names ${key}, which the schema does not declare as a field`);
    return [key, conditionsAsBooleans((build as (drawn: unknown) => unknown)(rootTerm<State>("state", spreads.of("state", "its state", from.schema))))];
  }));
  spreads.written();
  if (derive !== undefined && Object.keys(derive).length === 0) throw new SpecificationError(`Machine ${name} initialFrom.derive names no field`);
  return { kind: "machine", name, ...definition.description === undefined ? {} : { description: definition.description }, state: definition.state, command: definition.command, ...definition.event === undefined ? {} : { event: definition.event }, initial, ...from === undefined ? {} : { initialFrom: { schema: from.schema, ...where === undefined ? {} : { where }, ...derive === undefined ? {} : { derive } } }, update, ...update === taken ? {} : { recording: taken }, ...refusals === null ? {} : { refusals } };
}

export function isMachine(value: unknown): value is Machine<unknown, unknown> {
  if (typeof value !== "object" || value === null) return false;
  const candidate = value as Partial<Machine<unknown, unknown>>;
  return candidate.kind === "machine" && typeof candidate.name === "string" &&
    typeof candidate.state?.parse === "function" && typeof candidate.command?.parse === "function" &&
    Array.isArray(candidate.initial) && candidate.update !== undefined;
}

function hasCall(value: unknown): boolean {
  if (nodeOf(value)?.kind === "call") return true;
  return childrenOf(value).some(hasCall);
}

function parse<T>(schema: Schema<T>, value: unknown, context: string): T {
  const result = schema.parse(value);
  if (!result.success) throw new SpecificationError(`${context}: ${result.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
  return result.value;
}

export interface PerformedEffect {
  readonly name: string;
  readonly outcome: "succeeded" | "failed";
}

export interface MachineStep<State, Command, Event = unknown> {
  readonly command: Command;
  readonly before: State;
  readonly after: State;
  // Present when the command declared effects: the ones it ran. A command that stopped at a failed effect ends with a failed entry; one the process died in has `died`.
  readonly performed?: readonly PerformedEffect[];
  // Present when the process died in the command, after this many of its effects.
  readonly died?: { readonly after: number };
  // Present when the update refused the command, with the reason it wrote: `after` is then `before`.
  readonly refused?: string;
  // Present when the command wrote events to record, in order.
  readonly events?: readonly Event[];
}

export interface MachineExecution<State, Command, Event = unknown> {
  readonly state: State;
  readonly steps: readonly MachineStep<State, Command, Event>[];
}

export class MachineFailure<State, Command> extends SpecificationError {
  constructor(message: string, readonly steps: readonly MachineStep<State, Command>[]) { super(message); }
}

export class MachineLimitError<State = unknown, Command = unknown> extends SpecificationError {
  constructor(message: string, readonly steps: readonly MachineStep<State, Command>[] = []) { super(message); }
}

// Evaluates the same expression used by the verification tools. Emissions are internal
// commands, not I/O. The caller decides when and where to persist the result.
// `fails` says whether an effect fails and `dies` whether the process dies at a point of a
// command with effects (before the first, and after each); by default neither happens, since
// an effect is something the caller performs and this function only follows the machine.
export function runMachine<State, Command, Event = unknown>(definition: Machine<State, Command, Event>, state: NoInfer<State>, command: NoInfer<Command>,
  options: {
    readonly maxCommands?: number;
    readonly fails?: (effect: { readonly name: string; readonly index: number; readonly command: Command }) => boolean;
    readonly dies?: (point: { readonly completed: number; readonly command: Command }) => boolean;
    // The state is the value a schema parse answered (one the search took from an earlier step), so it is not parsed again.
    readonly parsed?: boolean;
  } = {}): MachineExecution<State, Command, Event> {
  const run = follow(definition, state, command, positiveLimit(options.maxCommands, 1000, "maxCommands"), options.parsed === true);
  let next = run.next();
  while (!next.done) {
    const point = next.value;
    let answer: boolean | EffectAnswer;
    try {
      answer = point.kind === "dies"
        ? options.dies?.({ completed: point.completed, command: point.command }) === true
        : { failed: options.fails?.({ name: point.name, index: point.index, command: point.command }) === true };
    } catch (error) {
      // Thrown back into the run so it is read as any other failure of the command, with the steps already run.
      next = run.throw(error);
      continue;
    }
    next = run.next(answer);
  }
  return next.value;
}

export type MachineDecision<State, Command, Event = unknown> =
  | { readonly accepted: true; readonly state: State; readonly events: readonly Event[]; readonly steps: readonly MachineStep<State, Command, Event>[] }
  | { readonly accepted: false; readonly reason: string };

// Whether the machine takes a command, for code that asks before it writes: the state to write and the events to record (those of the commands it emits after its own), or the reason the update refuses the command for.
// It performs nothing, so a command that performs effects is not answered here: which of them succeed decides the state it ends in.
export function decideMachine<State, Command, Event = unknown>(definition: Machine<State, Command, Event>, state: NoInfer<State>, command: NoInfer<Command>,
  options: { readonly maxCommands?: number } = {}): MachineDecision<State, Command, Event> {
  const { state: next, steps } = runMachine(definition, state, command, options);
  const refused = steps[0]!.refused;
  if (refused !== undefined) return { accepted: false, reason: refused };
  if (steps.some(step => step.performed !== undefined && step.performed.length > 0)) throw new SpecificationError(`Machine ${definition.name} performs effects for this command, so the state it ends in depends on them: run it with driveMachine`);
  return { accepted: true, state: next, events: steps.flatMap(step => step.events ?? []), steps };
}

// An effect as `driveMachine` hands it to `perform`: its name, its place among the command's
// effects, the command, and the state before it and the state it is to leave.
export interface EffectToPerform<State, Command> {
  readonly name: string;
  readonly index: number;
  readonly command: Command;
  readonly before: State;
  readonly after: State;
}

export interface EffectFailure<Command> {
  readonly name: string;
  readonly index: number;
  readonly command: Command;
  readonly error: unknown;
}

export interface DrivenExecution<State, Command, Event = unknown> extends MachineExecution<State, Command, Event> {
  // The effects whose `perform` threw or rejected, in order. Each one stopped its command.
  readonly failures: readonly EffectFailure<Command>[];
}

// Runs the machine in production: the same transition expression `runMachine` and the checks
// follow decides every next effect, and `perform` carries it out. An effect whose `perform`
// returns succeeded (and may hand back commands it observed, which run after the commands the
// transition emits, as every command does); one whose `perform` throws or rejects failed, which
// ends its command in the effect's failure state exactly as `runMachine` with `fails` does.
export async function driveMachine<State, Command, Event = unknown>(definition: Machine<State, Command, Event>, state: NoInfer<State>, command: NoInfer<Command>,
  options: {
    readonly perform: (effect: EffectToPerform<State, Command>) => Promise<void | { readonly commands?: readonly Command[] }> | void | { readonly commands?: readonly Command[] };
    readonly maxCommands?: number;
  }): Promise<DrivenExecution<State, Command, Event>> {
  const run = follow(definition, state, command, positiveLimit(options.maxCommands, 1000, "maxCommands"));
  const failures: EffectFailure<Command>[] = [];
  let next = run.next();
  while (!next.done) {
    const point = next.value;
    if (point.kind === "dies") { next = run.next(false); continue; }
    let answer: EffectAnswer;
    try {
      const performed = await options.perform({ name: point.name, index: point.index, command: copyOf(point.command), before: copyOf(point.before), after: copyOf(point.after) });
      answer = { failed: false, ...(performed && performed.commands !== undefined ? { commands: performed.commands } : {}) };
    } catch (error) {
      failures.push({ name: point.name, index: point.index, command: point.command, error });
      answer = { failed: true };
    }
    next = run.next(answer);
  }
  return { ...next.value, failures };
}

interface EffectAnswer {
  readonly failed: boolean;
  readonly commands?: readonly unknown[];
}

type Point<State, Command> =
  | { readonly kind: "dies"; readonly completed: number; readonly command: Command }
  | { readonly kind: "effect"; readonly name: string; readonly index: number; readonly command: Command; readonly before: State; readonly after: State };

// The one loop every way of running a machine shares: it stops at each point where the process
// may die and at each effect, and the caller answers whether it died or the effect failed.
function* follow<State, Command, Event>(definition: Machine<State, Command, Event>, state: State, command: Command, maxCommands: number, parsed = false):
  Generator<Point<State, Command>, MachineExecution<State, Command, Event>, boolean | EffectAnswer> {
  let current = parsed ? state : parse(definition.state, state, "Current state");
  const pending: unknown[] = [command];
  const steps: MachineStep<State, Command, Event>[] = [];
  while (pending.length > 0) {
    if (steps.length === maxCommands) throw new MachineLimitError(`Machine ${definition.name} exceeded ${maxCommands} commands`, [...steps]);
    try {
      const input = parse(definition.command, pending.shift(), "Command");
      const output = interpret(definition.recording ?? definition.update, { state: current, command: input }) as { state?: unknown; effects?: unknown; commands?: unknown; events?: unknown };
      if (output === null || typeof output !== "object" || (!Object.hasOwn(output, "state") && !Object.hasOwn(output, "effects"))) {
        throw new SpecificationError("A machine transition must return a state");
      }
      let recorded: Event[] = [];
      if (output.events !== undefined) {
        if (definition.event === undefined) throw new SpecificationError(`Machine ${definition.name} writes events but declares no event`);
        if (Object.hasOwn(output, "effects")) throw new SpecificationError("Events are written beside a state, not beside effects");
        if (!Array.isArray(output.events)) throw new SpecificationError("Events must be an array");
        recorded = output.events.map((value: unknown, index) => parse(definition.event!, value, `Event ${index + 1}`));
      }
      let next: State;
      let performed: PerformedEffect[] | undefined;
      let stopped = false;
      let died: { after: number } | undefined;
      const observed: unknown[] = [];
      const emittedBy = (): unknown[] => {
        const emitted = output.commands === undefined ? [] : output.commands;
        if (!Array.isArray(emitted)) throw new SpecificationError("Emitted commands must be an array");
        return emitted.map((value: unknown) => parse(definition.command, value, "Emitted command"));
      };
      let emittedCommands: unknown[] = [];
      if (Object.hasOwn(output, "effects")) {
        // The whole transition is read against the schemas before the first effect is performed, so
        // a refused one never leaves an effect done behind a command or a later effect that fails.
        emittedCommands = emittedBy();
        if (!Array.isArray(output.effects)) throw new SpecificationError("Effects must be an array");
        next = current;
        performed = [];
        const declaredEffects = output.effects.map(item => parseEffect(definition.state, item));
        for (const [index, declared] of declaredEffects.entries()) {
          if ((yield { kind: "dies", completed: index, command: input }) === true) { died = { after: index }; stopped = true; break; }
          const answer = (yield { kind: "effect", name: declared.name, index, command: input, before: next, after: declared.state }) as EffectAnswer;
          if (answer.failed) {
            performed.push({ name: declared.name, outcome: "failed" });
            if (Object.hasOwn(declared, "failure")) next = declared.failure as State;
            stopped = true;
            break;
          }
          next = declared.state;
          performed.push({ name: declared.name, outcome: "succeeded" });
          if (answer.commands !== undefined) observed.push(...answer.commands);
        }
        if (!stopped && declaredEffects.length > 0 && (yield { kind: "dies", completed: declaredEffects.length, command: input }) === true) { died = { after: declaredEffects.length }; stopped = true; }
      } else next = parsed && fast.same?.(output.state, current) ? current : parse(definition.state, output.state, `Command ${steps.length + 1} next state`);
      // A mutant or a caller may hold an update that no longer refuses where the reasons say, so a step that did something is no refusal.
      const refused = definition.refusals === undefined || performed !== undefined || recorded.length > 0 || !(next === current || deepEqual(next, current)) ? null
        : interpret(definition.refusals, { state: current, command: input });
      if (refused !== null && (typeof refused !== "string" || refused.trim() === "")) throw new SpecificationError(`Machine ${definition.name} refuses a command for a reason that is no text: ${JSON.stringify(refused)}`);
      steps.push({ command: input, before: current, after: next, ...(refused === null ? {} : { refused }), ...(recorded.length === 0 ? {} : { events: recorded }), ...(performed === undefined ? {} : { performed }), ...(died === undefined ? {} : { died }) });
      if (died !== undefined) pending.length = 0;
      if (performed === undefined) emittedCommands = emittedBy();
      const observedCommands = (died === undefined ? observed : []).map((value: unknown) => parse(definition.command, value, "Emitted command"));
      const validated = [...(stopped ? [] : emittedCommands), ...observedCommands];
      current = next;
      pending.push(...validated);
    } catch (error) {
      if (error instanceof EvaluationLimit) throw new MachineLimitError(error.message, [...steps]);
      throw new MachineFailure<State, Command>(error instanceof Error ? error.message : String(error), steps);
    }
  }
  return { state: current, steps };
}

interface EvaluatedEffect<State> {
  readonly name: string;
  readonly state: State;
  readonly failure?: State;
  readonly ifUnchanged: boolean;
  readonly writes?: readonly string[];
}

// Every runner accepts or rejects the entire plan before performing its first write.
function parseEffect<State>(schema: Schema<State>, item: unknown): EvaluatedEffect<State> {
  const declared = item as { name?: unknown; state?: unknown; failure?: unknown; ifUnchanged?: unknown; writes?: unknown } | null;
  if (declared === null || typeof declared !== "object" || typeof declared.name !== "string") throw new SpecificationError("An effect must name itself");
  if (declared.ifUnchanged !== undefined && typeof declared.ifUnchanged !== "boolean") throw new SpecificationError(`Effect ${declared.name}: ifUnchanged must be a boolean`);
  if (declared.writes !== undefined && (!Array.isArray(declared.writes) || declared.writes.some(item => typeof item !== "string"))) {
    throw new SpecificationError(`Effect ${declared.name}: writes must be a list of field names`);
  }
  return { name: declared.name, state: parse(schema, declared.state, `Effect ${declared.name} state`),
    ...(Object.hasOwn(declared, "failure") ? { failure: parse(schema, declared.failure, `Effect ${declared.name} failure state`) } : {}),
    ifUnchanged: declared.ifUnchanged === true,
    ...(declared.writes === undefined ? {} : { writes: declared.writes as string[] }) };
}

export interface EvaluatedCommand<State, Command> {
  readonly effects?: readonly EvaluatedEffect<State>[];
  // The state after a command that declared a state instead of effects.
  readonly state?: State;
  readonly commands: readonly Command[];
}

// What a command does in a state, read once and checked against the schemas.
export function evaluateCommand<State, Command>(definition: Machine<State, Command>, state: State, command: Command): EvaluatedCommand<State, Command> {
  const output = interpret(definition.update, { state, command }) as { state?: unknown; effects?: unknown; commands?: unknown };
  if (output === null || typeof output !== "object" || (!Object.hasOwn(output, "state") && !Object.hasOwn(output, "effects"))) {
    throw new SpecificationError("A machine transition must return a state");
  }
  const emitted = output.commands === undefined ? [] : output.commands;
  if (!Array.isArray(emitted)) throw new SpecificationError("Emitted commands must be an array");
  const commands = emitted.map((value: unknown) => parse(definition.command, value, "Emitted command"));
  if (!Object.hasOwn(output, "effects")) return { state: parse(definition.state, output.state, "Next state"), commands };
  if (!Array.isArray(output.effects)) throw new SpecificationError("Effects must be an array");
  const effects = output.effects.map(item => parseEffect(definition.state, item));
  return { effects, commands };
}

export interface MachineOutcome<State, Command> {
  readonly result?: MachineExecution<State, Command>;
  readonly error?: unknown;
}

// Every way a command can end when each effect it runs may succeed or fail (and, with `crashes`,
// the process may die before the first effect and after each one), found by replaying the run
// with each choice taken the other way once.
export function runMachineOutcomes<State, Command>(definition: Machine<State, Command>, state: NoInfer<State>, command: NoInfer<Command>,
  options: { readonly maxCommands?: number; readonly maxOutcomes?: number; readonly crashes?: boolean; readonly parsed?: boolean } = {}): MachineOutcome<State, Command>[] {
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const outcomes: MachineOutcome<State, Command>[] = [];
  const tapes: boolean[][] = [[]];
  for (let next = 0; next < tapes.length; next++) {
    const tape = tapes[next]!;
    if (outcomes.length === maxOutcomes) {
      outcomes.push({ error: new MachineLimitError(`Machine ${definition.name} exceeded ${maxOutcomes} outcomes for one command`) });
      break;
    }
    const decided = tape;
    let evaluated = 0;
    const choose = () => {
      const choice = evaluated++;
      if (choice < decided.length) return decided[choice]!;
      tapes.push([...decided, ...Array.from({ length: choice - decided.length }, () => false), true]);
      return false;
    };
    const { crashes, ...limits } = options;
    try { outcomes.push({ result: runMachine(definition, state, command, { ...limits, fails: choose, ...(crashes ? { dies: choose } : {}) }) }); }
    catch (error) { outcomes.push({ error }); }
  }
  return outcomes;
}

export function positiveLimit(value: number | undefined, fallback: number, name: string): number {
  const result = value ?? fallback;
  if (!Number.isSafeInteger(result) || result < 1) throw new SpecificationError(`${name} must be a positive safe integer`);
  return result;
}

