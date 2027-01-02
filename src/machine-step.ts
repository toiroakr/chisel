// A machine's update read once for each command, for the search of `checkMachine`: what the command holds is known, so the choices that turn on it are made here
// and what is left reads the state alone. A search asks every command of every state, and most answer "leave the state as it is" after a comparison or two.
// Anything this does not read (a call, a quantity that is no safe integer, a value that fails its schema) answers `undefined`, and the search then runs
// the command as `runMachine` does, which also words every error and every law a step breaks.
import { snapshotValue } from "./data.js";
import { atom, nodeOf, operate, evaluate } from "./model.js";
import { compared, orderOf } from "./machine-fast.js";
import { fieldOf, isTerm, measured, relationHolds, termData } from "./rule.js";
import type { LinearTermData, Measure, PositionTermData, Rule, TermData } from "./rule.js";
import { int, rational } from "./schema.js";
import type { Schema } from "./schema.js";
import { elementType, eitherOf, fieldType, fits, narrowed, schemaIs } from "./machine-types.js";
import type { Type } from "./machine-types.js";
import { stepLimitOf } from "./step-limit.js";

type AnySchema = Schema<unknown>;
type Frame = unknown[];
type Run = (frame: Frame) => unknown;
type Test = (frame: Frame) => boolean;
// What a template comes to: a value known already, or one read from the frame.
type Value = ({ readonly value: unknown } | { readonly run: Run }) & { readonly type?: Type };
type Truth = boolean | Test;
// Where a name leads: a value known already, or a place in a slot of the frame, with what is known of the value there (`machine-types.ts`).
type Place = ({ readonly value: unknown } | { readonly slot: number; readonly path: readonly string[] }) & { readonly type?: Type };
interface Reading {
  readonly names: ReadonlyMap<string, Place>;
  // What a path that starts with no name above reads, for a law written over the state itself.
  readonly self?: Place;
}

// Thrown while a template is read or run, where only the general path answers.
const NOT_READ = new Error("not read by the compiled step");
const refuse = (): never => { throw NOT_READ; };

// As many nodes as the general path takes steps: a template within it runs out of no budget there, so the two answer alike (`stepLimitOf`).
// All programs of one search together, so a machine with many commands and an update that does not turn on them is left to the general path.
const NODE_LIMIT = 2_000_000;

class Reader {
  constructor(private readonly limit: number) {}
  slots = 0;
  nodes = 0;
  // The steps the general path takes through what was read since the last branch or walk, charged as a run enters it, so the two run out of budget alike.
  cost = 0;
  spent = 0;

  // Whether anything read so far is a place of what the program is given, rather than a value or a local.
  given = false;

  private count(): void { this.cost++; if (++this.nodes > this.limit) refuse(); }
  spend(steps: number): void { if ((this.spent += steps) > this.limit) refuse(); }
  // Reads a part a run may skip or repeat, and answers what one run of it costs beside it.
  private apart<T>(read: () => T): { readonly part: T; readonly cost: number } {
    const before = this.cost;
    this.cost = 0;
    const part = read(), { cost } = this;
    this.cost = before;
    return { part, cost };
  }
  slot(): number { return this.slots++; }

  private placeOf(path: readonly string[], reading: Reading): { readonly place: Place; readonly rest: readonly string[] } {
    const named = path.length === 0 ? undefined : reading.names.get(path[0]!);
    if (named !== undefined) {
      if (!path[0]!.startsWith("#")) this.given = true;
      return { place: named, rest: path.slice(1) };
    }
    if (reading.self === undefined || path[0]?.startsWith("#")) return refuse();
    this.given = true;
    return { place: reading.self, rest: path };
  }

  private position(path: readonly string[], measure: Measure, reading: Reading): Value {
    const { place, rest } = this.placeOf(path, reading);
    const read = (from: unknown, keys: readonly string[]) => {
      let found = from;
      for (const key of keys) found = fieldOf(found, key);
      return found === undefined || measure === "value" ? found : measured(found, measure);
    };
    const below = rest.reduce(fieldType, place.type);
    const type: Type | undefined = measure === "value" ? below : below !== undefined && measure === "length" ? { kind: "integer" } : undefined;
    const typed = type === undefined ? {} : { type };
    if ("value" in place) return { value: read(place.value, rest), ...typed };
    const { slot } = place, keys = [...place.path, ...rest];
    if (measure === "value") {
      if (keys.length === 0) return { run: frame => frame[slot], ...typed };
      // A field its type declares is there, on an object the schema made, so it is read without asking.
      if (type !== undefined && keys.length === 1) { const [key] = keys as [string]; return { run: frame => (frame[slot] as Record<string, unknown>)[key], type }; }
      if (type !== undefined && keys.length === 2) { const [key, inner] = keys as [string, string]; return { run: frame => ((frame[slot] as Record<string, unknown>)[key] as Record<string, unknown>)[inner], type }; }
      if (keys.length === 1) { const [key] = keys as [string]; return { run: frame => fieldOf(frame[slot], key) }; }
    }
    return { run: frame => read(frame[slot], keys), ...typed };
  }

  private linear(data: LinearTermData, reading: Reading): Value {
    const { constant } = data;
    if (typeof constant !== "number" || !Number.isSafeInteger(constant)) return refuse();
    const values = data.parts.map(part => this.position(part.path, part.measure, reading));
    const parts = data.parts.map((part, index) => ({ read: this.run(values[index]!), coefficient: part.coefficient }));
    return { ...values.every(value => value.type !== undefined) ? { type: { kind: "integer" } as const } : {}, run: frame => {
      let total = constant;
      for (const { read, coefficient } of parts) {
        const found = read(frame);
        if (found === undefined) return undefined;
        const by = typeof found === "number" ? found * coefficient : NaN;
        total += by;
        if (!Number.isSafeInteger(found) || !Number.isSafeInteger(by) || !Number.isSafeInteger(total)) refuse();
      }
      return total === 0 ? 0 : total;
    } };
  }

  private term(data: TermData, reading: Reading): Value {
    if (data.kind === "position") return this.position(data.path, data.measure, reading);
    if (data.kind === "linear") return this.linear(data, reading);
    const list = this.run(this.position(data.list, "value", reading));
    const index = this.run(data.index.kind === "linear" ? this.linear(data.index, reading) : this.position((data.index as PositionTermData).path, data.index.measure, reading));
    const { rest, measure } = data;
    return { run: frame => {
      const items = list(frame), at = index(frame);
      if (!Array.isArray(items) || typeof at !== "number" || !Number.isInteger(at) || at < 0 || at >= items.length) return undefined;
      let found: unknown = items[at];
      for (const key of rest) found = fieldOf(found, key);
      return found === undefined || measure === "value" ? found : measured(found, measure);
    } };
  }

  run(value: Value): Run {
    if ("run" in value) return value.run;
    const known = value.value;
    return () => known;
  }
  private operand(value: unknown, reading: Reading): Value {
    return isTerm(value) ? this.term(termData(value), reading) : { value };
  }

  truth(rule: Rule, reading: Reading): Truth {
    switch (rule.kind) {
      case "and":
      case "or": {
        // The parts are asked in order and the first that settles it ends the reading, so a part known to settle it drops the ones after it only.
        const settles = rule.kind === "or";
        const parts: Test[] = [];
        for (const item of rule.rules) {
          const part = this.truth(item, reading);
          if (typeof part === "function") { parts.push(part); continue; }
          if (part !== settles) continue;
          if (parts.length === 0) return settles;
          parts.push(() => settles);
          break;
        }
        if (parts.length === 0) return !settles;
        if (parts.length === 1) return parts[0]!;
        return frame => { for (const part of parts) if (part(frame) === settles) return settles; return !settles; };
      }
      case "not": {
        const inner = this.truth(rule.rule, reading);
        return typeof inner === "function" ? frame => !inner(frame) : !inner;
      }
      case "compare": {
        const left = this.operand(rule.left, reading), right = this.operand(rule.right, reading), { operator } = rule;
        if ("value" in left && "value" in right) return compared(operator, left.value, right.value);
        // The commonest comparison, a text of the state with a written one.
        if ("run" in left && "value" in right && typeof right.value === "string" && (operator === "==" || operator === "!=")) {
          const read = left.run, text = right.value, wanted = operator === "==";
          return frame => {
            const found = read(frame);
            if (found === undefined) return true;
            return (found === text || (typeof found === "string" ? orderOf(found, text) === 0 : compared("==", found, text))) === wanted;
          };
        }
        const a = this.run(left), b = this.run(right);
        return frame => compared(operator, a(frame), b(frame));
      }
      case "relation": {
        const subject = this.run(this.operand(rule.subject, reading)), other = this.run(this.operand(rule.other, reading)), { relation } = rule;
        return frame => {
          const a = subject(frame), b = other(frame);
          return a === undefined || b === undefined || relationHolds(relation, a, b);
        };
      }
      case "all":
      case "any": {
        const of = this.operand(rule.of, reading), slot = this.slot(), whole = rule.kind === "all";
        const each = this.truth(rule.each, { ...reading, names: new Map(reading.names).set(rule.element, { slot, path: [] }) });
        const list = this.run(of);
        return frame => {
          const elements = list(frame);
          if (!Array.isArray(elements)) return whole;
          for (const element of elements) {
            frame[slot] = element;
            if ((typeof each === "function" ? each(frame) : each) !== whole) return !whole;
          }
          return whole;
        };
      }
      default: return refuse();
    }
  }

  // Where a term reads a value parsed with this very schema already, as a state's own field was: parsing it again answers it again.
  private parsedAs(value: unknown, schema: AnySchema, reading: Reading): Place | undefined {
    if (!isTerm(value)) return undefined;
    const data = termData(value);
    if (data.kind !== "position" || data.measure !== "value") return undefined;
    const { place, rest } = this.placeOf(data.path, reading);
    if ("value" in place) return undefined;
    const type = rest.reduce(fieldType, place.type);
    return type !== undefined && schemaIs(type, schema) ? { slot: place.slot, path: [...place.path, ...rest], type } : undefined;
  }
  // The value as `schema` parses it. One whose type shows that parsing it answers the same is not parsed: a walk writes the same few shapes again and again.
  private taking(schema: AnySchema, { type }: { readonly type?: Type }, run: Run): Run {
    if (type !== undefined && fits(type, schema)) return run;
    return frame => {
      const result = schema.parse(run(frame));
      return result.success ? snapshotValue(result.value) : refuse();
    };
  }
  private bound(schema: AnySchema, value: unknown, reading: Reading): { readonly place: Place; readonly before?: (frame: Frame) => void } {
    const already = this.parsedAs(value, schema, reading);
    if (already !== undefined) { this.count(); return { place: already }; }
    const read = this.read(value, reading), type: Type = { schema };
    if ("value" in read) return { place: { value: this.taking(schema, {}, () => read.value)([]), type } };
    const slot = this.slot(), run = this.taking(schema, read, read.run);
    return { place: { slot, path: [], type }, before: frame => { frame[slot] = run(frame); } };
  }
  // What each branch of a choice knows of a sum whose case the condition asks for, as `matchValue` writes it.
  private cases(condition: Rule, reading: Reading, held: boolean): Reading {
    if (condition.kind !== "compare" || condition.operator !== "==" || typeof condition.right !== "string" || !isTerm(condition.left)) return reading;
    const data = termData(condition.left);
    if (data.kind !== "position" || data.measure !== "value" || data.path.length !== 2) return reading;
    const [name, key] = data.path as [string, string], place = reading.names.get(name);
    const type = place?.type === undefined ? undefined : narrowed(place.type, key, condition.right, held);
    return type === undefined ? reading : { ...reading, names: new Map(reading.names).set(name, { ...place!, type }) };
  }

  read(value: unknown, reading: Reading): Value {
    this.count();
    if (isTerm(value)) return this.term(termData(value), reading);
    const node = nodeOf(value);
    if (node?.kind === "bind") {
      const { place, before } = this.bound(node.schema, node.value, reading);
      const body = this.read(node.body, { ...reading, names: new Map(reading.names).set(node.name, place) });
      if (before === undefined) return body;
      const run = this.run(body);
      return { run: frame => { before(frame); return run(frame); }, ...typeOf(body) };
    }
    if (node?.kind === "choose") {
      const condition = this.truth(node.condition, reading);
      if (typeof condition === "boolean") return this.read(condition ? node.yes : node.no, reading);
      const yes = this.apart(() => this.read(node.yes, this.cases(node.condition, reading, true)));
      const no = this.apart(() => this.read(node.no, this.cases(node.condition, reading, false)));
      const whenHeld = this.run(yes.part), otherwise = this.run(no.part), type = eitherOf([yes.part.type, no.part.type]);
      return { ...type === undefined ? {} : { type }, run: frame => {
        if (condition(frame)) { this.spend(yes.cost); return whenHeld(frame); }
        this.spend(no.cost);
        return otherwise(frame);
      } };
    }
    if (node?.kind === "map" || node?.kind === "fold") {
      const list = this.read(node.values, reading), values = this.run(list), slot = this.slot();
      const element = this.taking(node.element, typeOf({ type: elementType(list.type) }), frame => frame[slot]);
      const names = new Map(reading.names).set(node.name, { slot, path: [], type: { schema: node.element } });
      const items = (frame: Frame): readonly unknown[] => {
        const found = values(frame);
        return Array.isArray(found) ? found : refuse();
      };
      if (node.kind === "map") {
        const { part, cost } = this.apart(() => this.read(node.body, { ...reading, names }));
        const body = this.taking(node.output, part, this.run(part));
        return { type: { list: { schema: node.output } }, run: frame => {
          const found = items(frame), answers: unknown[] = [];
          for (let index = 0; index < found.length; index++) {
            this.spend(cost);
            frame[slot] = found[index];
            frame[slot] = element(frame);
            answers.push(body(frame));
          }
          return answers;
        } };
      }
      const kept = this.slot(), seed = this.read(node.initial, reading), initial = this.taking(node.output, seed, this.run(seed));
      const { part, cost } = this.apart(() => this.read(node.body, { ...reading, names: names.set(node.accumulator, { slot: kept, path: [], type: { schema: node.output } }) }));
      const body = this.taking(node.output, part, this.run(part));
      return { type: { schema: node.output }, run: frame => {
        const found = items(frame);
        // The seed is kept only once it is worked out: a walk inside it is another node, with slots of its own.
        frame[kept] = initial(frame);
        for (let index = 0; index < found.length; index++) {
          this.spend(cost);
          frame[slot] = found[index];
          frame[slot] = element(frame);
          frame[kept] = body(frame);
        }
        return frame[kept];
      } };
    }
    if (node?.kind === "construct") {
      const inner = this.run(this.read(node.value, reading)), { schema } = node;
      return { run: frame => { const result = schema.parse(inner(frame)); return result.success ? result.value : refuse(); } };
    }
    if (node?.kind === "operation" || node?.kind === "temporal") {
      const leftValue = this.read(node.left, reading), rightValue = this.read(node.right, reading), left = this.run(leftValue), right = this.run(rightValue);
      if (node.kind === "temporal") return { run: frame => { const a = left(frame), b = right(frame); return evaluate("temporal", node, a, b); } };
      if (node.operator === "append") return { ...typeOf({ type: leftValue.type === undefined || rightValue.type === undefined ? undefined : { list: eitherOf([elementType(leftValue.type), rightValue.type]) } }), run: frame => {
        const list = left(frame), item = right(frame);
        return Array.isArray(list) ? [...list, item] : refuse();
      } };
      const type = operationType(node.operator, leftValue, rightValue);
      return { ...typeOf({ type }), run: frame => { const a = left(frame), b = right(frame); return operate(node, a, b); } };
    }
    if (node !== undefined) return refuse();
    if (atom(value)) return { value, type: { value } };
    if (Array.isArray(value)) {
      const parts = Array.from(value, item => this.read(item, reading));
      if (parts.every((part): part is { value: unknown } => "value" in part)) { const known = parts.map(part => part.value); return { value: known, type: { value: known } }; }
      const runs = parts.map(part => this.run(part)), type = eitherOf(parts.map(part => part.type));
      return { ...type === undefined ? {} : { type: { list: type } }, run: frame => runs.map(run => run(frame)) };
    }
    const keys = Object.keys(value as object);
    if (keys.includes("__proto__")) return refuse();
    const parts = keys.map(key => this.read((value as Record<string, unknown>)[key], reading));
    if (parts.every((part): part is { value: unknown } => "value" in part)) {
      const known = Object.fromEntries(keys.map((key, index) => [key, (parts[index] as { value: unknown }).value]));
      return { value: known, type: { value: known } };
    }
    const runs = parts.map(part => this.run(part));
    const type = parts.every(part => part.type !== undefined) ? { type: { fields: new Map(keys.map((key, index) => [key, parts[index]!.type!])) } } : {};
    return { ...type, run: frame => {
      const built: Record<string, unknown> = {};
      for (let index = 0; index < runs.length; index++) built[keys[index]!] = runs[index]!(frame);
      return built;
    } };
  }
}
const typeOf = ({ type }: { readonly type?: Type | undefined }): { readonly type?: Type } => type === undefined ? {} : { type };
// An operation either answers the type of its operands or throws, so one operand known to be a rational makes the answer one.
function operationType(operator: string, left: Value, right: Value): Type | undefined {
  if (operator === "quotient") return { kind: "rational" };
  if (operator !== "add" && operator !== "subtract" && operator !== "multiply" && operator !== "divide") return undefined;
  const isOf = (kind: "rational" | "integer", value: Value) => value.type !== undefined && fits(value.type, KINDS[kind]);
  if (isOf("rational", left) || isOf("rational", right)) return { kind: "rational" };
  return operator !== "divide" && isOf("integer", left) && isOf("integer", right) ? { kind: "integer" } : undefined;
}
const KINDS: Readonly<Record<"rational" | "integer", AnySchema>> = { rational: rational(), integer: int() };

// `counted`: the steps taken by the runs so far, for a caller that stops asking past some number of them.
export interface Counted { steps: number }
const framed = <Answer>(reader: Reader, run: (frame: Frame) => Answer, counted?: Counted): ((...given: unknown[]) => Answer | undefined) => {
  const frame: Frame = new Array(reader.slots).fill(undefined), { cost } = reader;
  return (...given) => {
    for (let index = 0; index < given.length; index++) frame[index] = given[index];
    reader.spent = 0;
    try { reader.spend(cost); return run(frame); }
    catch { return undefined; }
    finally { if (counted !== undefined) counted.steps += reader.spent; }
  };
};

// A condition of a law over named values (`{ before, after }`), or over one value itself (`whole`, its schema); `undefined` where it is not read, or where a run of it is not.
// A condition that reads none of them, such as a law over constants a search asks of every state, is worked out once.
export function lawOf(condition: unknown, roots: Readonly<Record<string, AnySchema>>, whole?: AnySchema, counted?: Counted): ((...given: unknown[]) => boolean | undefined) | undefined {
  const reader = new Reader(stepLimitOf(condition));
  const once = (ask: (...given: unknown[]) => boolean | undefined) => {
    if (reader.given) return ask;
    let answer: { readonly held: boolean | undefined } | undefined;
    return (...given: unknown[]) => (answer ??= { held: ask(...given) }).held;
  };
  const self = whole === undefined ? {} : { self: { slot: reader.slot(), path: [], type: { schema: whole } } };
  const names = new Map(Object.entries(roots).map(([name, schema]) => [name, { slot: reader.slot(), path: [], type: { schema } }] as const));
  try {
    const node = nodeOf(condition);
    if (node === undefined) {
      const held = reader.truth(condition as Rule, { names, ...self });
      return once(framed(reader, frame => typeof held === "function" ? held(frame) : held, counted));
    }
    const run = reader.run(reader.read(condition, { names, ...self }));
    return once(framed(reader, frame => { const answer = run(frame); return typeof answer === "boolean" ? answer : undefined; }, counted));
  } catch { return undefined; }
}

// What each command of `commands` leaves of a state: the state itself where the command leaves it as it is, another value before it is parsed, or `undefined`
// (`wrote` is handed the events written beside it, as they are), where the command is to be run as `runMachine` runs it (it emits commands, has effects or is not read here).
export function compiledSteps<State, Command>(machine: Steps<State, Command> & { readonly recording?: unknown }, commands: readonly Command[], wrote: (events: unknown) => void = () => {}): (state: State, index: number) => unknown {
  const output = compiledOutputs({ state: machine.state, command: machine.command, update: machine.recording ?? machine.update }, commands);
  return (state, index) => {
    const answer = output(state, index) as { readonly state?: unknown; readonly events?: unknown } | null | undefined;
    if (typeof answer !== "object" || answer === null || !Object.hasOwn(answer, "state") || Object.keys(answer).some(key => key !== "state" && key !== "events")) return undefined;
    wrote(answer.events);
    return answer.state;
  };
}
interface Steps<State, Command> { readonly state: Schema<State>; readonly command: Schema<Command>; readonly update: unknown }
// What the update itself answers.
export function compiledOutputs<State, Command>(machine: Steps<State, Command>, commands: readonly Command[], counted?: Counted): (state: State, index: number) => unknown {
  let nodes = 0;
  const programs: (((state: unknown) => unknown) | null | undefined)[] = [];
  const program = (index: number) => {
    if (nodes > NODE_LIMIT) return null;
    const reader = new Reader(stepLimitOf(machine.update));
    try {
      const command = machine.command.parse(commands[index]);
      if (!command.success) return null;
      const names = new Map<string, Place>([["state", { slot: reader.slot(), path: [], type: { schema: machine.state as AnySchema } }], ["command", { value: command.value, type: { schema: machine.command as AnySchema } }]]);
      const run = reader.run(reader.read(machine.update, { names }));
      return framed(reader, run, counted);
    } catch { return null; }
    finally { nodes += reader.nodes; }
  };
  return (state, index) => {
    const step = programs[index] === undefined ? programs[index] = program(index) : programs[index];
    return step?.(state);
  };
}
