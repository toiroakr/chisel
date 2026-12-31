// A machine's update read once for each command, for the search of `checkMachine`: what the command holds is known, so the choices that turn on it are made here
// and what is left reads the state alone. A search asks every command of every state, and most answer "leave the state as it is" after a comparison or two.
// Anything this does not read (a call, a quantity that is no safe integer, a value that fails its schema) answers `undefined`, and the search then runs
// the command as `runMachine` does, which also words every error and every law a step breaks.
import { snapshotValue } from "./data.js";
import { atom, nodeOf, operate, evaluate } from "./model.js";
import { compared, orderOf } from "./machine-fast.js";
import { fieldOf, isTerm, measured, relationHolds, termData } from "./rule.js";
import type { LinearTermData, Measure, PositionTermData, Rule, TermData } from "./rule.js";
import type { Schema } from "./schema.js";

type AnySchema = Schema<unknown>;
type Frame = unknown[];
type Run = (frame: Frame) => unknown;
type Test = (frame: Frame) => boolean;
// What a template comes to: a value known already, or one read from the frame.
type Value = { readonly value: unknown } | { readonly run: Run };
type Truth = boolean | Test;
// Where a name leads: a value known already, or a place in a slot of the frame, with the schema that place was parsed with where it is known.
type Place = { readonly value: unknown } | { readonly slot: number; readonly path: readonly string[]; readonly schema?: AnySchema };
interface Reading {
  readonly names: ReadonlyMap<string, Place>;
  // What a path that starts with no name above reads, for a law written over the state itself.
  readonly self?: Place;
}

// Thrown while a template is read or run, where only the general path answers.
const NOT_READ = new Error("not read by the compiled step");
const refuse = (): never => { throw NOT_READ; };

// As many nodes as the general path takes steps: a template within it runs out of no budget there, so the two answer alike.
const STEP_LIMIT = 100_000;
// All programs of one search together, so a machine with many commands and an update that does not turn on them is left to the general path.
const NODE_LIMIT = 2_000_000;

class Reader {
  slots = 0;
  nodes = 0;
  // The steps a run of a walk took, which only a run can count.
  walked = 0;

  private count(): void { if (++this.nodes > STEP_LIMIT) refuse(); }
  slot(): number { return this.slots++; }

  private placeOf(path: readonly string[], reading: Reading): { readonly place: Place; readonly rest: readonly string[] } {
    const named = path.length === 0 ? undefined : reading.names.get(path[0]!);
    if (named !== undefined) return { place: named, rest: path.slice(1) };
    if (reading.self === undefined || path[0]?.startsWith("#")) return refuse();
    return { place: reading.self, rest: path };
  }

  private position(path: readonly string[], measure: Measure, reading: Reading): Value {
    const { place, rest } = this.placeOf(path, reading);
    const read = (from: unknown, keys: readonly string[]) => {
      let found = from;
      for (const key of keys) found = fieldOf(found, key);
      return found === undefined || measure === "value" ? found : measured(found, measure);
    };
    if ("value" in place) return { value: read(place.value, rest) };
    const { slot } = place, keys = [...place.path, ...rest];
    if (measure === "value") {
      if (keys.length === 0) return { run: frame => frame[slot] };
      if (keys.length === 1) { const [key] = keys as [string]; return { run: frame => fieldOf(frame[slot], key) }; }
    }
    return { run: frame => read(frame[slot], keys) };
  }

  private linear(data: LinearTermData, reading: Reading): Value {
    const { constant } = data;
    if (typeof constant !== "number" || !Number.isSafeInteger(constant)) return refuse();
    const parts = data.parts.map(part => ({ read: this.run(this.position(part.path, part.measure, reading)), coefficient: part.coefficient }));
    return { run: frame => {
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

  // Whether the value a term reads was parsed with this very schema already, as a state's own field was: parsing it again answers it again.
  private parsedAs(value: unknown, schema: AnySchema, reading: Reading): Place | undefined {
    if (!isTerm(value)) return undefined;
    const data = termData(value);
    if (data.kind !== "position" || data.measure !== "value") return undefined;
    const { place, rest } = this.placeOf(data.path, reading);
    if ("value" in place || place.schema === undefined) return undefined;
    return schemaBelow(place.schema, rest) === schema ? { slot: place.slot, path: [...place.path, ...rest], schema } : undefined;
  }
  private taking(schema: AnySchema, run: Run): Run {
    return frame => {
      const result = schema.parse(run(frame));
      return result.success ? snapshotValue(result.value) : refuse();
    };
  }
  private bound(schema: AnySchema, value: unknown, reading: Reading): { readonly place: Place; readonly before?: (frame: Frame) => void } {
    const already = this.parsedAs(value, schema, reading);
    if (already !== undefined) return { place: already };
    const read = this.read(value, reading);
    if ("value" in read) return { place: { value: this.taking(schema, () => read.value)([]) } };
    const slot = this.slot(), run = this.taking(schema, read.run);
    return { place: { slot, path: [], schema }, before: frame => { frame[slot] = run(frame); } };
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
      return { run: frame => { before(frame); return run(frame); } };
    }
    if (node?.kind === "choose") {
      const condition = this.truth(node.condition, reading);
      if (typeof condition === "boolean") return this.read(condition ? node.yes : node.no, reading);
      const yes = this.run(this.read(node.yes, reading)), no = this.run(this.read(node.no, reading));
      return { run: frame => condition(frame) ? yes(frame) : no(frame) };
    }
    if (node?.kind === "map" || node?.kind === "fold") {
      const values = this.run(this.read(node.values, reading));
      const slot = this.slot(), names = new Map(reading.names).set(node.name, { slot, path: [], schema: node.element });
      const element = this.taking(node.element, frame => frame[slot]), before = this.nodes;
      if (node.kind === "map") {
        const body = this.taking(node.output, this.run(this.read(node.body, { ...reading, names }))), size = this.nodes - before + 1;
        return { run: frame => this.items(values(frame), size).map(item => { frame[slot] = item; frame[slot] = element(frame); return body(frame); }) };
      }
      const kept = this.slot(), initial = this.taking(node.output, this.run(this.read(node.initial, reading)));
      const body = this.taking(node.output, this.run(this.read(node.body, { ...reading, names: names.set(node.accumulator, { slot: kept, path: [], schema: node.output }) })));
      const size = this.nodes - before + 1;
      return { run: frame => {
        const items = this.items(values(frame), size);
        frame[kept] = initial(frame);
        for (const item of items) {
          frame[slot] = item;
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
      const left = this.run(this.read(node.left, reading)), right = this.run(this.read(node.right, reading));
      return { run: frame => { const a = left(frame), b = right(frame); return node.kind === "temporal" ? evaluate("temporal", node, a, b) : operate(node, a, b); } };
    }
    if (node !== undefined) return refuse();
    if (atom(value)) return { value };
    if (Array.isArray(value)) {
      const parts = Array.from(value, item => this.read(item, reading));
      if (parts.every((part): part is { value: unknown } => "value" in part)) return { value: parts.map(part => part.value) };
      const runs = parts.map(part => this.run(part));
      return { run: frame => runs.map(run => run(frame)) };
    }
    const keys = Object.keys(value as object);
    if (keys.includes("__proto__")) return refuse();
    const parts = keys.map(key => this.read((value as Record<string, unknown>)[key], reading));
    const build = (at: (index: number) => unknown) => { const built: Record<string, unknown> = {}; for (let index = 0; index < keys.length; index++) built[keys[index]!] = at(index); return built; };
    if (parts.every((part): part is { value: unknown } => "value" in part)) return { value: build(index => (parts[index] as { value: unknown }).value) };
    const runs = parts.map(part => this.run(part));
    return { run: frame => build(index => runs[index]!(frame)) };
  }
  // The elements a walk goes through, counted against the budget the general path would spend on them.
  private items(values: unknown, size: number): readonly unknown[] {
    if (!Array.isArray(values) || (this.walked += values.length * size) > STEP_LIMIT - this.nodes) return refuse();
    return Array.from(values);
  }
}

function schemaBelow(schema: AnySchema, path: readonly string[]): AnySchema | undefined {
  let at = schema as AnySchema & { readonly kind?: string; readonly shape?: Readonly<Record<string, AnySchema>>; readonly variants?: Readonly<Record<string, AnySchema>>; readonly discriminant?: string };
  for (const key of path) {
    if (at.kind === "object" && at.shape !== undefined && Object.hasOwn(at.shape, key)) { at = at.shape[key]!; continue; }
    if (at.kind !== "variants" || at.variants === undefined || key === at.discriminant) return undefined;
    const found = Object.values(at.variants).map(item => schemaBelow(item, [key])).filter(item => item !== undefined);
    if (found.length === 0 || found.some(item => item !== found[0])) return undefined;
    at = found[0]!;
  }
  return at;
}

const framed = <Answer>(reader: Reader, run: (frame: Frame) => Answer): ((...given: unknown[]) => Answer | undefined) => {
  const frame: Frame = new Array(reader.slots).fill(undefined);
  return (...given) => {
    for (let index = 0; index < given.length; index++) frame[index] = given[index];
    reader.walked = 0;
    try { return run(frame); }
    catch { return undefined; }
  };
};

// A condition of a law over named values (`{ before, after }`), or over one value itself; `undefined` where it is not read, or where a run of it is not.
export function lawOf(condition: unknown, roots: Readonly<Record<string, AnySchema>>): ((...given: unknown[]) => boolean | undefined) | undefined {
  const reader = new Reader();
  const names = new Map(Object.entries(roots).map(([name, schema]) => [name, { slot: reader.slot(), path: [], schema }] as const));
  try {
    const node = nodeOf(condition);
    if (node === undefined) {
      const held = reader.truth(condition as Rule, { names });
      return framed(reader, frame => typeof held === "function" ? held(frame) : held);
    }
    const run = reader.run(reader.read(condition, { names }));
    return framed(reader, frame => { const answer = run(frame); return typeof answer === "boolean" ? answer : undefined; });
  } catch { return undefined; }
}

// What each command of `commands` leaves of a state: the state itself where the command leaves it as it is, another value before it is parsed, or `undefined`
// where the command is to be run as `runMachine` runs it (it emits commands, has effects or is not read here).
export function compiledSteps<State, Command>(machine: { readonly state: Schema<State>; readonly command: Schema<Command>; readonly update: unknown }, commands: readonly Command[]): (state: State, index: number) => unknown {
  let nodes = 0;
  const programs: (((state: unknown) => unknown) | null | undefined)[] = [];
  const program = (index: number) => {
    if (nodes > NODE_LIMIT) return null;
    const reader = new Reader();
    try {
      const command = machine.command.parse(commands[index]);
      if (!command.success) return null;
      const names = new Map<string, Place>([["state", { slot: reader.slot(), path: [], schema: machine.state as AnySchema }], ["command", { value: command.value }]]);
      const run = reader.run(reader.read(machine.update, { names }));
      return framed(reader, run);
    } catch { return null; }
    finally { nodes += reader.nodes; }
  };
  return (state, index) => {
    const step = programs[index] === undefined ? programs[index] = program(index) : programs[index];
    const output = step?.(state) as { readonly state?: unknown } | null | undefined;
    if (typeof output !== "object" || output === null || !Object.hasOwn(output, "state") || Object.keys(output).length !== 1) return undefined;
    return output.state;
  };
}

