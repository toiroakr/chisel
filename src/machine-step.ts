// A machine's update read once for each command, for the search of `checkMachine`: what the command holds is known, so the choices that turn on it are made here
// and what is left reads the state alone. A search asks every command of every state, and most answer "leave the state as it is" after a comparison or two.
// Anything this does not read (a call, a quantity that is no safe integer, a value that fails its schema) answers `undefined`, and the search then runs
// the command as `runMachine` does, which also words every error and every law a step breaks.
import { snapshotValue } from "./data.js";
import { Rational } from "./exact.js";
import { atom, childrenOf, nodeOf, operate, evaluate } from "./model.js";
import { compared, orderOf } from "./machine-fast.js";
import { fieldOf, isTerm, measured, relationHolds, termData } from "./rule.js";
import type { LinearTermData, Measure, PositionTermData, Rule, TermData } from "./rule.js";
import type { Schema } from "./schema.js";
import { elementType, eitherOf, fieldType, fits, isOf, narrowedAt, plainSchema, presentAt, schemaIs, takes } from "./machine-types.js";
import type { Type } from "./machine-types.js";
import { STEP_LIMIT, stepLimitOf } from "./step-limit.js";

type AnySchema = Schema<unknown>;
// eslint-disable-next-line @typescript-eslint/no-explicit-any
type Any = any;
type Frame = unknown[];
type Run = (frame: Frame) => unknown;
type Test = (frame: Frame) => boolean;
// What is read is told apart by what it works out, whatever it is called where it is written: two parts with one `id` work out the same value of the same
// slots, so they are made into one program and worked out once. `free`: the slots what is read turns on, of what the program is given and of the walks around it.
interface Known { readonly id: number; readonly free: readonly number[] }
// What a template comes to: a value known already, or one read from the frame.
// `choice` and `lets`: how a value that is a choice, or is worked out after others are named, is made, for what names several in a row (`workOf`).
type Value = ({ readonly value: unknown } | { readonly run: Run }) & Known & { readonly type?: Type; readonly choice?: Choice; readonly lets?: { readonly kept: readonly Kept[]; readonly body: Value } };
interface Choice { readonly condition: Extract<Truth, { test: Test }>; readonly yes: Apart; readonly no: Apart }
interface Apart { readonly part: Value; readonly cost: number }
// A value a name stands for, kept in its slot as the schema parses it.
interface Kept { readonly slot: number; readonly schema: AnySchema; readonly value: Value }
type Work = (frame: Frame) => void;
type Truth = ({ readonly held: boolean } | { readonly test: Test }) & Known;
// Where a name leads: a value known already, or a place in a slot of the frame, with what is known of the value there (`machine-types.ts`).
type Place = ({ readonly value: unknown } | { readonly slot: number; readonly path: readonly string[] }) & Known & { readonly type?: Type };
interface Reading {
  readonly names: ReadonlyMap<string, Place>;
  // What a path that starts with no name above reads, for a law written over the state itself.
  readonly self?: Place;
  // How many walks stand around what is read. Each depth has the slots of its own element, since no two walks at one depth run at once.
  readonly depth: number;
}

// Thrown while a template is read or run, where only the general path answers.
const NOT_READ = new Error("not read by the compiled step");
const refuse = (): never => { throw NOT_READ; };

// As many nodes as the general path takes steps: a template within it runs out of no budget there, so the two answer alike (`stepLimitOf`).
// All programs of one search together, so a machine with many commands and an update that does not turn on them is left to the general path.
const NODE_LIMIT = 2_000_000;
// How many times one run of names is parted by a condition: a value written once and read on both sides of many choices would be written out for each way through them.
const PARTED_LIMIT = 10_000;
// An update of this many parts is read once for all of the commands.
const WHOLE_FROM = 1_000;

class Reader {
  constructor(private readonly limit: number) {}
  // One frame for every program of the reader, so that what one worked out of a state another finds there.
  readonly frame: Frame = [];
  nodes = 0;
  // The steps the general path takes through what was read since the last branch or walk, charged as a run enters it, so the two run out of budget alike.
  cost = 0;
  spent = 0;

  private readonly made = new Map<string, Known>();
  private readonly walks: { readonly element: number; readonly kept: number }[] = [];
  private readonly answers = new WeakMap<object, Map<string, { readonly answer: unknown; readonly cost: number }>>();
  // The part `key` tells, made once.
  private one<Made extends object>(key: string, build: () => Made): Made & { readonly id: number } {
    let made = this.made.get(key) as (Made & Known) | undefined;
    if (made === undefined) this.made.set(key, made = { ...build(), id: this.made.size + 1 } as unknown as Made & Known);
    return made;
  }
  // A template read before under the same names is not read again: a model read off functions holds one part in many places, and a search reads the update for each command.
  private again<Answer>(template: unknown, reading: Reading, read: () => Answer): Answer {
    if (typeof template !== "object" || template === null || isTerm(template)) return read();
    let key = `${reading.depth}`;
    for (const name of headsOf(template)) key += `,${reading.names.get(name)?.id ?? 0}`;
    let answers = this.answers.get(template);
    if (answers === undefined) this.answers.set(template, answers = new Map());
    const found = answers.get(key);
    if (found !== undefined) { this.cost += found.cost; return found.answer as Answer; }
    const before = this.cost, answer = read();
    answers.set(key, { answer, cost: this.cost - before });
    return answer;
  }
  // A run that answers what it did last time where every slot it turns on holds what it held then, and charges what that took.
  private remembered<Answer>(free: readonly number[], run: (frame: Frame) => Answer): (frame: Frame) => Answer {
    const held: unknown[] = new Array(free.length).fill(undefined);
    let known = false, answer: Answer, took = 0;
    return frame => {
      if (known) {
        let same = true;
        for (let index = 0; index < free.length; index++) if (!Object.is(held[index], frame[free[index]!])) { same = false; break; }
        if (same) { this.spend(took); return answer; }
      }
      known = false;
      const before = this.spent, found = run(frame);
      for (let index = 0; index < free.length; index++) held[index] = frame[free[index]!];
      took = this.spent - before;
      answer = found;
      known = true;
      return found;
    };
  }
  private walkAt(depth: number): { readonly element: number; readonly kept: number } { return this.walks[depth] ??= { element: this.slot(), kept: this.slot() }; }
  root(name: string, schema: AnySchema): Place { return this.one(`root|${name}`, () => { const slot = this.slot(); return { slot, path: [], type: { schema }, free: [slot] }; }); }
  constant(value: unknown, type: Type = { value }): Place & { readonly value: unknown } {
    return this.one(`value|${constantKey(value)}|${"schema" in type ? schemaKey(type.schema) : ""}`, () => ({ value, type, free: NONE }));
  }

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
  private slot(): number { return this.frame.push(undefined) - 1; }

  private placeOf(path: readonly string[], reading: Reading): { readonly place: Place; readonly rest: readonly string[] } {
    const named = path.length === 0 ? undefined : reading.names.get(path[0]!);
    if (named !== undefined) return { place: named, rest: path.slice(1) };
    if (reading.self === undefined || path[0]?.startsWith("#")) return refuse();
    return { place: reading.self, rest: path };
  }

  private position(path: readonly string[], measure: Measure, reading: Reading): Value {
    const { place, rest } = this.placeOf(path, reading);
    return this.one(`place|${place.id}|${measure}|${JSON.stringify(rest)}`, () => ({ free: place.free, ...this.reached(place, rest, measure) }));
  }
  private reached(place: Place, rest: readonly string[], measure: Measure): Found {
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
    return this.one(`linear|${constant}|${data.parts.map((part, index) => `${part.coefficient}*${values[index]!.id}`).join()}`, () => ({ free: freeOf(values), ...values.every(value => value.type !== undefined) ? { type: { kind: "integer" } as const } : {}, run: frame => {
      let total = constant;
      for (const { read, coefficient } of parts) {
        const found = read(frame);
        if (found === undefined) return undefined;
        const by = typeof found === "number" ? found * coefficient : NaN;
        total += by;
        if (!Number.isSafeInteger(found) || !Number.isSafeInteger(by) || !Number.isSafeInteger(total)) refuse();
      }
      return total === 0 ? 0 : total;
    } }));
  }

  private term(data: TermData, reading: Reading): Value {
    if (data.kind === "position") return this.position(data.path, data.measure, reading);
    if (data.kind === "linear") return this.linear(data, reading);
    const from = this.position(data.list, "value", reading), list = this.run(from);
    const at = data.index.kind === "linear" ? this.linear(data.index, reading) : this.position((data.index as PositionTermData).path, data.index.measure, reading), index = this.run(at);
    const { rest, measure } = data;
    return this.one(`at|${from.id}|${at.id}|${measure}|${JSON.stringify(rest)}`, () => ({ free: freeOf([from, at]), run: frame => {
      const items = list(frame), at = index(frame);
      if (!Array.isArray(items) || typeof at !== "number" || !Number.isInteger(at) || at < 0 || at >= items.length) return undefined;
      let found: unknown = items[at];
      for (const key of rest) found = fieldOf(found, key);
      return found === undefined || measure === "value" ? found : measured(found, measure);
    } }));
  }

  run(value: Value): Run {
    if ("run" in value) return value.run;
    const known = value.value;
    return () => known;
  }
  private operand(value: unknown, reading: Reading): Value {
    return isTerm(value) ? this.term(termData(value), reading) : this.constant(value);
  }

  private readonly settled = (held: boolean): Truth => this.one(`${held}`, () => ({ held, free: NONE }));
  truth(rule: Rule, reading: Reading): Truth { return this.again(rule, reading, () => this.condition(rule, reading)); }
  private condition(rule: Rule, reading: Reading): Truth {
    switch (rule.kind) {
      case "and":
      case "or": {
        // The parts are asked in order and the first that settles it ends the reading, so a part known to settle it drops the ones after it only.
        const settles = rule.kind === "or";
        const parts: Truth[] = [];
        for (const item of rule.rules) {
          const part = this.truth(item, reading);
          if ("test" in part) { parts.push(part); continue; }
          if (part.held !== settles) continue;
          if (parts.length === 0) return part;
          parts.push(part);
          break;
        }
        if (parts.length === 0) return this.settled(!settles);
        if (parts.length === 1) return parts[0]!;
        return this.one(`${rule.kind}|${parts.map(part => part.id).join()}`, () => {
          const tests = parts.map(part => "test" in part ? part.test : () => part.held), free = freeOf(parts);
          // One condition is asked by many of the values that stand under it, and again in each turn of the walks it does not turn on.
          return { free, test: this.remembered(free, frame => { for (const test of tests) if (test(frame) === settles) return settles; return !settles; }) };
        });
      }
      case "not": {
        const inner = this.truth(rule.rule, reading);
        if ("held" in inner) return this.settled(!inner.held);
        const { test, free } = inner;
        return this.one(`not|${inner.id}`, () => ({ free, test: (frame: Frame) => !test(frame) }));
      }
      case "compare": {
        const left = this.operand(rule.left, reading), right = this.operand(rule.right, reading), { operator } = rule;
        if ("value" in left && "value" in right) return this.settled(compared(operator, left.value, right.value));
        return this.one(`${operator}|${left.id}|${right.id}`, () => ({ free: freeOf([left, right]), test: this.comparing(operator, left, right) }));
      }
      case "relation": {
        const from = this.operand(rule.subject, reading), to = this.operand(rule.other, reading), subject = this.run(from), other = this.run(to), { relation } = rule;
        return this.one(`${relation}|${from.id}|${to.id}`, () => ({ free: freeOf([from, to]), test: (frame: Frame) => {
          const a = subject(frame), b = other(frame);
          return a === undefined || b === undefined || relationHolds(relation, a, b);
        } }));
      }
      case "all":
      case "any": {
        const of = this.operand(rule.of, reading), { element: slot } = this.walkAt(reading.depth), whole = rule.kind === "all";
        const element: Place = this.one(`one|${reading.depth}`, () => ({ slot, path: [], free: [slot] }));
        const each = this.truth(rule.each, { ...reading, depth: reading.depth + 1, names: new Map(reading.names).set(rule.element, element) });
        const list = this.run(of), asked = "test" in each ? each.test : () => each.held;
        return this.one(`${rule.kind}|${reading.depth}|${of.id}|${each.id}`, () => ({ free: freeOf([of, { free: each.free.filter(one => one !== slot) }]), test: (frame: Frame) => {
          const elements = list(frame);
          if (!Array.isArray(elements)) return whole;
          for (const element of elements) {
            frame[slot] = element;
            if (asked(frame) !== whole) return !whole;
          }
          return whole;
        } }));
      }
      default: return refuse();
    }
  }
  private comparing(operator: Extract<Rule, { kind: "compare" }>["operator"], left: Value, right: Value): Test {
    // The commonest comparison, a text of the state with a written one.
    if ("run" in left && "value" in right && typeof right.value === "string" && (operator === "==" || operator === "!=")) {
      const read = left.run, text = right.value, wanted = operator === "==";
      return frame => {
        const found = read(frame);
        if (found === undefined) return true;
        return (found === text || (typeof found === "string" ? orderOf(found, text) === 0 : compared("==", found, text))) === wanted;
      };
    }
    const a = this.run(left), b = this.run(right), order = orderingOf(left, right);
    if (order === undefined) return frame => compared(operator, a(frame), b(frame));
    switch (operator) {
      case "<": return frame => order(a(frame), b(frame)) < 0;
      case "<=": return frame => order(a(frame), b(frame)) <= 0;
      case ">": return frame => order(a(frame), b(frame)) > 0;
      case ">=": return frame => order(a(frame), b(frame)) >= 0;
      case "==": return frame => order(a(frame), b(frame)) === 0;
      case "!=": return frame => order(a(frame), b(frame)) !== 0;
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
    return type !== undefined && schemaIs(type, schema)
      ? this.one(`there|${place.id}|${JSON.stringify(rest)}`, () => ({ slot: place.slot, path: [...place.path, ...rest], type, free: place.free })) : undefined;
  }
  // The value as `schema` parses it. One whose type shows that parsing it answers the same is not parsed: a walk writes the same few shapes again and again.
  private taking(schema: AnySchema, { type }: { readonly type?: Type }, run: Run): Run {
    if (type !== undefined && fits(type, schema)) return run;
    const taken = takes(schema);
    return frame => {
      const found = run(frame);
      return taken(found) ? found : this.parsed(schema, found);
    };
  }
  private parsed(schema: AnySchema, value: unknown): unknown {
    const result = schema.parse(value);
    return result.success ? snapshotValue(result.value) : refuse();
  }
  private bound(schema: AnySchema, value: unknown, reading: Reading): { readonly place: Place; readonly kept?: Kept } {
    const already = this.parsedAs(value, schema, reading);
    if (already !== undefined) { this.count(); return { place: already }; }
    const read = this.read(value, reading), type: Type = { schema };
    if ("value" in read) return { place: this.constant(this.parsed(schema, read.value), type) };
    return this.one(`bound|${read.id}|${schemaKey(schema)}`, () => {
      const slot = this.slot(), { free } = read;
      const place: Place = this.one(`held|${slot}`, () => ({ slot, path: [], type, free }));
      return { place, kept: { slot, schema, value: read } };
    });
  }
  // Works out the values named one after another and keeps each in its slot. A model read off functions names every value a function works out and writes around each the choices
  // that led to it, so hundreds in a row stand under the same conditions: each condition is asked once for all that follow one another under it.
  // Made as it is first run, since most of what is read becomes a part of something larger.
  private workOf(names: readonly Kept[]): Work {
    let work: Work | undefined;
    return frame => (work ??= this.worked(names, { left: PARTED_LIMIT }))(frame);
  }
  private worked(names: readonly Kept[], parted: { left: number }): Work {
    const all: Kept[] = [], works: Work[] = [];
    const inOrder = ({ value, ...kept }: Kept): void => {
      if (value.lets === undefined) { all.push({ ...kept, value }); return; }
      value.lets.kept.forEach(inOrder);
      inOrder({ ...kept, value: value.lets.body });
    };
    names.forEach(inOrder);
    for (let index = 0; index < all.length;) {
      const { choice } = all[index]!.value;
      let end = index + 1;
      if (choice !== undefined) while (all[end]?.value.choice?.condition.id === choice.condition.id) end++;
      // A name that stands alone under its condition is worked out as it is written.
      if (choice === undefined || end === index + 1 || parted.left < end - index) { works.push(this.keeping(all[index++]!)); continue; }
      const under = all.slice(index, end);
      index = end;
      parted.left -= under.length;
      const side = (of: "yes" | "no") => ({ work: this.worked(under.map(kept => ({ ...kept, value: kept.value.choice![of].part })), parted), cost: under.reduce((sum, { value }) => sum + value.choice![of].cost, 0) });
      const yes = side("yes"), no = side("no"), { test } = choice.condition;
      works.push(frame => { const { work, cost } = test(frame) ? yes : no; this.spend(cost); work(frame); });
    }
    return works.length === 1 ? works[0]! : frame => { for (const work of works) work(frame); };
  }
  private keeping({ slot, schema, value }: Kept): Work {
    if ("value" in value) {
      let known: unknown;
      // One its schema refuses is refused where a run comes to it.
      try { known = this.parsed(schema, value.value); } catch { return refuse; }
      return frame => { frame[slot] = known; };
    }
    const { run } = this.one(`keeping|${value.id}|${schemaKey(schema)}`, () => ({ run: this.remembered(value.free, this.taking(schema, value, value.run)) }));
    return frame => { frame[slot] = run(frame); };
  }
  // What each branch of a choice knows of a sum whose case the condition asks for, as `matchValue` writes it.
  private cases(condition: Rule, reading: Reading, held: boolean): Reading {
    if (condition.kind === "not") return this.cases(condition.rule, reading, !held);
    if (condition.kind === (held ? "and" : "or")) return (condition as Extract<Rule, { kind: "and" }>).rules.reduce((known, rule) => this.cases(rule, known, held), reading);
    if (condition.kind === "relation") {
      if (!held || condition.relation !== "hasKey" || typeof condition.other !== "string" || !isTerm(condition.subject)) return reading;
      const data = termData(condition.subject);
      if (data.kind !== "position" || data.measure !== "value" || data.path.length < 1) return reading;
      const [name, ...path] = [data.path[0]!, ...data.path.slice(1), condition.other], place = reading.names.get(name);
      // The place itself may not be there, where the condition holds all the same.
      const type = place?.type === undefined || path.slice(0, -1).reduce(fieldType, place.type) === undefined ? undefined : presentAt(place.type, path);
      return type === undefined ? reading : { ...reading, names: new Map(reading.names).set(name, this.one(`there|${place!.id}|${JSON.stringify(path)}|present`, () => ({ ...place!, type }))) };
    }
    if (condition.kind !== "compare" || (condition.operator !== "==" && condition.operator !== "!=") || typeof condition.right !== "string" || !isTerm(condition.left)) return reading;
    const data = termData(condition.left);
    if (data.kind !== "position" || data.measure !== "value" || data.path.length < 2) return reading;
    const [name, ...path] = data.path as [string, ...string[]], place = reading.names.get(name), is = (condition.operator === "==") === held, { right } = condition;
    const type = place?.type === undefined ? undefined : narrowedAt(place.type, path, right, is);
    return type === undefined ? reading : { ...reading, names: new Map(reading.names).set(name, this.one(`case|${place!.id}|${is}|${JSON.stringify([path, right])}`, () => ({ ...place!, type }))) };
  }

  // A branch this does not read stops the runs that take it only.
  private side(value: unknown, reading: Reading): Value {
    const { cost } = this;
    try { return this.read(value, reading); }
    catch (error) {
      if (error !== NOT_READ || this.nodes > this.limit) throw error;
      this.cost = cost;
      return this.one("refused", () => ({ free: NONE, run: refuse, refused: true }));
    }
  }
  read(value: unknown, reading: Reading): Value { return this.again(value, reading, () => this.part(value, reading)); }
  private part(value: unknown, reading: Reading): Value {
    this.count();
    if (isTerm(value)) return this.term(termData(value), reading);
    const node = nodeOf(value);
    if (node?.kind === "bind") {
      const { place, kept } = this.bound(node.schema, node.value, reading);
      const body = this.read(node.body, { ...reading, names: new Map(reading.names).set(node.name, place) });
      if (kept === undefined) return body;
      return this.one(`bind|${place.id}|${body.id}`, () => {
        const lets = { kept: [kept, ...body.lets?.kept ?? []], body: body.lets?.body ?? body }, work = this.workOf(lets.kept), run = this.run(lets.body);
        return { free: freeOf([place, body]), lets, run: (frame: Frame) => { work(frame); return run(frame); }, ...typeOf(body) };
      });
    }
    if (node?.kind === "choose") {
      const condition = this.truth(node.condition, reading);
      if ("held" in condition) return this.read(condition.held ? node.yes : node.no, reading);
      const yes = this.apart(() => this.side(node.yes, this.cases(node.condition, reading, true)));
      const no = this.apart(() => this.side(node.no, this.cases(node.condition, reading, false)));
      const whenHeld = this.run(yes.part), otherwise = this.run(no.part), { test } = condition;
      return this.one(`choose|${condition.id}|${yes.part.id}|${yes.cost}|${no.part.id}|${no.cost}`, () => { const type = eitherOf([yes.part, no.part].filter(part => !("refused" in part)).map(part => part.type)); return { free: freeOf([condition, yes.part, no.part]), choice: { condition, yes: { part: yes.part, cost: yes.cost }, no: { part: no.part, cost: no.cost } }, ...type === undefined ? {} : { type }, run: (frame: Frame) => {
        if (test(frame)) { this.spend(yes.cost); return whenHeld(frame); }
        this.spend(no.cost);
        return otherwise(frame);
      } }; });
    }
    if (node?.kind === "map" || node?.kind === "fold") {
      const list = this.read(node.values, reading), values = this.run(list), { element: slot, kept } = this.walkAt(reading.depth), { depth } = reading;
      const element = this.taking(node.element, typeOf({ type: elementType(list.type) }), frame => frame[slot]);
      const names = new Map(reading.names).set(node.name, this.one(`element|${depth}|${schemaKey(node.element)}`, () => ({ slot, path: [], type: { schema: node.element }, free: [slot] })));
      const items = (frame: Frame): readonly unknown[] => {
        const found = values(frame);
        return Array.isArray(found) ? found : refuse();
      };
      if (node.kind === "map") {
        const { part, cost } = this.apart(() => this.read(node.body, { ...reading, depth: depth + 1, names }));
        const body = this.taking(node.output, part, this.run(part));
        return this.one(`map|${depth}|${list.id}|${schemaKey(node.element)}|${part.id}|${schemaKey(node.output)}|${cost}`, () => {
          const free = freeOf([list, { free: part.free.filter(one => one !== slot) }]);
          return { free, type: { list: { schema: node.output } }, run: this.remembered(free, frame => {
          const found = items(frame), answers: unknown[] = [];
          for (let index = 0; index < found.length; index++) {
            this.spend(cost);
            frame[slot] = found[index];
            frame[slot] = element(frame);
            answers.push(body(frame));
          }
          return answers;
        }) }; });
      }
      const seed = this.read(node.initial, reading), initial = this.taking(node.output, seed, this.run(seed));
      const { part, cost } = this.apart(() => this.read(node.body, { ...reading, depth: depth + 1, names: names.set(node.accumulator, this.one(`kept|${depth}|${schemaKey(node.output)}`, () => ({ slot: kept, path: [], type: { schema: node.output }, free: [kept] }))) }));
      const body = this.taking(node.output, part, this.run(part));
      return this.one(`fold|${depth}|${list.id}|${schemaKey(node.element)}|${seed.id}|${part.id}|${schemaKey(node.output)}|${cost}`, () => {
        const free = freeOf([list, seed, { free: part.free.filter(one => one !== slot && one !== kept) }]);
        return { free, type: { schema: node.output }, run: this.remembered(free, frame => {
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
      }) }; });
    }
    if (node?.kind === "construct") {
      const made = this.read(node.value, reading), inner = this.run(made), { schema } = node;
      return this.one(`construct|${made.id}|${schemaKey(schema)}`, () => ({ free: made.free, run: (frame: Frame) => { const result = schema.parse(inner(frame)); return result.success ? result.value : refuse(); } }));
    }
    if (node?.kind === "operation" || node?.kind === "temporal") {
      const leftValue = this.read(node.left, reading), rightValue = this.read(node.right, reading), left = this.run(leftValue), right = this.run(rightValue), free = freeOf([leftValue, rightValue]);
      const key = `${node.kind}|${JSON.stringify(Object.entries(node).filter(([, part]) => ["string", "number", "boolean"].includes(typeof part)).map(([name, part]) => [name, constantKey(part)]))}|${leftValue.id}|${rightValue.id}`;
      if (node.kind === "temporal") return this.one(key, () => ({ free, run: (frame: Frame) => { const a = left(frame), b = right(frame); return evaluate("temporal", node, a, b); } }));
      if (node.operator === "append") return this.one(key, () => ({ free, ...typeOf({ type: leftValue.type === undefined || rightValue.type === undefined ? undefined : { list: eitherOf([elementType(leftValue.type), rightValue.type]) } }), run: (frame: Frame) => {
        const list = left(frame), item = right(frame);
        return Array.isArray(list) ? [...list, item] : refuse();
      } }));
      return this.one(key, () => ({ free, ...typeOf({ type: operationType(node.operator, leftValue, rightValue) }), run: rationalOf(node.operator, leftValue, rightValue, left, right) ?? ((frame: Frame) => { const a = left(frame), b = right(frame); return operate(node, a, b); }) }));
    }
    if (node !== undefined) return refuse();
    if (atom(value)) return this.constant(value);
    if (Array.isArray(value)) {
      const parts = Array.from(value, item => this.read(item, reading));
      if (parts.every((part): part is Value & { value: unknown } => "value" in part)) return this.constant(parts.map(part => part.value));
      return this.one(`list|${parts.map(part => part.id).join()}`, () => { const runs = parts.map(part => this.run(part)), type = eitherOf(parts.map(part => part.type)); return { free: freeOf(parts), ...type === undefined ? {} : { type: { list: type } }, run: (frame: Frame) => runs.map(run => run(frame)) }; });
    }
    const keys = Object.keys(value as object);
    if (keys.includes("__proto__")) return refuse();
    const parts = keys.map(key => this.read((value as Record<string, unknown>)[key], reading));
    if (parts.every((part): part is Value & { value: unknown } => "value" in part)) return this.constant(Object.fromEntries(keys.map((key, index) => [key, (parts[index] as { value: unknown }).value])));
    return this.one(`object|${JSON.stringify(keys)}|${parts.map(part => part.id).join()}`, () => {
    const runs = parts.map(part => this.run(part));
    const type = parts.every(part => part.type !== undefined) ? { type: { fields: new Map(keys.map((key, index) => [key, parts[index]!.type!])) } } : {};
    return { free: freeOf(parts), ...type, run: (frame: Frame) => {
      const built: Record<string, unknown> = {};
      for (let index = 0; index < runs.length; index++) built[keys[index]!] = runs[index]!(frame);
      return built;
    } }; });
  }
}
type Found = ({ readonly value: unknown } | { readonly run: Run }) & { readonly type?: Type };
const NONE: readonly number[] = [];
function freeOf(parts: readonly { readonly free: readonly number[] }[]): readonly number[] {
  let free = NONE;
  for (const part of parts) {
    if (part.free === free || part.free.every(slot => free.includes(slot))) continue;
    free = free.length === 0 ? part.free : [...new Set([...free, ...part.free])];
  }
  return free;
}

// The names a template reads and does not bind itself, which is all that reading it turns on beside the template.
const heads = new WeakMap<object, readonly string[]>();
function headsOf(template: unknown): readonly string[] {
  if (typeof template !== "object" || template === null) return NAMELESS;
  const known = heads.get(template);
  if (known !== undefined) return known;
  const found = headsIn(template);
  heads.set(template, found);
  return found;
}
const NAMELESS: readonly string[] = [];
const allOf = (parts: readonly unknown[]): readonly string[] => parts.reduce<readonly string[]>((all, part) => {
  const more = headsOf(part).filter(name => !all.includes(name));
  return more.length === 0 ? all : all.length === 0 ? more : [...all, ...more];
}, NAMELESS);
const beside = (names: readonly string[], bound: readonly string[]) => names.some(name => bound.includes(name)) ? names.filter(name => !bound.includes(name)) : names;
const together = (a: readonly string[], b: readonly string[]) => { const more = b.filter(name => !a.includes(name)); return more.length === 0 ? a : [...a, ...more]; };
function headsIn(template: object): readonly string[] {
  if (isTerm(template)) return [...new Set(headsOfTerm(termData(template)))];
  const node = nodeOf(template);
  if (node?.kind === "bind") return together(headsOf(node.value), beside(headsOf(node.body), [node.name]));
  if (node?.kind === "map") return together(headsOf(node.values), beside(headsOf(node.body), [node.name]));
  if (node?.kind === "fold") return together(allOf([node.values, node.initial]), beside(headsOf(node.body), [node.name, node.accumulator]));
  if (node?.kind === "choose") return allOf([node.condition, node.yes, node.no]);
  if (node !== undefined) return allOf(childrenOf(template));
  const rule = template as Rule;
  if ((rule.kind === "all" || rule.kind === "any") && typeof rule.element === "string") return together(headsOf(rule.of), beside(headsOf(rule.each), [rule.element]));
  return atom(template) ? NAMELESS : allOf(Object.values(template));
}
const headsOfTerm = (data: TermData): readonly string[] => data.kind === "position" ? data.path.slice(0, 1)
  : data.kind === "linear" ? data.parts.flatMap(part => part.path.slice(0, 1)) : [...data.list.slice(0, 1), ...headsOfTerm(data.index)];

// A value or a schema as a text that two of them share only where nothing read here tells them apart; one not known to be so is told by itself.
const selves = new WeakMap<object, string>();
let named = 0;
const itself = (value: object, key?: () => string): string => {
  let found = selves.get(value);
  if (found === undefined) selves.set(value, found = key?.() ?? `#${++named}`);
  return found;
};
function constantKey(value: unknown): string {
  if (typeof value === "string") return JSON.stringify(value);
  if (typeof value === "function") return itself(value);
  if (typeof value !== "object" || value === null) return Object.is(value, -0) ? "-0" : typeof value === "bigint" ? `${value}n` : String(value);
  if (Array.isArray(value)) return itself(value, () => `[${Array.from(value, constantKey).join()}]`);
  if (value instanceof Rational) return `${value.numerator}/${value.denominator}`;
  return itself(value, Object.getPrototypeOf(value) === Object.prototype && nodeOf(value) === undefined ? () => `{${Object.entries(value).map(([key, item]) => `${JSON.stringify(key)}:${constantKey(item)}`).join()}}` : undefined);
}
function schemaKey(schema: AnySchema): string {
  return itself(schema, () => {
    const { kind, element, shape, schema: inner, values, value, scale, discriminant, variants } = schema as Any;
    if (!plainSchema(schema)) return `#${++named}`;
    switch (kind) {
      case "boolean": case "integer": case "number": case "rational": case "int64": case "string": return kind;
      case "decimal": return `decimal ${scale}`;
      case "enum": return `enum ${JSON.stringify(values)}`;
      case "literal": return `literal ${constantKey(value)}`;
      case "array": return `[${schemaKey(element)}]`;
      case "optional": return `${schemaKey(inner)}?`;
      case "object": return `{${Object.keys(shape).map(key => `${JSON.stringify(key)}:${schemaKey(shape[key])}`).join()}}`;
      case "variants": return `${JSON.stringify(discriminant)}<${Object.keys(variants).map(tag => `${JSON.stringify(tag)}:${schemaKey(variants[tag])}`).join()}>`;
      default: return `#${++named}`;
    }
  });
}
const typeOf = ({ type }: { readonly type?: Type | undefined }): { readonly type?: Type } => type === undefined ? {} : { type };
// An operation either answers the type of its operands or throws, so one operand known to be a rational makes the answer one.
function operationType(operator: string, left: Value, right: Value): Type | undefined {
  if (operator === "quotient") return { kind: "rational" };
  if (operator !== "add" && operator !== "subtract" && operator !== "multiply" && operator !== "divide") return undefined;
  if (isOf(left.type, "rational") || isOf(right.type, "rational")) return { kind: "rational" };
  return operator !== "divide" && isOf(left.type, "integer") && isOf(right.type, "integer") ? { kind: "integer" } : undefined;
}
// The order of two values whose types show that both are numbers of one exact kind, for which nothing need be asked of either.
function orderingOf(left: Value, right: Value): ((a: any, b: any) => number) | undefined {
  const both = (kind: "rational" | "integer") => isOf(left.type, kind) && isOf(right.type, kind);
  return both("integer") ? (a: number, b: number) => a - b : both("rational") ? (a: Rational, b: Rational) => a.comparedTo(b) : undefined;
}
// Arithmetic on two rationals as `operate` does it, which builds a number of any size or throws where there is no room for it: a run that throws is left to the general path.
function rationalOf(operator: string, leftValue: Value, rightValue: Value, left: Run, right: Run): Run | undefined {
  if (!isOf(leftValue.type, "rational") || !isOf(rightValue.type, "rational")) return undefined;
  const a = left as (frame: Frame) => Rational, b = right as (frame: Frame) => Rational;
  switch (operator) {
    case "add": return frame => a(frame).plus(b(frame));
    case "subtract": return frame => a(frame).minus(b(frame));
    case "multiply": return frame => a(frame).times(b(frame));
    default: return undefined;
  }
}

// `counted`: the steps taken by the runs so far, for a caller that stops asking past some number of them.
export interface Counted { steps: number }
const framed = <Answer>(reader: Reader, run: (frame: Frame) => Answer, counted?: Counted): ((...given: unknown[]) => Answer | undefined) => {
  const { cost, frame } = reader;
  return (...given) => {
    for (let index = 0; index < given.length; index++) frame[index] = given[index];
    reader.spent = 0;
    try { reader.spend(cost); return run(frame); }
    catch { return undefined; }
    finally { if (counted !== undefined) counted.steps += reader.spent; }
  };
};

const attempt = <T>(run: () => T): T | undefined => { try { return run(); } catch { return undefined; } };
const nativeOf = (template: unknown): ((scope: unknown) => unknown) | undefined => {
  const node = nodeOf(template);
  return node?.kind === "native" ? node.run as (scope: unknown) => unknown : undefined;
};

// A condition of a law over named values (`{ before, after }`), or over one value itself (`whole`, its schema); `undefined` where it is not read, or where a run of it is not.
export function lawOf(condition: unknown, roots: Readonly<Record<string, AnySchema>>, whole?: AnySchema, counted?: Counted): ((...given: unknown[]) => boolean | undefined) | undefined {
  const run = nativeOf(condition);
  // A function of the values (`plain.ts`) is run as it stands; what it throws or answers that is no boolean is worded by the general path.
  if (run !== undefined) return (...given: unknown[]) => {
    try { const answer = run(whole === undefined ? Object.fromEntries(Object.keys(roots).map((name, index) => [name, given[index]])) : given[0]); return typeof answer === "boolean" ? answer : undefined; }
    catch { return undefined; }
  };
  const reader = new Reader(stepLimitOf(condition));
  // A condition that reads none of them, such as a law over constants a search asks of every state, is worked out once.
  const once = (free: readonly number[], ask: (...given: unknown[]) => boolean | undefined) => {
    if (free.length > 0) return ask;
    let answer: { readonly held: boolean | undefined } | undefined;
    return (...given: unknown[]) => (answer ??= { held: ask(...given) }).held;
  };
  const self = whole === undefined ? {} : { self: reader.root("self", whole) };
  const names = new Map(Object.entries(roots).map(([name, schema]) => [name, reader.root(name, schema)] as const));
  try {
    const node = nodeOf(condition);
    if (node === undefined) {
      const held = reader.truth(condition as Rule, { names, depth: 0, ...self });
      return once(held.free, framed(reader, frame => "held" in held ? held.held : held.test(frame), counted));
    }
    const read = reader.read(condition, { names, depth: 0, ...self }), run = reader.run(read);
    return once(read.free, framed(reader, frame => { const answer = run(frame); return typeof answer === "boolean" ? answer : undefined; }, counted));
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
  const native = nativeOf(machine.update);
  if (native !== undefined) {
    const read = new Map<number, ReturnType<Schema<Command>["parse"]> | undefined>();
    const commandAt = (index: number) => {
      if (!read.has(index)) read.set(index, attempt(() => machine.command.parse(commands[index])));
      return read.get(index);
    };
    return (state, index) => {
      const command = commandAt(index);
      return command?.success ? attempt(() => native({ state, command: command.value })) : undefined;
    };
  }
  let nodes = 0;
  // One reader for every command: what does not turn on the command is read once, and worked out once of each state.
  const reader = new Reader(stepLimitOf(machine.update));
  const programs: (((state: unknown) => unknown) | null | undefined)[] = [];
  const whole = compiledWhole(machine, counted);
  const program = (index: number) => {
    if (nodes > NODE_LIMIT) return null;
    reader.nodes = reader.cost = 0;
    try {
      const command = machine.command.parse(commands[index]);
      if (!command.success) return null;
      if (whole !== undefined) return (state: unknown) => whole(state, command.value);
      const names = new Map<string, Place>([["state", reader.root("state", machine.state as AnySchema)], ["command", reader.constant(command.value, { schema: machine.command as AnySchema })]]);
      const run = reader.run(reader.read(machine.update, { names, depth: 0 }));
      return framed(reader, run, counted);
    } catch { return null; }
    finally { nodes += reader.nodes; }
  };
  return (state, index) => {
    const step = programs[index] === undefined ? programs[index] = program(index) : programs[index];
    return step?.(state);
  };
}
// A large update given more room than one written by hand is read once for every command, and the command is one more value it is given: reading it for each takes longer
// than the choices that turn on the command.
function compiledWhole<State, Command>(machine: Steps<State, Command>, counted?: Counted): ((state: unknown, command: unknown) => unknown) | undefined {
  const limit = stepLimitOf(machine.update);
  if (limit <= STEP_LIMIT) return undefined;
  const reader = new Reader(limit), names = new Map<string, Place>([["state", reader.root("state", machine.state as AnySchema)], ["command", reader.root("command", machine.command as AnySchema)]]);
  try {
    const run = reader.run(reader.read(machine.update, { names, depth: 0 }));
    return reader.nodes < WHOLE_FROM ? undefined : framed(reader, run, counted);
  } catch { return undefined; }
}
