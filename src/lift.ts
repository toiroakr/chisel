// Reads a machine written with values (`plain.ts`) as one written with terms: the source of each function is run on a state that stands for any state, both sides of a choice
// that turns on it are taken, and what comes out is the expression the analyses read. The value of every other name is the one the program holds, so constants, helpers and lists are what they are.
// What it does not read it refuses, saying where; it never guesses.
import { parseSync } from "vite";
import { deepEqual as deepSame } from "./equal.js";
import { integralBounds } from "./domain.js";
import { rootTerm as termOf } from "./rule.js";
import { SpecificationError } from "./behavior.js";
import { registerAt } from "./at-term.js";
import { effect as writtenEffect, machine as writtenMachine, runMachineOutcomes } from "./machine.js";
import type { Machine } from "./machine.js";
import { reach, specifyMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { append, arithmetic, bind, choose, concat, fold, map as mapped } from "./model.js";
import { identityKey } from "./feasibility.js";
import { same as sameValues } from "./plain.js";
import { compare, conditionOf, describeRule, isDecimal, isTerm, pathsRead, rebaseRule, termData } from "./rule.js";
import type { Rule, Term } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { array, boolean, date, datetime, decimal, enumOf, instant, int, int64, jsDate, literal, number, object, rational, rawString, record, string, time, variants } from "./schema.js";
import { isFunction, written } from "./source.js";
import type { Ast } from "./source.js";
import { checks, invariant, mulberry32, sampler, transition } from "./world.js";
import { valuesWritten } from "./machine-constants.js";
import { simulateMachine } from "./simulate.js";

type Any = any; // eslint-disable-line @typescript-eslint/no-explicit-any
// A place of the state or the command, with the schema of what it holds (never an optional: that is a choice between the place and undefined).
class Place { constructor(readonly term: Any, readonly schema: Any) {} }
class Bool { constructor(readonly rule: Rule) {} }
// What an operation answers: `term` where a rule can read it.
// `range`: between which whole numbers it lies; `sums`: those on the way to it that may pass the whole numbers JavaScript adds exactly, where a rule adds without rounding.
class Computed { get expression(): unknown { return this.write(); } constructor(private readonly write: () => unknown, readonly schema: Any, readonly term?: Any, readonly range?: Range, readonly sums: readonly Rule[] = []) {} }
type Range = readonly [number, number];
const SAFE = Number.MAX_SAFE_INTEGER;
const rangeOf = (value: unknown): Range => {
  if (typeof value === "number") return [value, value];
  if (value instanceof Computed && value.range !== undefined) return value.range;
  if (!(value instanceof Place)) return [-SAFE, SAFE];
  const { lower, upper } = integralBounds(value.schema, "value");
  return [Math.max(lower, -SAFE), Math.min(upper ?? SAFE, SAFE)];
};
class Choice { constructor(readonly rule: Rule, readonly yes: unknown, readonly no: unknown) {} }
class Closure { constructor(readonly node: Ast, readonly env: Env, readonly file: string, readonly line: number) {} }
class Performed { constructor(readonly name: string, readonly state: unknown, readonly options: Record<string, unknown>) {} }
// What the source throws is thrown through the reader too, up to the choice one side of which throws: whatever the error passes on the way is not worked out, as it is not when the source runs.
const THROWN = Symbol("thrown");
const attempt = (run: () => unknown): unknown => { try { return run(); } catch (error) { if (error === THROWN) return THROWN; throw error; } };
// Code of the program, or of JavaScript, run on values: what it throws the source would throw.
const native = <T>(run: () => T): T => { try { return run(); } catch (error) { if (error instanceof Unread) throw error; throw THROWN; } };
// What `a?.b` answers inside the chain where `a` is not there: the rest of the chain is not read.
const SKIPPED = Symbol("skipped");
// The names of what is worked out from a list, and of an element and what is carried while that is read.
const WALKS = new Set(["map", "flatMap", "filter", "find", "findIndex", "reduce", "some", "every"]);
const BINDINGS = 3000;
const INSIDE = /^#(let|one|carried)\d/;
// A text no expression writes, refused only where the model answers it: the message of an error the model never throws is none.
class Unwritten { constructor(readonly refusal: Unread) {} }

export class Unread extends SpecificationError {}

// `declared`: the names a block gives a value somewhere, which a function written before that reads only once it stands.
interface Env { readonly names: Map<string, unknown>; readonly declared?: ReadonlySet<string>; readonly outer?: Env; readonly scope?: Readonly<Record<string, unknown>> }
// What is known on the way here: rules that hold and rules that do not, one after another.
interface Facts { readonly key: string; readonly holds: boolean; readonly rule: Rule; readonly next?: Facts }

const keys = new WeakMap<Rule, string>();
const keyOf = (rule: Rule): string => { let key = keys.get(rule); if (key === undefined) keys.set(rule, key = identityKey(rule)); return key; };
const placeKey = (term: Any): string => JSON.stringify(termData(term));
const constantOf = (rule: Any): { place: string; value: unknown; equal: boolean } | undefined =>
  rule.kind === "compare" && (rule.operator === "==" || rule.operator === "!=") && isTerm(rule.left) && !isTerm(rule.right) && (typeof rule.right !== "object" || rule.right === null)
    ? { place: placeKey(rule.left), value: rule.right, equal: rule.operator === "==" } : undefined;

const and = (...rules: Rule[]): Rule => rules.length === 1 ? rules[0]! : conditionOf({ kind: "and", rules: rules.flatMap((rule: Any) => rule.kind === "and" ? rule.rules : [rule]) } as Rule);
const or = (...rules: Rule[]): Rule => rules.length === 1 ? rules[0]! : conditionOf({ kind: "or", rules: rules.flatMap((rule: Any) => rule.kind === "or" ? rule.rules : [rule]) } as Rule);
const not = (rule: Any): Rule => rule.kind === "not" ? rule.rule : rule.kind === "compare" && (rule.operator === "==" || rule.operator === "!=")
  ? compare(rule.operator === "==" ? "!=" : "==", rule.left, rule.right) : conditionOf({ kind: "not", rule } as Rule);

function assume(facts: Facts | undefined, rule: Any, holds: boolean): Facts | undefined {
  if (rule.kind === "not") return assume(facts, rule.rule, !holds);
  if (rule.kind === "and" && holds || rule.kind === "or" && !holds) return rule.rules.reduce((sum: Facts | undefined, part: Rule) => assume(sum, part, holds), facts);
  return { key: keyOf(rule), holds, rule, ...facts === undefined ? {} : { next: facts } };
}
function decide(rule: Any, facts: Facts | undefined): boolean | undefined {
  if (rule.kind === "not") { const inner = decide(rule.rule, facts); return inner === undefined ? undefined : !inner; }
  if (rule.kind === "and" || rule.kind === "or") {
    const stop = rule.kind === "or";
    let open = false;
    for (const part of rule.rules) { const side = decide(part, facts); if (side === stop) return stop; if (side === undefined) open = true; }
    return open ? undefined : !stop;
  }
  const key = keyOf(rule), read = constantOf(rule);
  for (let fact = facts; fact !== undefined; fact = fact.next) {
    if (fact.key === key) return fact.holds;
    const known = read && constantOf(fact.rule);
    if (!read || !known || known.place !== read.place) continue;
    const equals = known.equal === fact.holds;
    if (equals) return Object.is(known.value, read.value) === read.equal;
    if (Object.is(known.value, read.value)) return !read.equal;
  }
  return undefined;
}
// The parts of a rule still open under the facts.
function simplified(rule: Any, facts: Facts | undefined): Rule | boolean {
  const known = decide(rule, facts);
  if (known !== undefined) return known;
  if (rule.kind !== "and" && rule.kind !== "or") return rule;
  const kept = rule.rules.map((part: Rule) => simplified(part, facts)).filter((part: Rule | boolean): part is Rule => typeof part !== "boolean");
  return rule.kind === "and" ? and(...kept) : or(...kept);
}

// What every object answers to without declaring it.
const INHERITED = Object.getOwnPropertyNames(Object.prototype);
const isBoolean = (value: unknown): value is boolean | Bool => typeof value === "boolean" || value instanceof Bool;
const ruleIf = (rule: Rule, yes: boolean | Bool, no: boolean | Bool): boolean | Bool => {
  if (typeof yes === "boolean" && typeof no === "boolean") return yes === no ? yes : new Bool(yes ? rule : not(rule));
  if (yes === true) return new Bool(or(rule, (no as Bool).rule));
  if (yes === false) return new Bool(and(not(rule), (no as Bool).rule));
  if (no === true) return new Bool(or(not(rule), yes.rule));
  if (no === false) return new Bool(and(rule, yes.rule));
  return new Bool(or(and(rule, yes.rule), and(not(rule), no.rule)));
};
const alike = (a: unknown, b: unknown): boolean => Object.is(a, b) || (a instanceof Place && b instanceof Place && placeKey(a.term) === placeKey(b.term)) || (a instanceof Bool && b instanceof Bool && keyOf(a.rule) === keyOf(b.rule));
const symbolic = (value: unknown): boolean => value instanceof Place || value instanceof Bool || value instanceof Computed || value instanceof Choice || value instanceof Performed || value instanceof Unwritten;
// Whether a value holds a symbol somewhere: one that does not is handed to a function of the program as it is.
const holdsSymbol = (value: unknown): boolean => symbolic(value) || value instanceof Closure || (Array.isArray(value) ? value.some(holdsSymbol)
  : typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype && Object.values(value).some(holdsSymbol));
const plainObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value) && !symbolic(value) && !(value instanceof Closure);
const wrapped = (schema: Any): boolean => schema.kind === "optional";
const inner = (schema: Any): Any => wrapped(schema) ? inner(schema.schema) : schema;
const NUMBERS = new Set(["integer", "number"]), OBJECTS = new Set(["object", "variants", "array", "record"]);
// What `===` compares by value; anything else (a Decimal, a Temporal value, a record) it tells apart by identity.
const PRIMITIVES = new Set(["integer", "number", "int64", "string", "enum", "literal", "boolean"]);
const byIdentity = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? !PRIMITIVES.has(value.schema.kind) : typeof value === "object" && value !== null && !symbolic(value);
const TYPES: Readonly<Record<string, string>> = { integer: "number", number: "number", int64: "bigint", string: "string", rawString: "string", enum: "string", decimal: "decimal", boolean: "boolean" };
const typeOf = (value: unknown): string => value instanceof Bool ? "boolean" : value instanceof Place || value instanceof Computed ? value.schema.kind === "literal" ? typeof value.schema.value : TYPES[value.schema.kind] ?? "object" : isDecimal(value) ? "decimal" : typeof value;
// A text nothing put before or after it changes when it is brought to NFC.
const ascii = (text: string): boolean => /^[\x00-\x7f]*$/.test(text); // eslint-disable-line no-control-regex
const plainText = (value: unknown): boolean => typeof value === "string" ? ascii(value) : value instanceof Place ? value.schema.kind === "enum" && value.schema.values.every(ascii) : value instanceof Computed && !value.schema.composed;
const maybeUndefined = (value: unknown): boolean => value === undefined || (value instanceof Choice && [value.yes, value.no].some(maybeUndefined));
// Methods that change what they are called on: run once for both sides of a choice, they would answer for neither.
const CHANGING = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear", "assign", "defineProperty", "defineProperties", "setPrototypeOf", "next"]);

class Reader {
  // What the source would have thrown for: the model read here holds where these do.
  assumed = new Map<string, Rule>();
  private at: Ast; private file = ""; private line = 1; private text = "";
  // The functions read, by their text; a mutant is read with one of them changed.
  constructor(readonly parsed = new Map<string, Ast>()) {}
  private assumes(facts: Facts | undefined, throws: Rule): void {
    const way: Rule[] = [throws];
    for (let fact = facts; fact !== undefined; fact = fact.next) way.unshift(fact.holds ? fact.rule : not(fact.rule));
    const rule = not(and(...way));
    if (pathsRead(rule).some(path => INSIDE.test(path[0]!))) this.refuse("an error that turns on what is worked out from a list the state holds");
    this.assumed.set(keyOf(rule), rule);
  }
  private steps = 0;
  private readonly places = new Map<string, { file: string; line: number; code: string }>();
  // What is worked out from a list: read by a name of its own, and written as a `bind` just outside the first place that reads it.
  private readonly lets = new Map<string, { readonly schema: Any; readonly write: () => unknown; readonly facts: Facts | undefined; readonly needs: readonly string[] }>();
  private readonly bound = new Map<string, string>();
  private made = 0;
  private bindings = 0;
  // Written once where nothing is bound in it, and anew at each place that reads it otherwise, since a binding stands at one place.
  private written(write: () => unknown): () => unknown {
    const before = this.bindings, expression = write();
    return this.bindings === before ? () => expression : write;
  }
  // The names read while something is written only to see which they are.
  private noted: Set<string> | undefined;
  // Those of them that stand outside it, made before `since`; what reads one made inside reads what that one needs.
  private needing(since: number, write: () => void): string[] {
    const outer = this.noted, noted = this.noted = new Set<string>();
    try { write(); } finally { this.noted = outer; }
    return [...noted].filter(name => Number(name.slice(4)) <= since);
  }
  // `facts`: what is known where it is worked out, and so wherever the source reads it.
  private later(schema: Any, facts: Facts | undefined, write: () => unknown, needs = this.needing(this.made, () => { write(); })): unknown {
    const name = `#let${++this.made}`;
    this.lets.set(name, { schema, write, facts, needs });
    return this.place(termOf(name), schema);
  }
  private unbound(rule: Rule): string[] { return [...new Set(pathsRead(rule).map(path => path[0]!))].filter(root => this.lets.has(root) && !this.bound.has(root)); }
  private readonly renamed = (path: readonly string[]): readonly string[] => this.bound.has(path[0]!) ? [this.bound.get(path[0]!)!, ...path.slice(1)] : path;
  private binding(names: readonly string[], write: () => unknown, sure: readonly string[] = names): unknown {
    return this.bindingEach(names.map(name => ({ name, known: sure.includes(name) ? "all" : undefined })), write);
  }
  // `known`: the facts that hold at this place, or that all of those the value was worked out under do, as they do where the source reads it.
  private bindingEach(names: readonly { readonly name: string; readonly known: Facts | "all" | undefined }[], write: () => unknown): unknown {
    const [one, ...rest] = names;
    if (one === undefined) return write();
    const { name, known } = one;
    if (this.bound.has(name)) return this.bindingEach(rest, write);
    const { schema, write: value, facts, needs } = this.lets.get(name)!;
    this.bindings++;
    if (this.noted !== undefined) {
      this.noted.add(name);
      for (const one of needs) this.noted.add(one);
      return this.bindingEach(rest, write);
    }
    // What it reads is bound outside it and once, not anew for each element.
    const open = needs.filter(one => !this.bound.has(one));
    if (open.length > 0) return this.bindingEach([...open.map(one => ({ name: one, known: known === "all" ? facts : known })), one, ...rest], write);
    if (this.bindings > BINDINGS) this.refuse(`walks that read one another more than ${BINDINGS} times`);
    // Bound where the source may not have come to it, it is worked out only where the source would have, and is any value of its kind elsewhere, where nothing reads it.
    const guards: Rule[] = [], plain = settledLists(schema);
    if (known !== "all") for (let fact = facts; fact !== undefined && fact !== known; fact = fact.next) guards.unshift(fact.holds ? fact.rule : not(fact.rule));
    const guarded = ([guard, ...others]: readonly Rule[]): unknown => guard === undefined ? value() : this.chosenOn(guard, () => guarded(others), () => plain.placeholder());
    return bind(plain, guarded(guards) as Any, (local: Any) => {
      this.bound.set(name, (termData(local) as Any).path[0]);
      try { return this.bindingEach(rest, write) as Any; } finally { this.bound.delete(name); }
    });
  }
  // A rule written with what it reads bound around it, and each part bound only where the parts before it leave it open, as it is where the source runs.
  private writtenRule(rule: Any): unknown {
    if (this.unbound(rule).length === 0) return rebaseRule(rule, this.renamed);
    if (rule.kind === "and" || rule.kind === "or") {
      const [first, ...rest] = rule.rules as Rule[], others = rule.kind === "and" ? and(...rest) : or(...rest);
      if (first === undefined) return rule;
      if (rest.length === 0) return this.writtenRule(first);
      return this.chosenOn(first, () => rule.kind === "and" ? this.writtenRule(others) : true, () => rule.kind === "and" ? false : this.writtenRule(others));
    }
    if (rule.kind === "not") return this.chosenOn(rule.rule, () => false, () => true);
    return this.binding(this.unbound(rule), () => rebaseRule(rule, this.renamed), this.surely(rule));
  }
  // What a rule reads whatever its elements are: a condition of each of them may leave the rest of itself unread.
  private surely(rule: Any): readonly string[] { return rule.kind === "all" || rule.kind === "any" ? this.unbound({ ...rule, each: and() } as Rule) : this.unbound(rule); }
  private chosenOn(rule: Any, yes: () => unknown, no: () => unknown): unknown {
    const names = this.unbound(rule);
    if (names.length === 0) return choose(rebaseRule(rule, this.renamed) as Any, yes() as Any, no() as Any);
    if (rule.kind === "not") return this.chosenOn(rule.rule, no, yes);
    if (rule.kind === "and" || rule.kind === "or") { this.bindings++; const held = this.writtenRule(rule); return bind(boolean(), held as Any, (one: Any) => choose(one, yes() as Any, no() as Any) as Any); }
    return this.binding(names, () => choose(rebaseRule(rule, this.renamed) as Any, yes() as Any, no() as Any), this.surely(rule));
  }
  private elementOf(list: unknown): Any { return (list as Place).schema.element; }
  private listLike(value: unknown): value is Place | Computed { return (value instanceof Place || value instanceof Computed) && value.schema.kind === "array"; }
  // A list as a place, whatever worked it out.
  private placed(value: unknown, facts: Facts | undefined): Place {
    if (value instanceof Place) return value;
    return this.later(schemaOf(value, what => this.refuse(what)), facts, () => this.emit(value, facts)) as Place;
  }
  // `step` taken over each element of a list from `seed` on. The schema of what is carried is the one the steps leave as it is.
  private walked(list: unknown, seed: unknown, step: (carried: unknown, element: unknown, facts: Facts | undefined) => unknown, facts: Facts | undefined): unknown {
    const element = this.elementOf(list), refuse = (what: string) => this.refuse(what);
    if (element === NEVER) return seed;
    if (wrapped(element)) return this.refuse("a list whose elements may be left out");
    const before = this.assumed.size, since = this.made, key = ++this.made;
    const one = this.place(termOf(`#one${key}`), element);
    let schema = schemaOf(seed, refuse), last: unknown;
    for (let round = 0, carried = seed; ; round++) {
      if (round > 8) return this.refuse("what a walk over a list carries, whose shape does not settle");
      if (schema === ABSENT || wrapped(schema)) return this.refuse("a walk over a list that carries a value that may be undefined");
      const answer = attempt(() => step(carried, one, facts));
      if (answer === THROWN) return this.refuse("a step over a list that may throw");
      last = answer;
      const next = joined(schema, schemaOf(answer, refuse), refuse);
      if (round > 0 && shapeKey(next) === shapeKey(schema)) break;
      schema = next;
      carried = this.place(termOf(`#carried${key}`), schema);
    }
    const at = this.at, kept = [this.file, this.line, this.text] as const;
    const answer = this.later(schema, facts, () => fold(settledLists(element), settledLists(schema), this.emit(list, facts) as Any, this.emit(seed, facts) as Any, (carried: Any, held: Any) => {
      const now = [this.at, this.file, this.line, this.text] as const;
      [this.at, this.file, this.line, this.text] = [at, ...kept];
      try { return this.emit(step(this.place(carried, schema), this.place(held, element), facts), facts) as Any; } finally { [this.at, this.file, this.line, this.text] = now; }
    }), this.needing(since, () => { this.emit(list, facts); this.emit(seed, facts); this.emit(last, facts); }));
    if (this.assumed.size !== before) return this.refuse("a step over a list that may throw");
    return answer;
  }
  private appended(list: unknown, item: unknown, facts: Facts | undefined): unknown {
    if (Array.isArray(list)) return [...list, item];
    // What the facts settle is not written as a choice, so an item an error above leaves no other way for is there.
    item = this.over(item, facts, one => one);
    const held = (list as Place).schema, refuse = (what: string) => this.refuse(what);
    // Asked only where the list is walked or compared: one that is only kept is held to the schema it is kept under.
    let element: Any;
    return new Computed(this.written(() => append(this.emit(list, facts) as Any, this.emit(item, facts) as Any)), { kind: "array", get element() { return element ??= listOf(joined(bare(held.element), schemaOf(item, refuse), refuse), refuse).element; } });
  }
  private together(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (Array.isArray(a) && Array.isArray(b)) return [...a, ...b];
      if (![a, b].every(list => Array.isArray(list) || this.listLike(list))) return this.refuse("something else than a list put into one");
      if (Array.isArray(b)) return b.reduce((list: unknown, item) => this.appended(list, item, facts), a);
      if (Array.isArray(a) && a.length === 0) return b;
      return this.walked(b, a, (list, item, known) => this.appended(list, item, known), facts);
    }));
  }
  // A list with many sides, or with one worked out, is read as one worked out itself, or each walk of it would be read for every side. Once for each such list:
  // two names for one would double what the next walk reads. What its sides are chosen by holds wherever it is read, so it is written without what is known here.
  private readonly lists = new WeakMap<Choice, unknown>();
  private gathered(value: unknown): unknown {
    if (!(value instanceof Choice)) return value;
    const known = this.lists.get(value);
    if (known !== undefined) return known;
    const worked = (one: unknown): boolean => one instanceof Choice ? worked(one.yes) || worked(one.no) : one instanceof Computed || one instanceof Place && INSIDE.test((termData(one.term) as Any).path?.[0] ?? "");
    const sides = (one: unknown): number => one instanceof Choice ? sides(one.yes) + sides(one.no) : Array.isArray(one) || this.listLike(one) ? 1 : Infinity;
    const count = sides(value);
    if (count === Infinity || count <= 8 && !worked(value)) return value;
    let list: unknown = value;
    try { list = this.later(schemaOf(value, what => this.refuse(what)), undefined, () => this.emit(value)); } catch (error) { if (!(error instanceof Unread)) throw error; }
    this.lists.set(value, list);
    return list;
  }
  // What a list method answers of a list whose length turns on the state.
  private ofList(name: string, list: Place | Computed, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [callback] = args, params = (this.closureOf(callback)?.node.params ?? []) as Ast[], rest = params.some(param => param.type === "RestElement");
    const element = list.schema.element;
    const ask = (...given: unknown[]) => (known: Facts | undefined) => this.call(callback, given, known);
    const wants = (place: number) => rest || params.length > place;
    if (wants(name === "reduce" ? 3 : 2)) return this.refuse(`${name} by a function that is handed the list itself`);
    const counting = wants(name === "reduce" ? 2 : 1);
    // With the place of each element counted beside what is carried, where the function asks for it.
    const walk = (seed: unknown, step: (carried: unknown, one: unknown, index: unknown, known: Facts | undefined) => unknown): unknown => {
      if (!counting && name !== "findIndex") return this.walked(list, seed, (carried, one, known) => step(carried, one, undefined, known), facts);
      const end = this.walked(list, { index: 0, held: seed }, (state, one, known) => {
        // No list holds more, so what is added to the place of an element is added exactly.
        const counted = this.read(state, "index", known), index = counted instanceof Place ? new Place(counted.term, COUNTED) : counted;
        return this.over(step(this.read(state, "held", known), one, index, known), known, (held, inside) => ({ index: this.binary("+", index, 1, inside), held }));
      }, facts);
      return this.read(end, "held", facts);
    };
    switch (name) {
      case "map": {
        if (counting) return walk([], (built, one, index, known) => this.over(ask(one, index)(known), known, (made, inside) => this.appended(built, made, inside)));
        const before = this.assumed.size, since = this.made, made = attempt(() => this.call(callback, [this.place(termOf(`#one${++this.made}`), element)], facts));
        if (made === THROWN) return this.refuse("a step over a list that may throw");
        const output = schemaOf(made, what => this.refuse(what));
        if (wrapped(output) || output === ABSENT) return this.refuse("a list whose elements may be left out");
        const answer = this.later(listOf(output, what => this.refuse(what)), facts, () => mapped(settledLists(element), settledLists(output), this.emit(list, facts) as Any, (one: Any) => this.emit(this.call(callback, [this.place(one, element)], facts), facts) as Any), this.needing(since, () => { this.emit(list, facts); this.emit(made, facts); }));
        return this.assumed.size === before ? answer : this.refuse("a step over a list that may throw");
      }
      case "flatMap": return walk([], (built, one, index, known) => this.together(built, ask(one, index)(known), known));
      case "filter": return walk([], (kept, one, index, known) => this.branch(ask(one, index)(known), known, held => this.appended(kept, one, held), () => kept));
      case "find": return this.read(walk({}, (found, one, index, known) => this.branch(this.strictly(this.read(found, "one", known), undefined, known), known, open => this.branch(ask(one, index)(open), open, () => ({ one }), () => found), () => found)), "one", facts);
      case "findIndex": return walk(-1, (found, one, index, known) => this.branch(this.binary(">=", found, 0, known), known, () => found, open => this.branch(ask(one, index)(open), open, () => index, () => found)));
      case "some": return walk(false, (found, one, index, known) => this.branch(found, known, () => true, open => this.truth(ask(one, index)(open), open)));
      case "every": return walk(true, (held, one, index, known) => this.branch(held, known, open => this.truth(ask(one, index)(open), open), () => false));
      case "reduce": {
        if (args.length < 2) return this.refuse("reduce without what it begins from");
        return walk(args[1], (carried, one, index, known) => ask(carried, one, index)(known));
      }
      default: return this.refuse(`${name} of a list the state holds`);
    }
  }
  standing(key: string): { file: string; line: number; code: string } { return this.places.get(key)!; }

  refuse(what: string): never { throw this.refusal(what); }
  private refusal(what: string): Unread {
    const line = this.line + this.text.slice(0, Math.max(0, (this.at?.start ?? 1) - 1)).split("\n").length - 1;
    return new Unread(`${this.file}:${line}: ${what}${this.at === undefined ? "" : ` (${this.text.slice(this.at.start - 1, this.at.end - 1).split("\n")[0]!.slice(0, 80)})`}`);
  }

  // Every operation is made on both sides of a choice, under what each side knows.
  over(value: unknown, facts: Facts | undefined, build: (value: unknown, facts: Facts | undefined) => unknown): unknown {
    if (!(value instanceof Choice)) return build(value, facts);
    return this.either(value.rule, facts, known => this.over(value.yes, known, build), known => this.over(value.no, known, build));
  }
  private counted(): void { if (++this.steps > 200000) this.refuse("a function that takes more than 200000 steps to read"); }
  either(rule: Rule, facts: Facts | undefined, yes: (facts: Facts | undefined) => unknown, no: (facts: Facts | undefined) => unknown): unknown {
    const known = simplified(rule, facts);
    if (known === true) return yes(facts);
    if (known === false) return no(facts);
    this.counted();
    const a = attempt(() => yes(assume(facts, known, true))), b = attempt(() => no(assume(facts, known, false)));
    if (a === THROWN && b === THROWN) throw THROWN;
    if (a === THROWN && b !== THROWN) { this.assumes(facts, known); return b; }
    if (b === THROWN && a !== THROWN) { this.assumes(facts, not(known)); return a; }
    if (alike(a, b)) return a;
    if (isBoolean(a) && isBoolean(b)) return ruleIf(known, a, b);
    return new Choice(known, a, b);
  }
  truth(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, (value, facts) => {
      if (value instanceof Bool) return value;
      if (value instanceof Place || value instanceof Computed) {
        const { kind } = value.schema;
        if (NUMBERS.has(kind)) return new Bool(this.compared("!=", value, 0, facts));
        if (kind === "string") return new Bool(this.compared("!=", value, ""));
        if (kind === "enum") return value.schema.values.includes("") ? new Bool(this.compared("!=", value, "")) : true;
        if (kind === "literal") return Boolean(value.schema.value);
        if (OBJECTS.has(kind)) return true;
        return this.refuse(`whether a ${kind} counts as true`);
      }
      return Boolean(value);
    });
  }
  // `if`, `?:`, `&&`: on a value that settles, one side; otherwise both.
  branch(test: unknown, facts: Facts | undefined, yes: (facts: Facts | undefined) => unknown, no: (facts: Facts | undefined) => unknown): unknown {
    const truth = this.truth(test, facts);
    if (truth === true) return yes(facts);
    if (truth === false) return no(facts);
    if (truth instanceof Choice) return this.refuse("a condition that answers something else than true or false");
    return this.either((truth as Bool).rule, facts, yes, no);
  }
  private operand(value: unknown): Any {
    if (value instanceof Place) return value.term;
    if (value instanceof Computed) return value.term ?? this.refuse("a comparison of what an operation answers");
    if (typeof value === "string" && value !== value.normalize("NFC")) return this.refuse("a text that is not in NFC");
    if (holdsSymbol(value)) return this.refuse("a comparison of a value that holds places of the state");
    return Object.is(value, -0) ? 0 : value;
  }
  private compared(operator: Any, a: unknown, b: unknown, facts?: Facts): Rule {
    for (const side of [a, b]) if (side instanceof Computed) for (const rounded of side.sums) if (decide(rounded, facts) !== false) this.assumes(facts, rounded);
    const left = this.operand(a), right = this.operand(b);
    if (!isTerm(left)) return compare(({ "<": ">", "<=": ">=", ">": "<", ">=": "<=" } as Any)[operator] ?? operator, right, left);
    return compare(operator, left, right);
  }

  lawOf(answer: Bool): unknown { return this.writtenRule(answer.rule); }
  truthful(name: string, answer: unknown): boolean | Bool { return isBoolean(answer) ? answer : this.refuse(`${name} answers something else than true or false`); }

  place(term: Any, schema: Any): unknown {
    const held = inner(schema);
    if (held.kind === "boolean") return new Bool(compare("==", term, true));
    if (held.kind === "literal") return held.value;
    if (held.kind === "set") return new Place(term, held);
    return new Place(term, held);
  }
  private shapeOf(place: Place, facts: Facts | undefined): { shape: Record<string, Any>; tag?: string } | undefined {
    const { schema } = place;
    if (schema.shape !== undefined) return { shape: schema.shape };
    if (schema.kind !== "variants") return undefined;
    const tags = schema.variantTags.filter((tag: string) => decide(compare("==", place.term[schema.discriminant], tag), facts) !== false);
    return tags.length === 1 ? { shape: schema.variants[tags[0]].shape, tag: tags[0] } : undefined;
  }
  private field(place: Place, key: string, schema: Any, facts: Facts | undefined): unknown {
    if (!isTerm(place.term[key])) return this.refuse(`a field named ${key}, which a term reads as an operator`);
    const read = this.place(place.term[key], schema);
    return wrapped(schema) ? this.either(conditionOf({ kind: "relation", relation: "hasKey", subject: place.term, other: key } as Rule), facts, () => read, () => undefined) : read;
  }
  read(object: unknown, key: unknown, facts: Facts | undefined): unknown {
    object = this.gathered(object);
    return this.over(object, facts, (object, facts) => this.over(key, facts, (key, facts) => {
      if (object === undefined || object === null) throw THROWN;
      if (object instanceof Computed && this.listLike(object)) return this.read(this.placed(object, facts), key, facts);
      if (object instanceof Place) {
        const { schema, term } = object;
        if (schema.kind === "array") {
          if (wrapped(schema.element)) return this.refuse("a list whose elements may be left out");
          if (schema.element === NEVER) return key === "length" ? 0 : undefined;
          if (key === "length") return this.length(object);
          if (typeof key === "number") return key < 0 || !Number.isInteger(key) ? undefined : this.either(this.compared(">", this.length(object), key), facts, () => this.place(term.$at(key), schema.element), () => undefined);
          if (!(key instanceof Place || key instanceof Computed) || key.schema.kind !== "integer") return this.refuse("a list read at something else than a whole number");
          const index = this.operand(key);
          return this.either(and(this.compared(">=", key, 0), compare("<", index, term.$length())), facts, () => this.place(term.$at(index), schema.element), () => undefined);
        }
        if (schema.kind === "string" && key === "length") return this.refuse("the length of a text, which a rule counts in characters and not in UTF-16 units");
        if (typeof key !== "string") return this.refuse("a field whose name is computed from the state");
        if (schema.kind === "variants") {
          if (key === schema.discriminant) return new Place(term[key], enumOf(schema.variantTags));
          const under = (tags: readonly string[], facts: Facts | undefined): unknown => {
            const [tag, ...rest] = tags;
            if (tag === undefined) return undefined;
            const declared = schema.variants[tag].shape[key];
            const mine = (known: Facts | undefined) => declared === undefined ? undefined : this.field(object, key, declared, known);
            return rest.length === 0 ? mine(facts) : this.either(compare("==", term[schema.discriminant], tag), facts, mine, known => under(rest, known));
          };
          return under(schema.variantTags.filter((tag: string) => decide(compare("==", term[schema.discriminant], tag), facts) !== false), facts);
        }
        if (schema.shape === undefined) return this.refuse(`${key} of a ${schema.kind}`);
        return Object.hasOwn(schema.shape, key) ? this.field(object, key, schema.shape[key], facts) : undefined;
      }
      if (symbolic(object) || object instanceof Closure) return this.refuse(`a field of what is computed`);
      if (symbolic(key)) {
        // A list or object written in the source, read at a place of the state: a choice among what it holds.
        const kind = key instanceof Place || key instanceof Computed ? key.schema.kind as string : "";
        const among = (names: readonly (string | number)[], other: () => unknown = () => undefined) => names.reduceRight<(known: Facts | undefined) => unknown>((rest, name) => known => this.either(this.compared("==", key, name, known), known, () => (object as Any)[name], rest), other)(facts);
        // An enum whose every value is a key reads one of them, so the last is what is left.
        const named = (values: readonly string[]) => { const held = values.filter(name => Object.hasOwn(object as object, name)); return held.length === values.length ? among(held.slice(0, -1), () => (object as Any)[held.at(-1)!]) : among(held); };
        if (Array.isArray(object)) return NUMBERS.has(kind) ? among([...object.keys()]) : this.refuse("a list read at something else than a number");
        if (kind !== "enum" && kind !== "string") return this.refuse("a field whose name is no text");
        const proto = Object.getPrototypeOf(object) as object | null;
        if (proto !== null && proto !== Object.prototype) return this.refuse("a field of an object of a class, by a name computed from the state");
        const inherited = proto === null ? [] : INHERITED.filter(name => !Object.hasOwn(object as object, name));
        if (kind === "enum") return ((key as Place).schema.values as string[]).some(name => inherited.includes(name)) ? this.refuse("a name every object answers to") : named((key as Place).schema.values as string[]);
        // Every object answers to these without holding them, so the reading is claimed of the other names.
        if (inherited.length > 0) this.assumes(facts, or(...inherited.map(name => this.compared("==", key, name))));
        return among(Object.keys(object as object));
      }
      return (object as Any)[key as string];
    }));
  }
  private length(place: Place): Computed { const term = place.term.$length(); return new Computed(() => this.emit(new Place(term, { kind: "integer" })), { kind: "integer" }, term, [0, 2 ** 32]); }

  // The fields of an object, each with what it holds; a field that may be left out holds a choice with undefined.
  // `told`: whether the caller tells a field written as undefined from one left out, which a list worked out does not.
  private entriesOf(object: unknown, facts: Facts | undefined, told = true): [string, unknown][] {
    if (object === undefined || object === null) return [];
    if (object instanceof Place) {
      const found = this.shapeOf(object, facts) ?? this.refuse(`the fields of a ${object.schema.kind} whose case is not settled`);
      return [...found.tag === undefined ? [] : [[object.schema.discriminant, found.tag] as [string, unknown]], ...Object.keys(found.shape).filter(key => key !== object.schema.discriminant).map((key): [string, unknown] => {
        const held = this.read(object, key, facts);
        if (told && MIXED.has(object.schema)) return this.refuse("the fields of an object whose order turns on the state");
        return told && MADE.has(found.shape[key]) && maybeUndefined(held) ? this.refuse(`whether ${key}, which may be undefined, is there`) : [key, held];
      })];
    }
    if (symbolic(object)) return this.refuse("the fields of what is computed");
    return Object.entries(object as object);
  }

  same(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (!holdsSymbol(a) && !holdsSymbol(b)) return sameValues(a, b);
      if (a === undefined || b === undefined || a === null || b === null) return a === b;
      if (isBoolean(a) || isBoolean(b)) return isBoolean(a) && isBoolean(b) ? this.sameBooleans(a, b) : false;
      // A rule reads a Decimal and a number, or a text of digits, as one number; values of two types are never the same.
      if (typeOf(a) !== typeOf(b)) return false;
      if (a instanceof Place && b instanceof Place) return new Bool(compare("==", a.term, b.term));
      const list = (value: unknown) => Array.isArray(value) || this.listLike(value);
      if (list(a) || list(b)) return Array.isArray(a) && Array.isArray(b)
        ? a.length === b.length && this.every(a.map((item, index) => (known: Facts | undefined) => this.same(item, (b as unknown[])[index], known)), facts)
        : [a, b].every(one => Array.isArray(one) || this.listLike(one)) ? new Bool(compare("==", this.placed(a, facts).term, this.placed(b, facts).term)) : false;
      if (this.objectLike(a) && this.objectLike(b)) return this.cased(a, facts, (a, facts) => this.cased(b, facts, (b, facts) => {
        const [left, right] = [new Map(this.entriesOf(a, facts, false)), new Map(this.entriesOf(b, facts, false))];
        return this.every([...new Set([...left.keys(), ...right.keys()])].map(key => known => this.same(left.get(key), right.get(key), known)), facts);
      }));
      return new Bool(this.compared("==", a, b, facts));
    }));
  }
  // What is made of an object whose case is not settled is made of each case it may be.
  private cased(value: unknown, facts: Facts | undefined, build: (value: unknown, facts: Facts | undefined) => unknown): unknown {
    return this.over(value, facts, (value, facts) => {
      if (!(value instanceof Place) || value.schema.kind !== "variants") return build(value, facts);
      const is = (tag: string) => compare("==", value.term[value.schema.discriminant], tag);
      const under = (tags: readonly string[], known: Facts | undefined): unknown => tags.length === 1 ? build(value, assume(known, is(tags[0]!), true)) : this.either(is(tags[0]!), known, mine => build(value, mine), others => under(tags.slice(1), others));
      return under(value.schema.variantTags.filter((tag: string) => decide(is(tag), facts) !== false), facts);
    });
  }
  private objectLike(value: unknown): boolean { return plainObject(value) || (value instanceof Place && (value.schema.shape !== undefined || value.schema.kind === "variants")); }
  private sameBooleans(a: boolean | Bool, b: boolean | Bool): boolean | Bool {
    return typeof a === "boolean" ? typeof b === "boolean" ? a === b : a ? b : new Bool(not(b.rule)) : typeof b === "boolean" ? b ? a : new Bool(not(a.rule)) : ruleIf(a.rule, b, new Bool(not(b.rule)));
  }
  every(parts: readonly ((facts: Facts | undefined) => unknown)[], facts: Facts | undefined): unknown {
    const [first, ...rest] = parts;
    return first === undefined ? true : this.branch(first(facts), facts, known => this.every(rest, known), () => false);
  }
  some(parts: readonly ((facts: Facts | undefined) => unknown)[], facts: Facts | undefined): unknown {
    const [first, ...rest] = parts;
    return first === undefined ? false : this.branch(first(facts), facts, () => true, known => this.some(rest, known));
  }

  private strictly(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (!holdsSymbol(a) && !holdsSymbol(b)) return a === b;
      if (byIdentity(a) || byIdentity(b)) {
        if (a === undefined || b === undefined || a === null || b === null || isBoolean(a) || isBoolean(b)) return false;
        return this.refuse("=== compares two objects by identity; write same(a, b)");
      }
      return this.same(a, b, facts);
    }));
  }
  private binary(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    if (operator === "===" || operator === "!==") return this.over(this.strictly(a, b, facts), facts, equal => operator === "===" ? equal : equal instanceof Bool ? new Bool(not(equal.rule)) : !equal);
    if ((operator === "==" || operator === "!=") && b === null) return this.over(a, facts, value => (value === undefined || value === null) === (operator === "=="));
    if (operator === "in" && typeof a !== "string") return this.refuse("a key computed from the state");
    if (operator === "in") return this.holding(b, a as string, facts, true);
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (a instanceof Unwritten || b instanceof Unwritten) return a instanceof Unwritten ? a : b;
      if (!holdsSymbol(a) && !holdsSymbol(b)) return native(() => calculate(operator, a as Any, b as Any));
      const number = (value: unknown) => typeof value === "number" || ((value instanceof Place || value instanceof Computed) && NUMBERS.has(value.schema.kind));
      if (operator === "+" && [a, b].some(value => typeof value === "string" || ((value instanceof Place || value instanceof Computed) && ["string", "enum"].includes(value.schema.kind)))) {
        const text = (value: unknown) => typeof value === "string" || ((value instanceof Place || value instanceof Computed) && ["string", "enum"].includes(value.schema.kind));
        if (!text(a) || !text(b)) return new Unwritten(this.refusal("something else than a text written into a text"));
        return new Computed(this.written(() => concat(this.emit(a) as Any, this.emit(b) as Any)), { kind: "string", ...[a, b].every(plainText) ? {} : { composed: true } });
      }
      if (["<", "<=", ">", ">="].includes(operator)) return number(a) && number(b) ? new Bool(this.compared(operator, a, b, facts)) : this.refuse(`${operator} of anything but numbers`);
      const named = ({ "+": "add", "-": "subtract", "*": "multiply" } as Record<string, Any>)[operator];
      if (named === undefined || !number(a) || !number(b)) return this.refuse(`${operator} of these`);
      const [left, right] = [a instanceof Computed ? a.term : a instanceof Place ? a.term : a, b instanceof Computed ? b.term : b instanceof Place ? b.term : b] as Any[];
      const linear = left === undefined || right === undefined || operator === "*" ? undefined
        : isTerm(left) ? typeof right === "number" && !Number.isInteger(right) ? undefined : operator === "+" ? (left as Any).$plus(right) : (left as Any).$minus(right)
        : operator === "+" && Number.isInteger(left) ? (right as Any).$plus(left) : undefined;
      const whole = [a, b].every(value => typeof value === "number" ? Number.isInteger(value) : (value as Place).schema.kind === "integer");
      const answer = (term?: Any, range?: Range, sums?: readonly Rule[]) => new Computed(this.written(() => arithmetic(named, this.emit(a) as Any, this.emit(b) as Any)), { kind: whole ? "integer" : "number" }, term, range, sums);
      if (!whole || linear === undefined) return answer();
      const [[low, high], [from, to]] = [rangeOf(a), rangeOf(b)], [least, most] = operator === "+" ? [low + from, high + to] : [low - to, high - from];
      const past = [...most > SAFE ? [compare(">", linear, SAFE)] : [], ...least < -SAFE ? [compare("<", linear, -SAFE)] : []];
      return answer(linear, [Math.max(least, -SAFE), Math.min(most, SAFE)], [a, b].flatMap(side => side instanceof Computed ? side.sums : []).concat(past.length === 0 ? [] : [or(...past)]));
    }));
  }

  // `"key" in object`, and `Object.hasOwn`, which does not see what every object answers to.
  private holding(object: unknown, key: string, facts: Facts | undefined, inherited: boolean): unknown {
    return this.cased(object, facts, (object, facts) => {
      if (object === undefined || object === null) throw THROWN;
      if (!holdsSymbol(object)) return native(() => inherited ? key in (object as object) : Object.hasOwn(object as object, key));
      if (inherited && INHERITED.includes(key)) return this.refuse("a name every object answers to");
      if (object instanceof Place) return new Map(this.entriesOf(object, facts)).has(key) ? this.over(this.read(object, key, facts), facts, value => value !== undefined) : false;
      if (!plainObject(object)) return this.refuse("a key looked for in something else than an object");
      return Object.hasOwn(object, key) ? object[key] instanceof Choice && maybeUndefined(object[key]) ? this.refuse("whether an object written with undefined has the key") : true : false;
    });
  }

  // What is handed to the machine: every choice is written where its values differ, a field that may be absent as a choice between the object with it and the object without.
  emit(value: unknown, facts?: Facts): unknown {
    const inside = (held: unknown, known = facts) => this.emit(held, known);
    // A choice settled by the ones around it is not written again.
    const either = (rule: Rule, yes: unknown, no: unknown): unknown => {
      const open = simplified(rule, facts);
      if (typeof open === "boolean") return inside(open ? yes : no);
      // Bound around the whole choice, so that what its sides read of it is not worked out again.
      return this.chosenOn(open, () => inside(yes, assume(facts, open, true)), () => inside(no, assume(facts, open, false)));
    };
    if (value instanceof Choice) return either(value.rule, value.yes, value.no);
    if (value instanceof Place) { const read = compare("==", value.term, 0); return this.binding(this.unbound(read), () => (rebaseRule(read, this.renamed) as Any).left); }
    if (value instanceof Bool) { const rule = simplified(value.rule, facts) as Any; return typeof rule === "boolean" ? rule : this.unbound(rule).length > 0 || this.bound.size > 0 ? this.writtenRule(rule) : rule.kind === "compare" && rule.operator === "==" && rule.right === true ? rule.left : rule; }
    if (value instanceof Computed) return value.expression;
    if (value instanceof Performed) return writtenEffect(value.name, inside(value.state) as Any, Object.fromEntries(Object.entries(value.options).map(([key, option]) => [key, inside(option)])) as Any);
    if (value instanceof Unwritten) throw value.refusal;
    if (value instanceof Closure) return this.refuse("a function answered as a value");
    if (Array.isArray(value)) return value.map(item => inside(item));
    if (!plainObject(value) || Object.getPrototypeOf(value) !== Object.prototype) return value;
    const absent = (held: unknown): boolean => held instanceof Choice && [held.yes, held.no].some(side => side === undefined || absent(side));
    const [key] = Object.entries(value).find(([, held]) => absent(held)) ?? [];
    if (key !== undefined) { const { rule, yes, no } = value[key] as Choice; return either(rule, { ...value, [key]: yes }, { ...value, [key]: no }); }
    return Object.fromEntries(Object.entries(value).filter(([, held]) => held !== undefined).map(([name, held]) => [name, inside(held)]));
  }

  private lookup(env: Env | undefined, name: string): unknown {
    for (let at = env; at !== undefined; at = at.outer) {
      if (at.names.has(name)) return at.names.get(name);
      if (at.declared?.has(name)) return this.refuse(`${name}, read by a function written before it is given its value`);
      if (at.scope !== undefined && Object.hasOwn(at.scope, name)) return at.scope[name];
    }
    if (name === "undefined") return undefined;
    if (name in globalThis) return (globalThis as Any)[name];
    return this.refuse(`${name}, which is not in sight here`);
  }
  closureOf(fn: unknown): Closure | undefined {
    if (fn instanceof Closure) return fn;
    const source = typeof fn === "function" ? written.get(fn) : undefined;
    if (source === undefined) return undefined;
    const key = `${source.file}:${source.line}:${source.code}`;
    let node = this.parsed.get(key);
    this.places.set(key, { file: source.file, line: source.line, code: source.code });
    if (node === undefined) this.parsed.set(key, node = Object.assign(((parseSync("written.ts", `(${source.code})`).program as Any).body[0]?.expression ?? this.refuse("a function that is no TypeScript by itself")) as Ast, { source: source.code }));
    while (node.type === "ParenthesizedExpression") node = Object.assign(node.expression, { source: source.code });
    return new Closure(node, { names: new Map(), scope: source.scope }, source.file, source.line);
  }

  // `each(names, build)` and the like take a function: the values it is called with stay what they are.
  private handed(value: unknown, facts: Facts | undefined): unknown {
    return value instanceof Closure ? (...args: unknown[]) => this.call(value, args, facts) : value;
  }
  call(fn: unknown, args: readonly unknown[], facts: Facts | undefined): unknown {
    this.counted();
    const lifted = typeof fn === "function" ? (fn as Any)[Symbol.for("chisel.lift")] as { name: string; names?: readonly string[] } | undefined : undefined;
    if (lifted !== undefined) return this.known(lifted, args, facts, fn);
    const closure = this.closureOf(fn);
    if (closure === undefined) {
      if (typeof fn !== "function") return this.refuse("a call of what is no function");
      if (!args.some(holdsSymbol)) return native(() => (fn as Any)(...args));
      return this.refuse(`a call of ${fn.name || "a function"}, whose source is not in sight`);
    }
    const { node } = closure;
    if (node.async || node.generator) return this.refuse("a function that answers a promise or a generator");
    const env: Env = { names: new Map(), outer: closure.env };
    const kept = [this.at, this.file, this.line, this.text] as const;
    if (node.source !== undefined || closure.file !== this.file) { this.file = closure.file; this.line = closure.line; if (node.source !== undefined) this.text = node.source; }
    try {
      node.params.forEach((param: Ast, index: number) => param.type === "RestElement" ? this.bindTo(param.argument, args.slice(index), env, facts) : this.bindTo(param, args[index], env, facts));
      if (node.body.type !== "BlockStatement") return this.eval(node.body, env, facts);
      return this.block(node.body.body, env, facts, () => undefined);
    } finally { [this.at, this.file, this.line, this.text] = kept; }
  }
  private known({ name, names = [] }: { name: string; names?: readonly string[] }, args: readonly unknown[], facts: Facts | undefined, fn: unknown): unknown {
    const [a, b, c] = args;
    if (name !== "effect" && !args.some(holdsSymbol)) return native(() => (fn as Any)(...args));
    const has = (set: unknown, key: string, known: Facts | undefined) => this.read(set, key, known);
    const members = (build: (key: string) => unknown) => Object.fromEntries(names.map(key => [key, build(key)]));
    switch (name) {
      case "same": return this.same(a, b, facts);
      case "keep":
        if (!Array.isArray(b) || b.some(key => typeof key !== "string")) return this.refuse("keep of names computed from the state");
        return this.cased(a, facts, (from, known) => {
          if (from === undefined || from === null) throw THROWN;
          if (from instanceof Place) this.entriesOf(from, known);
          // A field the state lacks is not kept; one written as undefined is.
          return Object.fromEntries((b as string[]).filter(key => from instanceof Place || Object.hasOwn(from as object, key)).map(key => [key, this.read(from, key, known)]).filter(([, held]) => held !== undefined || !(from instanceof Place)));
        });
      case "effect": {
        if (typeof a !== "string") return this.refuse("an effect whose name turns on the state");
        // An option that is undefined on one side of a choice is none on that side.
        const settled = (options: Record<string, unknown>, known: Facts | undefined): unknown => {
          const [key, held] = Object.entries(options).find(([, held]) => held instanceof Choice && maybeUndefined(held)) ?? [];
          return key === undefined ? new Performed(a, b, Object.fromEntries(Object.entries(options).filter(([, held]) => held !== undefined))) : this.over(held, known, (one, inside) => settled({ ...options, [key]: one }, inside));
        };
        return this.over(c ?? {}, facts, (options, known) => plainObject(options) ? settled(options, known) : this.refuse("the options of an effect that are no object written out"));
      }
      case "set.union": return members(key => this.some(args.map(set => known => has(set, key, known)), facts));
      case "set.intersection": return members(key => this.every(args.map(set => known => has(set, key, known)), facts));
      case "set.difference": return members(key => this.every([known => has(a, key, known), known => this.not(has(b, key, known), known)], facts));
      case "set.isEmpty": return this.every(names.map(key => known => this.not(has(a, key, known), known)), facts);
      case "set.isSubset": return this.every(names.map(key => known => this.some([inside => this.not(has(a, key, inside), inside), inside => has(b, key, inside)], known)), facts);
      case "set.of": return members(key => this.some(args.map(held => known => this.same(held, key, known)), facts));
      // They hand each name to the function and put what it answers under it, so an answer that stands for any value is only carried.
      case "each": case "set.where": if (args.slice(0, -1).some(holdsSymbol)) return this.refuse(`${name} of names computed from the state`); return native(() => (fn as Any)(...args.map(arg => this.handed(arg, facts))));
      default: return this.refuse(`${name} of what the state holds`);
    }
  }
  private not(value: unknown, facts: Facts | undefined): unknown { return this.over(this.truth(value, facts), facts, truth => truth instanceof Bool ? new Bool(not(truth.rule)) : !truth); }

  private method(object: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    object = this.gathered(object);
    return this.over(object, facts, (object, facts) => {
      if (object === undefined || object === null) throw THROWN;
      const callback = args[0];
      // A list nothing is put into is the empty one.
      if (this.listLike(object) && object.schema.element === NEVER) object = [];
      if (Array.isArray(object) && name === "concat" && args.some(arg => this.listLike(arg) || arg instanceof Choice) || this.listLike(object) && name === "concat") return args.reduce((list, item) => this.together(list, item, facts), object as unknown);
      if (object instanceof Computed && this.listLike(object)) object = this.placed(object, facts);
      if (object instanceof Place && object.schema.kind === "array") {
        const { element } = object.schema;
        // A function whose source is not seen is handed the index and the list too, and may read them.
        if (WALKS.has(name) && this.closureOf(callback) === undefined) return this.refuse(`${name} of a list the state holds, by a function whose source is not in sight`);
        if (["map", "flatMap", "filter", "find", "findIndex", "reduce"].includes(name)) return this.ofList(name, object, args, facts);
        if (wrapped(element)) return this.refuse("a list whose elements may be left out");
        if (name === "every" || name === "some") {
          const asked = this.closureOf(callback)?.node.params as Ast[] | undefined;
          if (asked !== undefined && (asked.length > 1 || asked[0]?.type === "RestElement")) return this.ofList(name, object, args, facts);
          const known = this.made;
          // What is assumed of one element is assumed of each.
          const outer = this.assumed, mine = this.assumed = new Map<string, Rule>();
          try {
            const rule = object.term[name === "every" ? "$all" : "$any"]((item: Any) => {
              const answer = attempt(() => this.truth(this.call(callback, [this.place(item, element)], facts), facts));
              // It throws whatever the element is, so it answers for a list of none.
              if (answer === THROWN) { mine.set("", or()); return name === "every" ? and() : or(); }
              return answer instanceof Bool ? answer.rule : answer === true ? and() : answer === false ? or() : this.refuse("a condition of each element that is not true or false");
            });
            // What is worked out for each element has no name outside the quantifier, so such a condition is asked in a walk.
            if (this.made !== known && pathsRead(rule).some(path => /^#let/.test(path[0]!) && Number(path[0]!.slice(4)) > known)) return this.ofList(name, object, args, facts);
            for (const [key, one] of mine) {
              const each = conditionOf({ ...rule, kind: "all", each: one } as Rule), known: Rule[] = [];
              // What is assumed of one element says what is known on the way to it, but not where it throws whatever the element is.
              if (key === "") for (let fact = facts; fact !== undefined; fact = fact.next) known.push(fact.holds ? not(fact.rule) : fact.rule);
              const assumed = or(...known, each);
              if (pathsRead(assumed).some(path => INSIDE.test(path[0]!))) return this.refuse("an error that turns on what is worked out from a list the state holds");
              outer.set(keyOf(assumed), assumed);
            }
            return new Bool(rule);
          } finally { this.assumed = outer; }
        }
        if (name === "includes" && args.length !== 1) return this.refuse("includes from a place on");
        if (name === "includes" && !PRIMITIVES.has(element.kind)) return this.refuse("includes, which tells objects apart by identity; write some(one => same(one, item))");
        if (name === "includes") return this.over(callback, facts, item => item === undefined || item === null || typeOf(item) !== typeOf(new Place(undefined, element)) ? false : new Bool(conditionOf({ kind: "relation", relation: "includes", subject: object.term, other: this.operand(item) } as Rule)));
        if (name === "at") return this.over(callback, facts, (index, known) => (typeof index === "number" && Number.isInteger(index) || (index instanceof Place || index instanceof Computed) && index.schema.kind === "integer") && rangeOf(index)[0] >= 0 ? this.read(object, index, known) : this.refuse("at of an index that may be negative"));
        return this.refuse(`${name} of a list the state holds`);
      }
      if (symbolic(object)) return this.refuse(`${name} of ${object instanceof Place ? `a ${object.schema.kind}` : "what is computed"}`);
      if (Array.isArray(object)) {
        if (WALKS.has(name) && typeof callback !== "function" && !(callback instanceof Closure)) return symbolic(callback) ? this.refuse(`${name} by a function that turns on the state`) : this.thrown();
        const items = object.map((item, index) => (known: Facts | undefined) => this.call(callback, [item, index, object], known));
        if (name === "every") return this.every(items, facts);
        if (name === "some") return this.some(items, facts);
        if (name === "map") return items.map(item => item(facts));
        if (name === "flatMap") return items.reduce((list: unknown, item) => this.together(this.gathered(list), item(facts), facts), []);
        if (name === "find") return object.reduceRight<(known: Facts | undefined) => unknown>((rest, item, index) => known => this.branch(items[index]!(known), known, () => item, rest), () => undefined)(facts);
        if (name === "findIndex") return object.reduceRight<(known: Facts | undefined) => unknown>((rest, _, index) => known => this.branch(items[index]!(known), known, () => index, rest), () => -1)(facts);
        if (name === "filter") return object.reduce((kept: unknown, item, index) => this.over(this.gathered(kept), facts, (kept, known) => this.branch(items[index]!(known), known, () => this.appended(kept, item, known), () => kept)), []);
        if (name === "reduce" && object.length === 0 && args.length < 2) throw THROWN;
        if (name === "reduce") return object.slice(args.length > 1 ? 0 : 1).reduce((sum, item, index) => this.call(callback, [sum, item, args.length > 1 ? index : index + 1, object], facts), args.length > 1 ? args[1] : object[0]);
        if (name === "includes") return args.length !== 1 ? holdsSymbol(object) || holdsSymbol(callback) ? this.refuse("includes from a place on") : native(() => object.includes(callback, args[1] as number))
          : this.some(object.map(item => known => holdsSymbol(item) || holdsSymbol(callback) ? this.strictly(item, callback, known) : [item].includes(callback)), facts);
      }
      const fn = (object as Any)[name];
      if (CHANGING.has(name) && !written.has(fn)) return this.refuse(`${name}, which changes a value in place`);
      if (object === Math && name === "random" || object === Date && name === "now") return this.refuse(`${name}, which answers otherwise each time`);
      if (typeof fn !== "function") return this.refuse(`${name}, which is no method`);
      if (object === Object && ["keys", "entries", "values"].includes(name)) return this.cased(callback, facts, (held, known) => {
        if (held === undefined || held === null) throw THROWN;
        const entries = held instanceof Place ? this.entriesOf(held, known).filter(([, value]) => value !== undefined) : this.entriesOf(held, known);
        if (entries.some(([, value]) => value instanceof Choice && maybeUndefined(value))) return this.refuse("the keys of an object that turn on the state");
        return name === "entries" ? entries : entries.map(entry => entry[name === "keys" ? 0 : 1]);
      });
      if (object === Object && name === "fromEntries") return Array.isArray(callback) && callback.every(entry => Array.isArray(entry) && typeof entry[0] === "string") ? Object.fromEntries(callback) : this.refuse("fromEntries of keys computed from the state");
      if (object === Object && name === "hasOwn") return typeof args[1] === "string" ? this.holding(callback, args[1], facts, false) : this.refuse("a key computed from the state");
      if (object === Math && (name === "max" || name === "min") && args.some(holdsSymbol)) return args.reduce((left, right) => this.branch(this.binary(name === "max" ? ">=" : "<=", left, right, facts), facts, () => left, () => right));
      if (written.has(fn) || fn[Symbol.for("chisel.lift")] !== undefined) return this.call(fn, args, facts);
      // Code whose source is not read is never run on a symbol, which it would take for a value of its own; these only move the elements about.
      if (holdsSymbol(object) && !(Array.isArray(object) && (["slice", "at", "toReversed"].includes(name) || (name === "concat" && args.every(Array.isArray))))) return this.refuse(`${name} of a list that holds values of the state`);
      const moved = (arg: unknown) => !(arg instanceof Choice || arg instanceof Unwritten || ((arg instanceof Place || arg instanceof Computed) && arg.schema.kind === "array"));
      if (args.some(holdsSymbol) && !(name === "concat" && Array.isArray(object) && args.every(moved))) return this.refuse(`${name}, whose source is not in sight, of what the state holds`);
      return native(() => fn.apply(object, args));
    });
  }

  private thrown(): never { throw THROWN; }
  private bindTo(pattern: Ast, value: unknown, env: Env, facts: Facts | undefined): void {
    switch (pattern.type) {
      case "Identifier": env.names.set(pattern.name, value); return;
      case "AssignmentPattern": this.bindTo(pattern.left, this.over(value, facts, (held, known) => held === undefined ? this.eval(pattern.right, env, known) : held), env, facts); return;
      case "ArrayPattern":
        if (!Array.isArray(value) && !(value instanceof Place && value.schema.kind === "array")) return this.refuse("something else than a list taken apart as one");
        pattern.elements.forEach((element: Ast, index: number) => { if (element !== null) this.bindTo(element, this.read(value, index, facts), env, facts); }); return;
      case "ObjectPattern": {
        const taken: string[] = [];
        // Of what is not there nothing is taken apart, whatever is asked of it.
        value = this.over(value, facts, held => { if (held === undefined || held === null) throw THROWN; return held; });
        for (const property of pattern.properties) {
          if (property.type === "RestElement") { this.bindTo(property.argument, this.cased(value, facts, (held, known) => Object.fromEntries(this.entriesOf(held, known).filter(([key, one]) => !taken.includes(key) && (one !== undefined || !(held instanceof Place))))), env, facts); continue; }
          const key = property.computed ? this.eval(property.key, env, facts) : property.key.name ?? property.key.value;
          if (typeof key !== "string") return this.refuse("a key computed from the state");
          taken.push(key);
          this.bindTo(property.value, this.read(value, key, facts), env, facts);
        }
        return;
      }
      default: this.at = pattern; this.refuse(`a ${pattern.type}`);
    }
  }

  // Statements in turn; `after` is what is run past the last one, so what follows an `if` that answers on one side only is read on the other.
  private block(statements: readonly Ast[], env: Env, facts: Facts | undefined, after: (facts: Facts | undefined) => unknown, leave?: (facts: Facts | undefined) => unknown, all: readonly Ast[] = statements): unknown {
    const declared = new Set<string>();
    const inside: Env = { names: new Map(), declared, outer: env };
    const named = (pattern: Ast): void => {
      if (pattern === null) return;
      if (pattern.type === "Identifier") declared.add(pattern.name);
      else if (pattern.type === "ObjectPattern") for (const property of pattern.properties) named(property.type === "RestElement" ? property.argument : property.value);
      else if (pattern.type === "ArrayPattern") pattern.elements.forEach(named);
      else if (pattern.type === "AssignmentPattern") named(pattern.left);
      else if (pattern.type === "RestElement") named(pattern.argument);
    };
    for (const node of all) {
      if (node.type === "VariableDeclaration") for (const item of node.declarations) named(item.id);
      // A function stands from the start of its block, whatever comes before it.
      if (node.type === "FunctionDeclaration") inside.names.set(node.id.name, new Closure(node, inside, this.file, this.line));
    }
    return this.run(statements, 0, inside, facts, after, leave);
  }
  private run(statements: readonly Ast[], from: number, env: Env, facts: Facts | undefined, after: (facts: Facts | undefined) => unknown, leave?: (facts: Facts | undefined) => unknown): unknown {
    const node = statements[from];
    if (node === undefined) return after(facts);
    const rest = (known: Facts | undefined, names = env) => this.run(statements, from + 1, names, known, after, leave);
    this.at = node;
    switch (node.type) {
      case "ReturnStatement": return node.argument === null ? undefined : this.eval(node.argument, env, facts);
      case "ThrowStatement": throw THROWN;
      case "BreakStatement": return leave === undefined || node.label !== null ? this.refuse("a break out of anything but a switch") : leave(facts);
      case "EmptyStatement": case "TSTypeAliasDeclaration": case "TSInterfaceDeclaration": return rest(facts);
      case "BlockStatement": return this.block(node.body, env, facts, known => rest(known), leave);
      // Read here with the names given a value above it.
      case "FunctionDeclaration": { const inner: Env = { names: new Map(), outer: env }; inner.names.set(node.id.name, new Closure(node, inner, this.file, this.line)); return rest(facts, inner); }
      case "VariableDeclaration": {
        if (node.kind !== "const" && node.declarations.some((item: Ast) => item.init === null)) return this.refuse("a variable given its value later");
        // What follows an `if` is read once for each of its sides, so each reading has names of its own.
        const inner: Env = { names: new Map(), outer: env };
        for (const item of node.declarations) { this.bindTo(item.id, this.eval(item.init, inner, facts), inner, facts); }
        return rest(facts, inner);
      }
      case "IfStatement": return this.branch(this.eval(node.test, env, facts), facts, known => this.run([node.consequent], 0, env, known, rest, leave),
        known => node.alternate === null ? rest(known) : this.run([node.alternate], 0, env, known, rest, leave));
      case "SwitchStatement": {
        const on = this.eval(node.discriminant, env, facts), written: readonly Ast[] = node.cases.flatMap((item: Ast) => item.consequent);
        const past = (known: Facts | undefined) => rest(known);
        const body = (index: number, known: Facts | undefined): unknown => this.block(node.cases.slice(index).flatMap((item: Ast) => item.consequent), env, known, past, past, written);
        const pick = (index: number, known: Facts | undefined): unknown => {
          const item = node.cases[index];
          if (item === undefined) { const other = node.cases.findIndex((one: Ast) => one.test === null); return other < 0 ? rest(known) : body(other, known); }
          return item.test === null ? pick(index + 1, known) : this.branch(this.strictly(on, this.eval(item.test, env, known), known), known, held => body(index, held), left => pick(index + 1, left));
        };
        // A sum or an enum read to its last case has no other left, so the way past every case is not taken where they are all written.
        const values = on instanceof Place && on.schema.kind === "enum" ? on.schema.values as string[] : undefined;
        const cases = node.cases.filter((item: Ast) => item.test !== null).map((item: Ast) => item.test.value);
        if (values !== undefined && values.every(value => cases.includes(value)) && node.cases.every((item: Ast) => item.test === null || item.test.type === "Literal")) {
          const last = node.cases.findLastIndex((item: Ast) => item.test !== null);
          const closing = (index: number, known: Facts | undefined): unknown => index === last ? body(index, assume(known, this.compared("==", on, node.cases[index].test.value), true))
            : node.cases[index].test === null ? closing(index + 1, known) : this.branch(this.strictly(on, node.cases[index].test.value, known), known, held => body(index, held), left => closing(index + 1, left));
          return closing(0, facts);
        }
        return pick(0, facts);
      }
      case "ForOfStatement": {
        const list = this.eval(node.right, env, facts);
        if (!Array.isArray(list) || node.left.type !== "VariableDeclaration") return this.refuse("a loop over anything but a list written in the source");
        const step = (index: number, known: Facts | undefined): unknown => {
          if (index === list.length) return rest(known);
          const inside: Env = { names: new Map(), outer: env };
          this.bindTo(node.left.declarations[0].id, list[index], inside, known);
          return this.run([node.body], 0, inside, known, later => step(index + 1, later));
        };
        return step(0, facts);
      }
      case "ExpressionStatement": if (node.expression.type === "AssignmentExpression" || node.expression.type === "UpdateExpression") { this.at = node; return this.refuse("a variable or a field changed in place"); }
        this.eval(node.expression, env, facts);
        return rest(facts);
      default: return this.refuse(`a ${node.type}`);
    }
  }

  eval(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const outer = this.at;
    this.at = node;
    try { return this.evaluated(node, env, facts); } catch (error) {
      // What a term is not made for (an element picked by an index has no sum, say) is not read.
      if (error instanceof Error && !(error instanceof SpecificationError)) return this.refuse(`what no term says: ${error.message}`);
      throw error;
    } finally { this.at = outer; }
  }
  private evaluated(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const read = (child: Ast, known = facts) => this.eval(child, env, known);
    switch (node.type) {
      case "Literal": return node.regex ? this.refuse("a regular expression") : node.bigint ? BigInt(node.bigint) : node.value;
      case "Identifier": return this.lookup(env, node.name);
      case "TSNonNullExpression": case "ParenthesizedExpression": case "TSAsExpression": case "TSSatisfiesExpression": case "TSInstantiationExpression": return read(node.expression);
      case "ChainExpression": return this.over(read(node.expression), facts, value => value === SKIPPED ? undefined : value);
      case "ArrowFunctionExpression": case "FunctionExpression": return new Closure(node, env, this.file, this.line);
      case "TemplateLiteral": return node.quasis.reduce((text: unknown, quasi: Ast, index: number) => {
        const next = text === "" ? quasi.value.cooked : quasi.value.cooked === "" ? text : this.binary("+", text, quasi.value.cooked, facts);
        const held = node.expressions[index];
        return held === undefined ? next : this.binary("+", next, read(held), facts);
      }, "");
      case "ArrayExpression": return this.list(node, env, facts);
      case "ObjectExpression": return this.object(node.properties, 0, {}, env, facts);
      case "UnaryExpression":
        if (node.operator === "!") return this.not(read(node.argument), facts);
        if (node.operator === "-") return this.over(read(node.argument), facts, (value, known) => typeof value === "number" || typeof value === "bigint" ? -value : this.binary("*", value, -1, known));
        if (node.operator === "void") { read(node.argument); return undefined; }
        return this.refuse(node.operator);
      case "BinaryExpression": return this.binary(node.operator, read(node.left), read(node.right), facts);
      case "ConditionalExpression": return this.branch(read(node.test), facts, known => read(node.consequent, known), known => read(node.alternate, known));
      case "LogicalExpression": {
        const left = read(node.left);
        if (node.operator === "??") return this.over(left, facts, (value, known) => value === undefined || value === null ? read(node.right, known) : value);
        // `a && b` answers `a` itself where it is false, so an absent value stays undefined.
        return this.over(left, facts, (value, known) => this.branch(value, known, held => node.operator === "&&" ? read(node.right, held) : value instanceof Bool ? true : value,
          held => node.operator === "&&" ? value instanceof Bool ? false : value : read(node.right, held)));
      }
      case "MemberExpression": {
        const object = this.gathered(read(node.object));
        const key = (known: Facts | undefined) => node.computed ? read(node.property, known) : node.property.name;
        return this.over(object, facts, (value, known) => value === SKIPPED || ((value === undefined || value === null) && node.optional) ? SKIPPED : this.read(value, key(known), known));
      }
      case "CallExpression": {
        const { callee } = node;
        const args = (known: Facts | undefined) => node.arguments.flatMap((arg: Ast) => {
          if (arg.type !== "SpreadElement") return [read(arg, known)];
          const list = read(arg.argument, known);
          return Array.isArray(list) ? list : this.refuse("a list of the state spread into a call");
        });
        if (callee.type === "MemberExpression") return this.over(this.gathered(read(callee.object)), facts, (object, known) => {
          if (object === SKIPPED || ((object === undefined || object === null) && callee.optional)) return SKIPPED;
          if (node.optional) return this.refuse("a method that may not be there");
          const name = callee.computed ? this.eval(callee.property, env, known) : callee.property.name;
          if (typeof name !== "string") return this.refuse("a method whose name is computed from the state");
          return this.method(object, name, args(known), known);
        });
        return this.over(read(callee), facts, (fn, known) => fn === SKIPPED || ((fn === undefined || fn === null) && node.optional) ? SKIPPED : this.call(fn, args(known), known));
      }
      default: return this.refuse(`a ${node.type}`);
    }
  }
  private object(properties: readonly Ast[], from: number, built: Record<string, unknown>, env: Env, facts: Facts | undefined): unknown {
    const property = properties[from];
    if (property === undefined) return built;
    if (property.type === "SpreadElement") return this.cased(this.eval(property.argument, env, facts), facts, (value, known) => {
      const next = { ...built };
      if (value instanceof Closure) return this.refuse("a function spread into an object");
      for (const [key, held] of isBoolean(value) ? [] : this.entriesOf(value, known)) {
        // A field the state is known to lack is not there to be spread.
        if (held === undefined && value instanceof Place) continue;
        if (!maybeUndefined(held) || !Object.hasOwn(built, key)) next[key] = held;
        // A field the state may lack keeps what stood there; one written as undefined replaces it, and an object made here does not say which of the two it is.
        else if (value instanceof Place) next[key] = this.over(held, known, one => one === undefined ? built[key] : one);
        else if (held === undefined) next[key] = held;
        else return this.refuse("an object with a field that may be undefined spread over one that has the field");
      }
      return this.object(properties, from + 1, next, env, known);
    });
    if (property.kind !== "init" || property.method) return this.refuse("a method or accessor");
    const key = property.computed ? this.eval(property.key, env, facts) : property.key.name ?? String(property.key.value);
    if (typeof key !== "string") return this.refuse("a key computed from the state");
    if (key === "__proto__") return this.refuse("a key that gives an object its prototype");
    const value = this.eval(property.value, env, facts);
    return this.object(properties, from + 1, { ...built, [key]: value }, env, facts);
  }
  private list(node: Ast, env: Env, facts: Facts | undefined): unknown {
    let built: unknown = [];
    for (const element of node.elements) {
      const value = this.eval(element.type === "SpreadElement" ? element.argument : element, env, facts);
      built = element.type === "SpreadElement" ? this.together(built, value, facts) : this.over(built, facts, (list, known) => this.appended(list, value, known));
    }
    return built;
  }
}
const calculate = (operator: string, a: Any, b: Any): unknown => {
  switch (operator) {
    case "+": return a + b; case "-": return a - b; case "*": return a * b; case "/": return a / b; case "%": return a % b; case "**": return a ** b;
    case "<": return a < b; case "<=": return a <= b; case ">": return a > b; case ">=": return a >= b;
    default: throw new Unread(`${operator} is not read`);
  }
};

// The schema of what an expression computes, read off the values it may take: nothing in the source says it, and the types are not looked at.
const ABSENT = { kind: "absent" }, NEVER = { kind: "never" };
function schemaOf(value: unknown, refuse: (what: string) => never): Any {
  if (value === undefined) return ABSENT;
  if (value instanceof Choice) return joined(schemaOf(value.yes, refuse), schemaOf(value.no, refuse), refuse);
  if (value instanceof Computed && value.schema.composed) return refuse("a text put together in a walk, which a rule compares in NFC and JavaScript as it is");
  if (value instanceof Place || value instanceof Computed) return bare(value.schema);
  if (isBoolean(value)) return boolean();
  if (typeof value === "string") return value === value.normalize("NFC") ? literal(value) : refuse("a text that is not in NFC");
  if (typeof value === "number") return !Number.isFinite(value) ? refuse(`${value} carried in a walk`) : Number.isSafeInteger(value) ? int() : number();
  if (typeof value === "bigint") return int64();
  if (isDecimal(value)) return decimal();
  if (Array.isArray(value)) return listOf(value.map(item => schemaOf(item, refuse)).reduce((a, b) => joined(a, b, refuse), NEVER), refuse);
  if (plainObject(value) && Object.getPrototypeOf(value) === Object.prototype) return object(Object.fromEntries(Object.entries(value).map(([key, held]) => { const schema = schemaOf(held, refuse); return [key, key.startsWith("$") ? refuse(`a field named ${key} in what is worked out from a list`) : schema === ABSENT ? refuse("a field written as undefined in what is worked out from a list") : schema]; })) as Any);
  return refuse("a value computed from a list, of a kind that is not read");
}
const listOf = (element: Any, refuse: (what: string) => never): Any => element === ABSENT || wrapped(element) ? refuse("a list whose elements may be left out") : holdsNever(element) ? { kind: "array", element } : array(element);
// The optional fields of an object made in the source: written as undefined and left out read alike in a list worked out, and not where the source asks which fields there are.
const MADE = new WeakSet<object>();
// Objects that hold their fields in one order on one side of a choice and in another on the other.
const MIXED = new WeakSet<object>();
const mixed = (schema: Any, whether: boolean): Any => { if (whether) MIXED.add(schema); return schema; };
const optional = (schema: Any, made: boolean): Any => { const held = inner(schema), one = held.optional?.() ?? { kind: "optional", schema: held }; if (made || MADE.has(schema)) MADE.add(one); return one; };
const COUNTED = int().min(0).max(2 ** 32);
const identities = new WeakMap<object, number>();
let identified = 0;
const holdsNever = (schema: Any): boolean => schema === NEVER || schema.kind === "array" && holdsNever(schema.element) || schema.kind === "optional" && holdsNever(schema.schema)
  || schema.kind === "object" && Object.values(schema.shape).some(holdsNever) || schema.kind === "variants" && Object.values(schema.variants).some(holdsNever);
// Without what bounds it: an accumulator may pass what the list it began from was held to.
function bare(schema: Any): Any {
  switch (schema.kind) {
    case "integer": return int();
    case "number": return number();
    case "string": return string();
    case "enum": return enumOf(schema.values);
    case "optional": return optional(bare(schema.schema), MADE.has(schema));
    case "literal": return typeof schema.value === "string" ? schema : typeof schema.value === "boolean" ? boolean() : typeof schema.value === "number" ? Number.isSafeInteger(schema.value) ? int() : number() : schema;
    case "decimal": return decimal(schema.scale);
    case "int64": return int64();
    case "rational": return rational();
    case "rawString": return rawString();
    case "instant": return instant();
    case "date": return date();
    case "time": return time();
    case "datetime": return datetime();
    case "jsDate": return jsDate();
    case "record": return schema.value === undefined ? schema : record(bare(schema.value));
    case "array": return holdsNever(schema.element) ? { kind: "array", element: schema.element } : array(bare(schema.element));
    case "object": return mixed(object(Object.fromEntries(Object.entries(schema.shape).map(([key, held]) => [key, bare(held)])) as Any), MIXED.has(schema));
    case "variants": return mixed(variants(schema.discriminant, Object.fromEntries(Object.entries(schema.variants).map(([tag, held]) => [tag, bare(held)])) as Any), MIXED.has(schema));
    default: return schema;
  }
}
const shapeKey = (schema: Any): string => {
  switch (schema.kind) {
    case "enum": return `enum ${JSON.stringify([...schema.values].sort())}`;
    case "literal": return `literal ${JSON.stringify(schema.value)}`;
    case "optional": return `${shapeKey(schema.schema)}${MADE.has(schema) ? "??" : "?"}`;
    case "array": return `[${shapeKey(schema.element)}]`;
    case "decimal": return `decimal ${schema.scale}`;
    case "int64": case "rational": case "rawString": case "instant": case "date": case "time": case "datetime": case "jsDate": return schema.kind;
    case "record": if (schema.value !== undefined) return `<${shapeKey(schema.value)}>`; // falls through
    // In the order they stand in, which the source may ask for.
    case "object": if (schema.shape !== undefined) return `${MIXED.has(schema) ? "~" : ""}{${Object.keys(schema.shape).map(key => `${JSON.stringify(key)}:${shapeKey(schema.shape[key])}`).join()}}`;
    case "variants": return `${MIXED.has(schema) ? "~" : ""}${schema.discriminant}|${Object.keys(schema.variants).sort().map(tag => `${JSON.stringify(tag)}${shapeKey(schema.variants[tag])}`).join("|")}`;
    case "integer": case "number": case "string": case "boolean": return schema.kind;
    // Any other kind is one with itself alone: two of them may hold different values.
    default: { let id = identities.get(schema); if (id === undefined) identities.set(schema, id = ++identified); return `${schema.kind} ${id}`; }
  }
};
// Whether the fields of the one stand in the order of the other, as far as both hold them, with those of the other alone after them.
const ordered = (a: object, b: object): boolean => { const all = [...new Set([...Object.keys(a), ...Object.keys(b)])], places = Object.keys(b).map(key => all.indexOf(key)); return places.every((place, index) => index === 0 || places[index - 1]! < place); };
function joined(a: Any, b: Any, refuse: (what: string) => never): Any {
  if (a === NEVER) return b;
  if (b === NEVER || shapeKey(a) === shapeKey(b)) return a;
  if (a === ABSENT) return optional(b, true);
  if (b === ABSENT) return optional(a, true);
  if (wrapped(a) || wrapped(b)) return optional(joined(inner(a), inner(b), refuse), MADE.has(a) || MADE.has(b));
  const texts = (schema: Any): string[] | undefined => schema.kind === "enum" ? schema.values : schema.kind === "literal" && typeof schema.value === "string" ? [schema.value] : undefined;
  const [left, right] = [texts(a), texts(b)];
  if (left !== undefined && right !== undefined) return enumOf([...new Set([...left, ...right])] as Any);
  if ([a, b].every(one => one.kind === "string" || texts(one) !== undefined)) return string();
  if (NUMBERS.has(a.kind) && NUMBERS.has(b.kind)) return number();
  if (a.kind === "array" && b.kind === "array") return listOf(joined(a.element, b.element, refuse), refuse);
  if (a.kind === "object" && b.kind === "object") return mixed(object(Object.fromEntries([...new Set([...Object.keys(a.shape), ...Object.keys(b.shape)])].map(key => [key, joined(a.shape[key] ?? ABSENT, b.shape[key] ?? ABSENT, refuse)])) as Any), MIXED.has(a) || MIXED.has(b) || !ordered(a.shape, b.shape));
  if (a.kind === "decimal" && b.kind === "decimal") return decimal(a.scale === undefined || b.scale === undefined ? undefined : Math.max(a.scale, b.scale));
  if (a.kind === "record" && b.kind === "record") return record(joined(a.value, b.value, refuse));
  if (a.kind === "variants" && b.kind === "variants" && a.discriminant === b.discriminant) {
    const cases = Object.fromEntries([...new Set([...Object.keys(a.variants), ...Object.keys(b.variants)])].map(tag => [tag, joined(a.variants[tag] ?? NEVER, b.variants[tag] ?? NEVER, refuse)]));
    return mixed(variants(a.discriminant, cases as Any), MIXED.has(a) || MIXED.has(b) || Object.values(cases).some(one => MIXED.has(one)));
  }
  // An object written out as a case of a sum is that case.
  for (const [sum, one] of [[a, b], [b, a]]) {
    if (sum.kind !== "variants" || one.kind !== "object") continue;
    const tag = one.shape[sum.discriminant], known = tag?.kind === "literal" && Object.hasOwn(sum.variants, tag.value) ? sum.variants[tag.value] : undefined;
    if (known === undefined) break;
    const { [sum.discriminant]: _tag, ...rest } = one.shape;
    const held = joined(known, object(Object.hasOwn(known.shape, sum.discriminant) ? one.shape : rest), refuse);
    // A case of the state names itself first.
    return mixed(variants(sum.discriminant, { ...sum.variants, [tag.value]: held } as Any), MIXED.has(sum) || MIXED.has(one) || MIXED.has(held) || Object.keys(one.shape)[0] !== sum.discriminant);
  }
  return refuse(`a value that is ${a.kind === "array" ? "a list" : `a ${a.kind}`} on one side and a ${b.kind} on the other`);
}
// The elements of a list no one is put into.
const settledLists = (schema: Any): Any => !holdsNever(schema) ? schema : schema === NEVER ? literal("never") : schema.kind === "array" ? array(settledLists(schema.element)) : schema.kind === "optional" ? optional(settledLists(schema.schema), false)
  : schema.kind === "object" ? object(Object.fromEntries(Object.entries(schema.shape).map(([key, held]) => [key, settledLists(held)])) as Any)
  : schema.kind === "variants" ? variants(schema.discriminant, Object.fromEntries(Object.entries(schema.variants).map(([tag, held]) => [tag, settledLists(held)])) as Any) : schema;

// A condition under which a function of the model throws none of its errors.
export interface Assumption { readonly in: string; readonly holds: Rule; readonly condition: string }
export interface Lifted<State, Command, Event = unknown> {
  readonly specification: MachineSpecification<State, Command, Event>;
  // Where one of these fails the model as written may stop with an error, and the one read here does not say so.
  readonly assumes: readonly Assumption[];
}
const WRITTEN = Symbol.for("chisel.written");
type Laws = Readonly<Record<string, (...values: Any[]) => unknown>>;

// The same specification, written with terms: what proves, translates and mutates a model reads this one.
export function terms<State, Command, Event = unknown>(specification: MachineSpecification<State, Command, Event>): Lifted<State, Command, Event> {
  const read = lifted(specification, new Reader());
  held(specification, read);
  return read;
}
const SAMPLED = 500;
// A condition on a sum too large to work out stops there, which is where it does not hold.
const fails = (one: Assumption, scope: unknown): boolean => { try { return !checks(one.holds, scope); } catch { return true; } };
const shown = (value: unknown): string => JSON.stringify(value, (_, held: unknown) => typeof held === "bigint" ? `${held}n` : held);
// The two are run beside each other before the reading is used: a difference is a mistake of the reader, and no reading at all is better than a wrong one.
// They are run from the states of some runs, and from states drawn whether a run reaches them or not, since a mistake may show in a state few runs come to.
function held<State, Command>(specification: MachineSpecification<State, Command>, { specification: read, assumes }: Lifted<State, Command>): void {
  const machine = specification.machine as Any, discriminant = machine.command.discriminant as string | undefined;
  const { traces = [] } = simulateMachine(specifyMachine(specification.machine), { runs: 200, steps: 10, seed: "terms", traces: 200 }) as { traces?: readonly { steps: readonly { before: Any; after: Any; command: Any; events?: Any }[] }[] };
  const random = mulberry32(1), constants = valuesWritten(read as Any);
  const [states, commands] = [machine.state, machine.command].map(schema => sampler(schema, constants, random)) as [() => Any, () => Any];
  const recorded = (specification.events?.length ?? 0) === 0 ? () => [] : (draw => () => draw() ?? [])(sampler(array(machine.event), constants, random) as () => Any);
  const drawn = Array.from({ length: SAMPLED }, () => ({ before: states(), after: states(), command: commands(), events: recorded() })).flatMap(({ before, after, command, events }) => {
    const [from, to, by] = [machine.state.parse(before), machine.state.parse(after), machine.command.parse(command)];
    return from.success && to.success && by.success ? [{ before: from.value, after: to.value, command: by.value, events }] : [];
  });
  type Asked = { what: string; scope: unknown; run: () => unknown };
  for (const { before, after, command, events = [] } of [...traces.flatMap(({ steps }) => steps), ...drawn]) {
    const both = { state: before, command }, tag = discriminant === undefined ? undefined : command[discriminant] as string;
    const answers = (one: MachineSpecification<State, Command>): Asked[] => [
      { what: "update", scope: both, run: () => {
        const outcomes = runMachineOutcomes(one.machine, before, command), stopped = outcomes.find(outcome => outcome.error !== undefined);
        if (stopped !== undefined) throw stopped.error;
        return outcomes;
      } },
      ...[...one.invariants, ...one.reaches].map(item => ({ what: item.name, scope: before, run: () => checks(item.holds, before) })),
      ...one.transitions.map(item => ({ what: item.name, scope: { before, after }, run: () => checks(item.holds, { before, after }) })),
      ...(one.events ?? []).map(item => ({ what: item.name, scope: { before, command, after, events }, run: () => checks(item.holds, { before, command, after, events }) })),
      ...one.terminal === undefined ? [] : [{ what: "terminal", scope: before, run: () => checks(one.terminal, before) }],
      ...tag === undefined || !Object.hasOwn(one.requires, tag) ? [] : [{ what: `the precondition of ${tag}`, scope: both, run: () => checks((one.requires as Any)[tag], both) }],
    ];
    const ours = answers(read);
    answers(specification).forEach(({ what, scope, run }, index) => {
      const ran = (one: () => unknown): { answer?: unknown; error?: unknown } => { try { return { answer: one() }; } catch (error) { return { error }; } };
      const theirs = ran(run), mine = ran(ours[index]!.run);
      if (theirs.error !== undefined && mine.error !== undefined) return;
      if (theirs.error === undefined && mine.error === undefined && deepSame(mine.answer, theirs.answer)) return;
      // Nothing is claimed of where an assumption fails, and a model that stops at a sum it cannot work out exactly answers nothing wrong.
      // An update that emits commands is asked again for each of them.
      const scopes = what !== "update" ? [scope] : [scope, ...[mine, theirs].flatMap(({ answer = [] }) => (answer as readonly { result?: { steps: readonly { before: unknown; command: unknown }[] } }[])
        .flatMap(({ result }) => (result?.steps ?? []).map(step => ({ state: step.before, command: step.command }))))];
      if (assumes.some(one => one.in === what && scopes.some(asked => fails(one, asked)))) return;
      if (/outside the exact number range|exceeds the safe range/.test(String((mine.error as Error | undefined)?.message))) return;
      if (/evaluation step budget/.test(String((mine.error as Error | undefined)?.message))) throw new Unread(`${what} of ${machine.name} walks lists in more steps than a run of the terms may take`);
      throw new SpecificationError(`terms read ${what} of ${machine.name} as something else than its function answers, from ${shown(before)} by ${shown(command)}${theirs.error === undefined ? "" : `, where it throws (${(theirs.error as Error).message})`}${mine.error === undefined ? "" : `, where the reading throws (${(mine.error as Error).message})`}: this is a mistake of the reader`);
    });
  }
}
function lifted<State, Command, Event>(specification: MachineSpecification<State, Command, Event>, updating: Reader): Lifted<State, Command, Event> {
  registerAt();
  const laws = (specification as Any)[WRITTEN], machine = specification.machine as Any, functions = machine[WRITTEN];
  if (laws === undefined || functions === undefined) throw new SpecificationError("terms takes a specification written with @toiroakr/chisel/plain");
  const readers: [string, Reader][] = [["update", updating]];
  const sourced = (what: string, fn: unknown, by: Reader) => by.closureOf(fn) ?? (() => { throw new Unread(`The source of ${what} is not in sight: write it as a function (\`${what.split(" ").at(-1)}: state => …\`, not as a method \`${what.split(" ").at(-1)}(state) { … }\`), in a file the plugin of @toiroakr/chisel/source reads`); })();
  const answering = (by: Reader, fn: unknown, args: readonly unknown[], facts?: Facts): unknown => { const answer = attempt(() => by.call(fn, args, facts)); return answer === THROWN ? by.refuse("a function that answers nothing but an error") : answer; };
  const update = answering(updating, sourced("update", functions.update, updating), [updating.place(termOf("state"), machine.state), updating.place(termOf("command"), machine.command)]);
  const read = writtenMachine(machine.name, { state: machine.state, command: machine.command, ...machine.event === undefined ? {} : { event: machine.event }, initialFrom: { schema: machine.state }, update: () => updating.emit(update) } as Any) as Any;
  const { initialFrom: _starts, ...body } = read;
  const model = { ...body, initial: machine.initial, ...machine.initialFrom === undefined ? {} : { initialFrom: machine.initialFrom }, ...machine.description === undefined ? {} : { description: machine.description } };
  const law = (name: string, fn: unknown, tag?: string) => (...given: Any[]) => {
    const reader = new Reader();
    readers.push([name, reader]);
    // A precondition is asked of a command of its own case.
    const known = tag === undefined ? undefined : { key: identityKey(compare("==", given[1][machine.command.discriminant], tag)), holds: true, rule: compare("==", given[1][machine.command.discriminant], tag) };
    return lawAnswered(reader, name, fn, given.map((term, index) => reader.place(term, tag !== undefined && index === 1 ? machine.command : machine.state)), known);
  };
  const lawAnswered = (reader: Reader, name: string, fn: unknown, args: readonly unknown[], known?: Facts) => {
    const answer = reader.truthful(name, answering(reader, sourced(name, fn, reader), args, known));
    return typeof answer === "boolean" ? answer ? and() : or() : reader.lawOf(answer);
  };
  // A law of a step takes its parts as the fields of one object.
  const ofStep = (name: string, fn: unknown) => (step: Any) => {
    const reader = new Reader(), schemas: Any = { before: machine.state, command: machine.command, after: machine.state, events: array(machine.event) };
    readers.push([name, reader]);
    return lawAnswered(reader, name, fn, [Object.fromEntries(Object.entries(schemas).map(([part, schema]) => [part, reader.place(step[part], schema)]))]);
  };
  const { invariants = {}, transitions = {}, events = {}, reaches = {}, requires = {}, terminal, ...rest } = laws as { invariants?: Laws; transitions?: Laws; events?: Laws; reaches?: Laws; requires?: Laws; terminal?: unknown };
  const asTerms = specifyMachine(model, {
    ...rest,
    invariants: Object.entries(invariants).map(([name, fn]) => invariant(name, law(name, fn) as Any)),
    transitions: Object.entries(transitions).map(([name, fn]) => transition(name, law(name, fn) as Any)),
    events: Object.fromEntries(Object.entries(events).map(([name, fn]) => [name, ofStep(name, fn)])),
    reaches: Object.entries(reaches).map(([name, fn]) => reach(name, law(name, fn) as Any)),
    requires: Object.fromEntries(Object.entries(requires).map(([tag, fn]) => [tag, law(`the precondition of ${tag}`, fn, tag)])),
    ...terminal === undefined ? {} : { terminal: law("terminal", terminal) },
  } as Any) as MachineSpecification<State, Command, Event>;
  return { specification: asTerms, assumes: readers.flatMap(([name, reader]) => [...reader.assumed.values()].map(holds => ({ in: name, holds, condition: describeRule(holds) }))) };
}

// `assumes`: what must hold for the mutant to throw none of its errors, beyond what the model itself assumes. The model read does not stop where the code would, so a mutant that stands may be one whose code throws there.
export interface Mutant<State, Command> { readonly description: string; readonly specification: MachineSpecification<State, Command>; readonly assumes: readonly Assumption[] }
const SWAPPED: Readonly<Record<string, string>> = { "===": "!==", "!==": "===", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "+": "-", "-": "+", "&&": "||", "||": "&&" };
// The mistakes made in the source of the update and of the functions it calls, one at a time, each worded by the line it stands on; the laws are the ones of the model.
export function* mutants<State, Command>(specification: MachineSpecification<State, Command>): Generator<Mutant<State, Command>> {
  // A goal notices no mistake, so one the reader refuses is no reason to refuse the mutants: each keeps the goals as they were written.
  const laws = (specification as Any)[WRITTEN] as { readonly reaches?: unknown } | undefined;
  const judged = laws?.reaches === undefined ? specification : Object.defineProperty({ ...specification, reaches: [] }, WRITTEN, { value: { ...laws, reaches: {} } });
  const first = new Reader(), original = lifted(judged, first);
  held(judged, original);
  const assumed = new Set(original.assumes.map(one => `${one.in}: ${keyOf(one.holds)}`));
  for (const [key, root] of first.parsed) {
    const { file, line, code } = first.standing(key);
    const changes: { node: Ast; what: string; change: (node: Ast) => Ast }[] = [];
    const text = (node: Ast) => code.slice(node.start - 1, node.end - 1).replace(/\s+/g, " ").slice(0, 60);
    const visit = (node: Ast): void => {
      if (node.type.startsWith("TS") && !["TSAsExpression", "TSNonNullExpression", "TSSatisfiesExpression"].includes(node.type)) return;
      const add = (what: string, change: (node: Ast) => Ast) => changes.push({ node, what: `${what} in \`${text(node)}\``, change });
      if ((node.type === "BinaryExpression" || node.type === "LogicalExpression") && SWAPPED[node.operator] !== undefined) add(`${node.operator} becomes ${SWAPPED[node.operator]}`, one => ({ ...one, operator: SWAPPED[one.operator] }));
      if (node.type === "LogicalExpression" && node.operator === "??") add("what follows ?? is always taken", one => one.right);
      if (node.type === "ConditionalExpression") add("the two sides of ?: are exchanged", one => ({ ...one, consequent: one.alternate, alternate: one.consequent }));
      if (node.type === "IfStatement") add("the condition of if is negated", one => ({ ...one, test: { type: "UnaryExpression", operator: "!", argument: one.test, start: one.test.start, end: one.test.end } }));
      if (node.type === "UnaryExpression" && node.operator === "!") add("! is left out", one => one.argument);
      if (node.type === "Literal" && typeof node.value === "boolean") add(`${node.value} becomes ${!node.value}`, one => ({ ...one, value: !one.value }));
      if (node.type === "Literal" && typeof node.value === "number") add(`${node.value} becomes ${node.value + 1}`, one => ({ ...one, value: one.value + 1 }));
      for (const value of Object.values(node)) for (const child of Array.isArray(value) ? value : [value]) if (child !== null && typeof child === "object" && typeof (child as Ast).type === "string") visit(child as Ast);
    };
    visit(root);
    const copied = (from: Ast, target: Ast, change: (node: Ast) => Ast): Ast => from === target ? change(from)
      : Array.isArray(from) ? from.map(item => copied(item, target, change)) : from !== null && typeof from === "object" && !(from instanceof RegExp) ? Object.fromEntries(Object.entries(from).map(([key, value]) => [key, copied(value, target, change)])) : from;
    for (const { node, what, change } of changes) {
      const reader = new Reader(new Map([...first.parsed, [key, copied(root, node, change)]]));
      const description = `${file}:${line + code.slice(0, node.start - 1).split("\n").length - 1}: ${what}`;
      let changed: Lifted<State, Command>;
      try { changed = lifted(judged, reader); } catch (error) { if (error instanceof SpecificationError) continue; throw error; }
      yield { description, specification: { ...changed.specification, reaches: specification.reaches }, assumes: changed.assumes.filter(one => !assumed.has(`${one.in}: ${keyOf(one.holds)}`)) };
    }
  }
}
