// Reads a machine written with values (`plain.ts`) as one written with terms: the source of each function is run on a state that stands for any state, both sides of a choice
// that turns on it are taken, and what comes out is the expression the analyses read. The value of every other name is the one the program holds, so constants, helpers and lists are what they are.
// What it does not read it refuses, saying where; it never guesses.
import { parseSync } from "vite";
import { deepEqual as deepSame } from "./equal.js";
import { integralBounds } from "./domain.js";
import { rootTerm as termOf } from "./rule.js";
import { SpecificationError } from "./behavior.js";
import { isRational, Rational } from "./exact.js";
import { registerAt } from "./at-term.js";
import { effect as writtenEffect, machine as writtenMachine, runMachineOutcomes } from "./machine.js";
import type { Machine } from "./machine.js";
import { reach, specifyMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { append, arithmetic, bind, choose, concat, fold, map as mapped } from "./model.js";
import type { Expression } from "./model.js";
import { identityKey } from "./feasibility.js";
import { same as sameValues } from "./plain.js";
import { compare, conditionOf, describeRule, isDecimal, isTerm, pathsRead, rebaseRule, termData } from "./rule.js";
import type { Rule, Term } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { array, boolean, date, datetime, decimal, enumOf, instant, int, int64, jsDate, literal, number, object, rational as rationals, rawString, record, string, time, variants } from "./schema.js";
import { LIBRARY } from "./lift-library.js";
import { isFunction, written } from "./source.js";
import type { Ast } from "./source.js";
import { checks, invariant, lawBody, mulberry32, sampler, transition } from "./world.js";
import { valuesWritten } from "./machine-constants.js";
import { compiledOutputs, lawOf } from "./machine-step.js";
import type { Counted } from "./machine-step.js";
import { allowSteps } from "./step-limit.js";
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
// Where a function stands: its file and line, the text it was read from, and the outermost function of that text.
// `called`: where a function of the library is asked, which is what a refusal in it names.
interface Where { readonly file: string; readonly line: number; readonly text: string; readonly root?: Ast; readonly called?: { readonly at: Ast; readonly where: Where } }
class Closure { constructor(readonly node: Ast, readonly env: Env, readonly where: Where) {} }
// A variable given more than one value: what it holds is kept in the store, which each side of a choice changes for itself.
class Cell {}
type Store = ReadonlyMap<Cell, unknown>;
// A Set, or a Map, made by the source: the list of what it holds, each once, or of its entries `{ key, value }`.
class Kept { constructor(readonly kind: "set" | "map", readonly list: unknown) {} }
// The characters of a text (`[...text]`), of which a rule says how many there are.
class Characters { constructor(readonly of: Place) {} }
// The length of a text, which JavaScript counts in UTF-16 units and a rule in characters: both say alike whether there are any.
class Units { constructor(readonly of: Place) {} }
// The sign of a rational, which is all that is read of its numerator.
class Numerator { constructor(readonly of: Place | Computed) {} }
class Performed { constructor(readonly name: string, readonly state: unknown, readonly options: Record<string, unknown>) {} }
// What the source throws is thrown through the reader too, up to the choice one side of which throws: whatever the error passes on the way is not worked out, as it is not when the source runs.
const THROWN = Symbol("thrown");
const attempt = (run: () => unknown): unknown => { try { return run(); } catch (error) { if (error === THROWN) return THROWN; throw error; } };
// Code of the program, or of JavaScript, run on values: what it throws the source would throw.
const native = <T>(run: () => T): T => { try { return run(); } catch (error) { if (error instanceof Unread) throw error; throw THROWN; } };
// What `a?.b` answers inside the chain where `a` is not there: the rest of the chain is not read.
const SKIPPED = Symbol("skipped");
// The names of what is worked out from a list, and of an element and what is carried while that is read.
const WALKS = new Set(["forEach", "map", "flatMap", "filter", "find", "findIndex", "reduce", "some", "every"]);
// How many times what is worked out is written where it is read, before each is written once.
const BINDINGS = 300;
class Crowded extends Error {}
// How many elements a list of the program is read one by one up to.
const LISTED = 8;
const INSIDE = /^#(let|one|carried)\d/;
const insides = new WeakMap<Rule, readonly string[]>();
const insideOf = (rule: Rule): readonly string[] => { let roots = insides.get(rule); if (roots === undefined) insides.set(rule, roots = [...new Set(pathsRead(rule).map(path => path[0]!))].filter(root => INSIDE.test(root))); return roots; };
// A text no expression writes, refused only where the model answers it: the message of an error the model never throws is none.
// `truly`: it counts as true whatever it is, as the set that `add` answers does.
class Unwritten { constructor(readonly refusal: Unread, readonly truly = false) {} }

export class Unread extends SpecificationError {}

// `declared`: the names a block gives a value somewhere, which a function written before that reads only once it stands.
// `lent`: the parameters handed a value its owner changes in place later, which may only be read.
interface Env { readonly lent?: ReadonlySet<string>; readonly names: Map<string, unknown>; readonly declared?: ReadonlySet<string>; readonly outer?: Env; readonly scope?: Readonly<Record<string, unknown>> }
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
  const left = read && leftFor(read.place, facts);
  return left === undefined ? undefined : !left.includes(read!.value) ? !read!.equal : left.length === 1 ? read!.equal : undefined;
}
// The values a place may have where the facts say that it is one of several: undefined where none does.
function leftFor(place: string, facts: Facts | undefined): readonly unknown[] | undefined {
  let left: readonly unknown[] | undefined;
  const taken: unknown[] = [];
  for (let fact = facts; fact !== undefined; fact = fact.next) {
    const rule = fact.rule as Any, known = constantOf(rule);
    if (known !== undefined && known.place === place && known.equal !== fact.holds) taken.push(known.value);
    if (rule.kind !== (fact.holds ? "or" : "and")) continue;
    const ways = rule.rules.map(constantOf) as (ReturnType<typeof constantOf>)[];
    if (ways.every(way => way !== undefined && way.place === place && way.equal === fact.holds)) left = (left ?? ways.map(way => way!.value)).filter(value => ways.some(way => Object.is(way!.value, value)));
  }
  return left?.filter(value => !taken.some(one => Object.is(one, value)));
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
const rational = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? value.schema.kind === "rational" : isRational(value);
const symbolic = (value: unknown): boolean => value instanceof Place || value instanceof Bool || value instanceof Computed || value instanceof Choice || value instanceof Performed || value instanceof Unwritten || value instanceof Numerator || value instanceof Kept || value instanceof Characters || value instanceof Units;
// Whether a value holds a symbol somewhere: one that does not is handed to a function of the program as it is.
const holdsSymbol = (value: unknown): boolean => symbolic(value) || value instanceof Closure || (Array.isArray(value) ? value.some(holdsSymbol)
  : typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype && Object.values(value).some(holdsSymbol));
const workings = new WeakMap<object, boolean>();
// Whether a value holds what is worked out from a list somewhere.
function holdsWorked(value: unknown): boolean {
  if (value instanceof Computed) return true;
  if (value instanceof Place) return pathsRead(compare("==", value.term, 0)).some(path => INSIDE.test(path[0]!));
  if (value instanceof Bool) return insideOf(value.rule).length > 0;
  if (typeof value !== "object" || value === null || value instanceof Closure || isDecimal(value) || isRational(value)) return false;
  let known = workings.get(value);
  if (known === undefined) workings.set(value, known = (value instanceof Choice ? [new Bool(value.rule), value.yes, value.no] : Object.values(value)).some(holdsWorked));
  return known;
}
const plainObject = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value) && !symbolic(value) && !(value instanceof Closure);
const wrapped = (schema: Any): boolean => schema.kind === "optional";
const inner = (schema: Any): Any => wrapped(schema) ? inner(schema.schema) : schema;
const NUMBERS = new Set(["integer", "number"]), OBJECTS = new Set(["object", "variants", "array", "record"]);
// What `===` compares by value; anything else (a Decimal, a Temporal value, a record) it tells apart by identity.
const PRIMITIVES = new Set(["integer", "number", "int64", "string", "enum", "literal", "boolean"]);
const byIdentity = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? !PRIMITIVES.has(value.schema.kind) : value instanceof Kept || value instanceof Characters || typeof value === "object" && value !== null && !symbolic(value);
const TYPES: Readonly<Record<string, string>> = { integer: "number", number: "number", int64: "bigint", string: "string", rawString: "string", enum: "string", decimal: "decimal", rational: "rational", boolean: "boolean" };
const typeOf = (value: unknown): string => { if (value instanceof Unwritten) throw value.refusal; return value instanceof Bool ? "boolean" : value instanceof Place || value instanceof Computed ? value.schema.kind === "literal" ? typeof value.schema.value : TYPES[value.schema.kind] ?? "object" : isDecimal(value) ? "decimal" : isRational(value) ? "rational" : value instanceof Units ? "number" : typeof value; };
// A text nothing put before or after it changes when it is brought to NFC.
// The schemas of a text in another case, which may no longer be in NFC ("J̌" in lower case is two characters that NFC writes as one): JavaScript compares it as it stands, and a rule in NFC.
// A text beside itself in another case is the same either way: a letter that changes does not change back in NFC.
const CASED = new WeakMap<object, string>();
const placed = (place: Place): string => identityKey(compare("==", place.term, ""));
const cased = (value: unknown): boolean => value instanceof Place && CASED.has(value.schema);
const PLAIN = new WeakSet<object>(); // the schemas of such a text, whatever it is put together from
const ascii = (text: string): boolean => /^[\x00-\x7f]*$/.test(text); // eslint-disable-line no-control-regex
const plainText = (value: unknown): boolean => typeof value === "string" ? ascii(value) : value instanceof Place ? value.schema.kind === "enum" && value.schema.values.every(ascii) || PLAIN.has(value.schema) : value instanceof Computed && !value.schema.composed;
const maybeUndefined = (value: unknown): boolean => value === undefined || (value instanceof Choice && [value.yes, value.no].some(maybeUndefined));
// Methods that change what they are called on: run once for both sides of a choice, they would answer for neither.
const GROWING = new Set(["push", "unshift"]);
// Those of them that are read where they change a variable of the function itself.
const IN_PLACE = new Set([...GROWING, "sort", "reverse", "pop", "shift", "splice", "add", "delete", "set", "clear"]);
// The methods read by way of what `lift-library.ts` writes for them.
const WRITTEN_OUT = new Set(["toSorted", "toReversed", "findLast", "findLastIndex", "indexOf", "lastIndexOf", "reduceRight", "join", "flat", "with", "toSpliced"]);
// Over how many values a place may have is read one value at a time, and how many turns a loop takes whose end is such a place.
const VALUES = 32;
// What answers by its arguments alone, and so may be asked for each value they may have.
const PURE = new Set<unknown>([Number, String, parseInt, parseFloat, Number.parseInt, Number.parseFloat, Number.isInteger, Number.isSafeInteger, Number.isFinite, Number.isNaN, Math.floor, Math.ceil, Math.round, Math.trunc, Math.abs, Math.sign, Math.sqrt, Math.hypot, Math.pow, Math.cbrt, Math.log2, Math.log10]);
const WHOLE = new Set<unknown>([Math.floor, Math.ceil, Math.round, Math.trunc]), FINITE = new Set<unknown>([Number.isInteger, Number.isSafeInteger, Number.isFinite]);
const isText = (value: unknown): boolean => typeof value === "string" || ((value instanceof Place || value instanceof Computed) && ["string", "enum"].includes(value.schema.kind));
const textual = (value: unknown): boolean => value instanceof Choice ? textual(value.yes) && textual(value.no) : isText(value);
// A text of which every character comes before the surrogates: a text is before or after it in characters as it is in UTF-16 units.
const basic = (text: string): boolean => /^[\u0000-\ud7ff]*$/.test(text); // eslint-disable-line no-control-regex
const parsedLibrary = new Map<string, Ast>();
const CHANGING = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear", "assign", "defineProperty", "defineProperties", "setPrototypeOf", "next"]);

// The facts of the first that the second knows too.
const sharedBetween = (facts: Facts | undefined, other: Facts | undefined): Facts | undefined => {
  if (facts === undefined || facts === other) return facts;
  const next = sharedBetween(facts.next, other);
  return decide(facts.rule, other) !== facts.holds ? next : next === facts.next ? facts : { key: facts.key, holds: facts.holds, rule: facts.rule, ...next === undefined ? {} : { next } };
};
const madeAt = (name: string): number => Number(name.slice(4));
// The rules of the facts that are not known in `scope`.
const rulesOf = (facts: Facts | undefined, scope: Facts | undefined | string): readonly Rule[] => { const rules: Rule[] = []; for (let fact = facts; fact !== undefined && fact !== scope; fact = fact.next) rules.unshift(fact.holds ? fact.rule : not(fact.rule)); return rules; };
class Reader {
  // What the source would have thrown for: the model read here holds where these do.
  assumed = new Map<string, Rule>();
  private at: Ast; private where: Where = { file: "", line: 1, text: "" };
  // The functions read, by their text; a mutant is read with one of them changed.
  constructor(readonly parsed = new Map<string, Ast>()) {}
  private assumes(facts: Facts | undefined, throws: Rule): void {
    const way: Rule[] = [throws];
    for (let fact = facts; fact !== undefined; fact = fact.next) way.unshift(fact.holds ? fact.rule : not(fact.rule));
    const rule = not(and(...way));
    this.assumed.set(keyOf(rule), rule);
  }
  private steps = 0;
  private readonly places = new Map<string, { file: string; line: number; code: string }>();
  // What is worked out from a list: read by a name of its own, and written as a `bind` just outside the first place that reads it.
  private readonly lets = new Map<string, { readonly schema: Any; readonly write: () => unknown; under: Facts | undefined; readonly needs: readonly string[]; readonly said: string; readonly since: number; readonly reads: () => void }>();
  private store: Store = new Map();
  private bound = new Map<string, string>();
  private made = 0;
  private bindings = 0;
  // How often a name was written that stands for something else at another place.
  private renamings = 0;
  // Written once where nothing is bound in it, and anew at each place that reads it otherwise, since a binding stands at one place.
  private written(write: () => unknown): () => unknown {
    const { at, where } = this;
    let once: { readonly expression: unknown } | undefined;
    return () => {
      if (once !== undefined) return once.expression;
      const before = this.bindings + this.renamings, expression = this.standingBy(at, where, write);
      if (this.bindings + this.renamings === before) once = { expression };
      return expression;
    };
  }
  private standingBy<T>(at: Ast, where: Where, run: () => T): T {
    const kept = [this.at, this.where] as const;
    [this.at, this.where] = [at, where];
    try { return run(); } finally { [this.at, this.where] = kept; }
  }
  // What is written while the names of an element and of what is carried stand for the ones of the walk written.
  private naming(names: Readonly<Record<string, Any>>, write: () => unknown): unknown {
    const before = Object.keys(names).map(name => [name, this.bound.get(name)] as const);
    for (const [name, term] of Object.entries(names)) this.bound.set(name, (termData(term) as Any).path[0]);
    try { return write(); } finally { for (const [name, root] of before) if (root === undefined) this.bound.delete(name); else this.bound.set(name, root); }
  }
  // The names read while something is written only to see which they are.
  private noted: Set<string> | undefined;
  // Those of them that stand outside it, made before `since`; what reads one made inside reads what that one needs.
  private needing(since: number, write: () => void): string[] {
    const outer = this.noted, noted = this.noted = new Set<string>();
    try { write(); } finally { this.noted = outer; }
    return [...noted].filter(name => madeAt(name) <= since);
  }
  // `facts`: what is known where it is worked out, and so wherever the source reads it.
  private later(schema: Any, facts: Facts | undefined, write: () => unknown, reads: () => void = () => { write(); }, since = this.made, name = `#let${++this.made}`): unknown {
    const { at, where } = this, needs = this.needing(since, reads);
    this.lets.set(name, { schema, write: () => this.standingBy(at, where, write), under: facts, needs, since, reads: () => this.standingBy(at, where, reads), said: at === undefined ? name : this.snippet() });
    return this.place(termOf(name), schema);
  }
  private unbound(rule: Rule): string[] { return insideOf(rule).filter(root => this.lets.has(root) && !this.bound.has(root)); }
  private readonly renamed = (path: readonly string[]): readonly string[] => {
    const name = path[0]!;
    if (!INSIDE.test(name)) return path;
    this.renamings++;
    const local = this.bound.get(name);
    if (local !== undefined) return [local, ...path.slice(1)];
    // A comparison with a place nothing is bound to holds without a word, so no such reading leaves here.
    if (this.noted === undefined) throw new SpecificationError(`terms read ${this.lets.get(name)?.said ?? name} where what it is worked out from is not at hand: this is a mistake of the reader`);
    return path;
  };
  private binding(names: readonly string[], write: () => unknown, sure: readonly string[] = names): unknown {
    return this.bindingEach(names.map(name => ({ name, known: sure.includes(name) ? "all" : undefined })), write);
  }
  // `known`: the facts that hold at this place, or that all of those the value was worked out under do, as they do where the source reads it.
  private bindingEach(names: readonly { readonly name: string; readonly known: Facts | "all" | undefined }[], write: () => unknown): unknown {
    const [one, ...rest] = names;
    if (one === undefined) return write();
    const { name, known } = one;
    if (this.bound.has(name)) return this.bindingEach(rest, write);
    const { schema, write: value, under: facts, needs } = this.lets.get(name)!;
    this.bindings++;
    if (this.noted !== undefined) {
      this.noted.add(name);
      if (!this.hoisting) for (const one of needs) this.noted.add(one);
      return this.bindingEach(rest, write);
    }
    // What it reads is bound outside it and once, not anew for each element.
    const open = needs.filter(one => !this.bound.has(one));
    if (open.length > 0) return this.bindingEach([...open.map(one => ({ name: one, known: known === "all" ? facts : known })), one, ...rest], write);
    if (this.bindings > BINDINGS && !this.hoisting) throw new Crowded();
    // Bound where the source may not have come to it, it is worked out only where the source would have, and is any value of its kind elsewhere, where nothing reads it.
    const plain = settledLists(schema), guards = known === "all" ? [] : rulesOf(facts, known);
    const guarded = ([guard, ...others]: readonly Rule[]): unknown => guard === undefined ? value() : this.chosenOn(guard, () => guarded(others), () => plain.placeholder());
    return bind(plain, guarded(guards) as Any, (local: Any) => {
      this.bound.set(name, (termData(local) as Any).path[0]);
      try { return this.bindingEach(rest, write) as Any; } finally { this.bound.delete(name); }
    });
  }
  // Where a model reads what is worked out at many places, each is bound once, in the order the source works them out, at the start of the body that reads them.
  private hoisting = false;
  private readonly wanted = new Map<string, ReadonlySet<string>>();
  // The facts a value is worked out under, beyond those that hold where its walk stands.
  private guards(name: string, scope: Facts | undefined): readonly Rule[] {
    return rulesOf(this.lets.get(name)!.under, scope);
  }
  // The names read by something and by what those are worked out from and under, that stand outside it.
  private wanting(names: Iterable<string>, scope: Facts | undefined, since = Infinity): ReadonlySet<string> {
    const found = new Set<string>(), open = [...names];
    for (let name = open.pop(); name !== undefined; name = open.pop()) {
      if (found.has(name)) continue;
      found.add(name);
      for (const rule of this.guards(name, scope)) open.push(...this.unbound(rule));
      open.push(...this.wants(name));
    }
    return new Set([...found].filter(name => !this.bound.has(name) && madeAt(name) <= since));
  }
  private wants(name: string): ReadonlySet<string> {
    let known = this.wanted.get(name);
    if (known === undefined) {
      const { reads, since, under: facts } = this.lets.get(name)!, { bound } = this;
      // Kept for every place that reads it, so worked out as if nothing were bound yet.
      this.bound = new Map();
      try { this.wanted.set(name, known = this.wanting(this.reading(reads), facts, since)); } finally { this.bound = bound; }
    }
    return known;
  }
  private reading(write: () => void): ReadonlySet<string> {
    const outer = this.noted, noted = this.noted = new Set<string>();
    try { write(); } finally { this.noted = outer; }
    return noted;
  }
  // The body of a walk, or the whole of what is read.
  private scoped(scope: Facts | undefined, write: () => unknown): unknown {
    if (!this.hoisting || this.noted !== undefined) return write();
    const names = [...this.wanting(this.reading(() => { write(); }), scope)].sort((a, b) => madeAt(a) - madeAt(b));
    const from = (index: number): unknown => {
      const name = names[index];
      if (name === undefined) return write();
      const { schema, write: value } = this.lets.get(name)!, plain = settledLists(schema);
      const guarded = ([rule, ...rest]: readonly Rule[]): unknown => rule === undefined ? value() : choose(rebaseRule(rule, this.renamed) as Any, guarded(rest) as Any, plain.placeholder());
      const worked = guarded(this.guards(name, scope));
      this.bindings++;
      return bind(plain, worked as Any, (local: Any) => this.naming({ [name]: local }, () => from(index + 1)) as Any);
    };
    return from(0);
  }
  // Written where each value is first read, or, where that writes one too often, with all of them first.
  whole(write: () => unknown): unknown {
    this.bindings = 0;
    try { return write(); } catch (error) {
      if (!(error instanceof Crowded)) throw error;
      this.hoisting = true;
      this.bindings = 0;
      try { return this.scoped(undefined, write); } finally { this.hoisting = false; }
    }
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
  // The schemas a state and a command are made of, one of which a list of the program may hold values of.
  kinds: readonly Any[] = [];
  // A long list of objects the program writes, as a place: what turns on one of them is then written once, and not for each. Undefined where its elements are of no one kind.
  private listed = 0;
  private readonly tables = new WeakMap<object, { readonly place?: unknown }>();
  private tabled(list: readonly unknown[]): unknown {
    let table = this.tables.get(list);
    if (table === undefined) {
      table = {};
      if (list.length > LISTED && list.every(one => plainObject(one) && !isDecimal(one) && !isRational(one)) && !holdsSymbol(list)) {
        try {
          const schema = this.kinds.find(one => list.every(item => { const read = one.parse(item); return read.success && deepSame(read.value, item); }));
          table = { place: this.later(listOf(schema === undefined ? schemaOf(list, what => this.refuse(what)).element : reordered(bare(schema), list), what => this.refuse(what)), undefined, () => list, undefined, 0, `#let0.${String(++this.listed).padStart(4, "0")}`) };
        } catch (error) { if (!(error instanceof Unread)) throw error; }
      }
      this.tables.set(list, table);
    }
    return table.place;
  }
  // A method of such a list, where what its function answers turns on the state; undefined where it is as well read for each element.
  private walkedOnce(name: string, list: readonly unknown[], args: readonly unknown[], items: readonly ((facts: Facts | undefined) => unknown)[], facts: Facts | undefined): { readonly answer: unknown } | undefined {
    if (name === "reduce" || this.tabled(list) === undefined) return undefined;
    const store = this.store, outer = this.assumed;
    try {
      this.assumed = new Map();
      const turns = items.some(item => holdsSymbol(attempt(() => item(facts))) || this.store !== store || this.assumed.size > 0);
      this.store = store;
      this.assumed = outer;
      return turns ? { answer: this.method(this.tabled(list), name, args, facts) } : undefined;
    } catch (error) {
      if (!(error instanceof Unread)) throw error;
      this.store = store;
      return undefined;
    } finally { this.assumed = outer; }
  }
  private elementOf(list: unknown): Any { return (list as Place).schema.element; }
  private listLike(value: unknown): value is Place | Computed { return (value instanceof Place || value instanceof Computed) && value.schema.kind === "array"; }
  // A list as a place, whatever worked it out.
  private placed(value: unknown, facts: Facts | undefined): Place {
    if (value instanceof Place) return value;
    const before = this.named.get(value as object) ?? new Map<Facts | undefined, Place>(), known = before.get(facts);
    if (known !== undefined) return known;
    const place = this.later(schemaOf(value, what => this.refuse(what)), facts, () => this.emit(value, facts)) as Place;
    if (typeof value === "object" && value !== null) this.named.set(value, before.set(facts, place));
    return place;
  }
  private readonly named = new WeakMap<object, Map<Facts | undefined, Place>>();
  // `step` taken over each element of a list from `seed` on. The schema of what is carried is the one the steps leave as it is.
  // The variables the step gives another value are carried with it, and so is whether a step has thrown.
  private walked(list: unknown, seed: unknown, step: (carried: unknown, element: unknown, facts: Facts | undefined) => unknown, facts: Facts | undefined): unknown {
    const element = this.elementOf(list), refuse = (what: string) => this.refuse(what);
    if (element === NEVER) return seed;
    if (wrapped(element)) return this.refuse("a list whose elements may be left out");
    const at = this.at, since = this.made, key = ++this.made, base = this.store, outer = this.assumed, cells: Cell[] = [];
    const one = this.place(termOf(`#one${key}`), element);
    let boxed = false, flagged = false, last: unknown;
    // One variable changed by a step that answers nothing is carried as it is, so a sum is a fold to a number.
    let alone = seed === undefined;
    const lone = () => alone && boxed && cells.length === 1 && !flagged;
    // A set or a map is carried as the list of what it holds, which a variable that held one holds again in each step.
    const listed = (held: unknown): unknown => held instanceof Kept ? held.list : held;
    const again = (cell: Cell, held: unknown): unknown => { const before = base.get(cell); return before instanceof Kept ? new Kept(before.kind, held) : held; };
    const pack = (value: unknown, store: Store, threw: unknown): unknown => !boxed ? value : lone() ? listed(store.get(cells[0]!)) : Object.fromEntries([["value", value], ...cells.map((cell, index) => [`of${index}`, listed(store.get(cell))]), ["threw", flagged ? threw : undefined]].filter(([, held]) => held !== undefined));
    const opened = (from: unknown): Store => cells.reduce<Store>((store, cell, index) => new Map(store).set(cell, again(cell, lone() ? from : this.read(from, `of${index}`, facts))), base);
    const settled = (): Any => {
      const schema = schemaOf(pack(seed, base, false), refuse);
      if (schema !== ABSENT && !wrapped(schema)) return schema;
      if (lone()) alone = false;
      boxed = true;
      return schemaOf(pack(seed, base, false), refuse);
    };
    let schema = settled();
    try {
      for (let round = 0; ; round++) {
        if (round > 12 + cells.length) return this.refuse("what a walk over a list carries, whose shape does not settle");
        const carried = this.place(termOf(`#carried${key}`), schema), mine = this.assumed = new Map<string, Rule>();
        const start = this.store = opened(carried), held = !boxed ? carried : lone() ? undefined : this.read(carried, "value", facts);
        const answer = attempt(() => step(held, one, facts)), after = answer === THROWN ? start : this.store;
        const changed = [...base.keys()].filter(cell => after.get(cell) !== start.get(cell) && !cells.includes(cell));
        const throws = mine.size > 0 || answer === THROWN;
        if (changed.length > 0 || throws && !flagged) { cells.push(...changed); boxed = true; flagged ||= throws; schema = settled(); continue; }
        if (lone() && answer !== undefined) { alone = false; schema = settled(); continue; }
        const threw = flagged ? this.read(carried, "threw", facts) : undefined, kept = pack(held, start, true);
        last = answer === THROWN ? kept : flagged ? this.either(and(...mine.values()), facts, () => pack(answer, after, threw), () => kept) : pack(answer, after, threw);
        const shape = schemaOf(last, refuse);
        if ((!boxed || lone()) && (shape === ABSENT || wrapped(shape))) { boxed = true; alone = false; schema = settled(); continue; }
        // A sum grows with every step: after a few it is taken to be any whole number.
        const met = joined(schema, shape, refuse), next = round < 3 ? met : bare(met);
        if (shapeKey(next) === shapeKey(schema)) break;
        schema = next;
      }
    } finally { this.assumed = outer; this.store = base; }
    const first = pack(seed, base, false);
    this.at = at;
    const answer = this.later(schema, facts, () => fold(settledLists(element), settledLists(schema), this.emit(list, facts) as Any, this.emit(first, facts) as Any, (carried: Any, held: Any) =>
      this.naming({ [`#carried${key}`]: carried, [`#one${key}`]: held }, () => this.scoped(facts, () => this.emit(last, facts))) as Any), () => { this.emit(list, facts); this.emit(first, facts); this.emit(last, facts); }, since);
    if (!boxed) return answer;
    this.store = opened(answer);
    return this.branch(flagged ? this.read(answer, "threw", facts) : false, facts, () => this.thrown(), known => lone() ? undefined : this.read(answer, "value", known));
  }
  // What a spread, a loop or Array.from takes one after another.
  private iterated(value: unknown, facts: Facts | undefined): unknown {
    if (value instanceof Kept) return value.kind === "set" ? value.list : this.over(this.gathered(value.list, facts), facts, list => Array.isArray(list) ? list.map(one => this.tupled([this.read(one, "key", facts), this.read(one, "value", facts)], facts)) : this.library("entries", [list], facts));
    if (value instanceof Set || typeof value === "string") return [...value];
    if (value instanceof Map) return [...value];
    if (value instanceof Place && value.schema.kind === "enum") return this.valued(value, facts, text => [...text as string])!.answer;
    return value instanceof Place && value.schema.kind === "string" ? cased(value) ? this.refuse("the characters of a text in another case") : new Characters(value) : value;
  }
  // A list of a fixed length whose elements are of no one kind, as an element of a list a model holds: an object with a field for each place, which no source can name.
  private tupled(item: unknown, facts: Facts | undefined): unknown {
    return this.over(item, facts, (item, known) => {
      if (!Array.isArray(item) || item.length === 0) return item;
      const held = item.map(one => this.tupled(one, known));
      try { listOf(held.map(one => schemaOf(one, what => this.refuse(what))).reduce((a, b) => joined(a, b, what => this.refuse(what)), NEVER), what => this.refuse(what)); return held; } catch (error) { if (!(error instanceof Unread)) throw error; }
      return held.some(maybeUndefined) ? item : Object.fromEntries(held.map((one, index) => [`${PLACE}${index}`, one]));
    });
  }
  private appended(list: unknown, item: unknown, facts: Facts | undefined): unknown {
    if (Array.isArray(list)) return [...list, item];
    // What the facts settle is not written as a choice, so an item an error above leaves no other way for is there.
    item = this.over(item, facts, one => one);
    const held = (list as Place).schema, refuse = (what: string) => this.refuse(what);
    item = this.tupled(item, facts);
    // Asked only where the list is walked or compared: one that is only kept is held to the schema it is kept under.
    let element: Any;
    return new Computed(this.written(() => append(this.emit(list, facts) as Any, this.emit(item, facts) as Any)), { kind: "array", get element() { return element ??= listOf(joined(tight(held.element), schemaOf(item, refuse), refuse), refuse).element; } });
  }
  // `[...a, ...b]`; of what is no list nothing is taken.
  private spread(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(b, facts, (b, known) => {
      const list = this.iterated(b, known);
      if (list instanceof Characters && Array.isArray(a) && a.length === 0) return list;
      if (list === undefined || list === null || isBoolean(list) || ["number", "bigint"].includes(typeOf(list))) return this.thrown();
      if (!(list instanceof Choice) && !Array.isArray(list) && !this.listLike(list)) return this.refuse("something else than a list put into one");
      return this.together(a, list, known);
    });
  }
  // `a.concat(b)`, which puts anything but a list into it as it is.
  private together(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (Array.isArray(a) && Array.isArray(b)) return [...a, ...b];
      if (!Array.isArray(a) && !this.listLike(a) || b instanceof Closure || b instanceof Unwritten) return this.refuse("something else than a list put into one");
      if (!Array.isArray(b) && !this.listLike(b)) return isTuple(b) ? this.refuse("a list of unlike values put into a list") : this.appended(a, b, facts);
      if (Array.isArray(b)) return b.reduce((list: unknown, item) => this.appended(list, item, facts), a);
      if (Array.isArray(a) && a.length === 0) return b;
      return this.walked(b, a, (list, item, known) => this.appended(list, item, known), facts);
    }));
  }
  // A list with many sides, or with one worked out, is read as one worked out itself, or each walk of it would be read for every side. Once for each such list:
  // two names for one would double what the next walk reads. What its sides are chosen by holds wherever it is read, so it is written without what is known here.
  private readonly lists = new WeakMap<Choice, unknown>();
  // An object with several sides, of which some hold what is worked out from a list, is worked out once itself before it is given a name, or whatever reads a field of it would be read for every side.
  private readonly objects = new WeakMap<Choice, unknown>();
  // The value worked out before, read here under other facts: it is worked out wherever those known at both places hold, which are the ones it was made under at least.
  // None of them reads what was named after it.
  private again(cache: WeakMap<Choice, unknown>, value: Choice, facts: Facts | undefined): unknown {
    const known = cache.get(value);
    if (!(known instanceof Place)) return known;
    const held = this.lets.get((termData(known.term) as Any).path[0])!, shared = sharedBetween(held.under, facts);
    if (shared !== held.under) { held.under = shared; this.wanted.clear(); }
    return known;
  }
  // One and the same place each time, which the caches of what reads it know it by.
  private readonly inside = new WeakMap<Place, unknown>();
  private opened(held: Place, facts: Facts | undefined): unknown {
    const known = this.inside.get(held), read = known ?? this.read(held, "value", facts);
    if (known === undefined && read instanceof Place) this.inside.set(held, read);
    return read;
  }
  // Written without what is known here, since it is read under other facts as well.
  private workedOnce(value: unknown, facts: Facts | undefined): Place {
    const place = this.later(schemaOf(value, what => this.refuse(what)), undefined, () => this.emit(value)) as Place;
    this.lets.get((termData(place.term) as Any).path[0])!.under = facts;
    return place;
  }
  private gatheredObject(value: unknown, facts: Facts | undefined): unknown {
    if (!(value instanceof Choice)) return value;
    const known = this.again(this.objects, value, facts);
    if (known instanceof Place) return this.opened(known, facts);
    if (known !== undefined) return known;
    const leaves = (one: unknown): readonly unknown[] => one instanceof Choice ? [...leaves(one.yes), ...leaves(one.no)] : [one];
    const sides = leaves(value).filter(one => one !== undefined);
    let object: unknown = value;
    if (sides.length > 2 && sides.every(one => this.objectLike(one)) && sides.some(holdsWorked)) {
      try {
        const held = this.workedOnce({ value }, facts);
        this.objects.set(value, held);
        return this.opened(held, facts);
      } catch (error) { if (!(error instanceof Unread)) throw error; }
    }
    this.objects.set(value, object);
    return object;
  }
  private gathered(value: unknown, facts: Facts | undefined): unknown {
    if (!(value instanceof Choice)) return value;
    const known = this.again(this.lists, value, facts);
    if (known !== undefined) return known;
    const worked = (one: unknown): boolean => one instanceof Choice ? worked(one.yes) || worked(one.no) : one instanceof Computed || one instanceof Place && INSIDE.test((termData(one.term) as Any).path?.[0] ?? "");
    const sides = (one: unknown): number => one instanceof Choice ? sides(one.yes) + sides(one.no) : Array.isArray(one) || this.listLike(one) ? 1 : Infinity;
    const count = sides(value);
    if (count === Infinity || count <= 8 && !worked(value)) return value;
    let list: unknown = value;
    try { list = this.workedOnce(value, facts); } catch (error) { if (!(error instanceof Unread)) throw error; }
    this.lists.set(value, list);
    return list;
  }
  // With the place of each element counted beside what is carried.
  private walkedWith(list: unknown, seed: unknown, step: (carried: unknown, one: unknown, index: unknown, known: Facts | undefined) => unknown, facts: Facts | undefined): unknown {
    const beside = (index: unknown, held: unknown) => held === undefined ? { index } : { index, held };
    const end = this.walked(list, beside(0, seed), (state, one, known) => {
      // No list holds more, so what is added to the place of an element is added exactly.
      const counted = this.read(state, "index", known), index = counted instanceof Place ? new Place(counted.term, COUNTED) : counted;
      return this.over(step(this.read(state, "held", known), one, index, known), known, (held, inside) => beside(this.binary("+", index, 1, inside), held));
    }, facts);
    return this.read(end, "held", facts);
  }
  // What a list method answers of a list whose length turns on the state.
  private ofList(name: string, list: Place | Computed, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [callback] = args, params = (this.closureOf(callback)?.node.params ?? []) as Ast[], rest = params.some(param => param.type === "RestElement");
    const element = list.schema.element;
    const ask = (...given: unknown[]) => (known: Facts | undefined) => this.call(callback, [...given, ...wants(given.length) ? [list] : []], known);
    const wants = (place: number) => rest || params.length > place;
    const counting = wants(name === "reduce" ? 2 : 1);
    const walk = (seed: unknown, step: (carried: unknown, one: unknown, index: unknown, known: Facts | undefined) => unknown): unknown =>
      counting || name === "findIndex" ? this.walkedWith(list, seed, step, facts) : this.walked(list, seed, (carried, one, known) => step(carried, one, undefined, known), facts);
    switch (name) {
      case "map": {
        const each = () => walk([], (built, one, index, known) => this.over(ask(one, index)(known), known, (made, inside) => this.appended(built, made, inside)));
        if (counting) return each();
        const since = this.made, key = ++this.made, base = this.store, outer = this.assumed, mine = this.assumed = new Map<string, Rule>();
        let made: unknown, plain: boolean;
        try { made = attempt(() => this.call(callback, [this.place(termOf(`#one${key}`), element)], facts)); plain = made !== THROWN && mine.size === 0 && this.store === base; } finally { this.assumed = outer; this.store = base; }
        if (!plain) return each();
        made = this.tupled(made, facts);
        const output = schemaOf(made, what => this.refuse(what));
        if (wrapped(output) || output === ABSENT) return this.refuse("a list whose elements may be left out");
        return this.later(listOf(output, what => this.refuse(what)), facts, () => mapped(settledLists(element), settledLists(output), this.emit(list, facts) as Any, (one: Any) =>
          this.naming({ [`#one${key}`]: one }, () => this.scoped(facts, () => this.emit(made, facts))) as Any), () => { this.emit(list, facts); this.emit(made, facts); }, since);
      }
      case "forEach": walk(undefined, (_, one, index, known) => { ask(one, index)(known); return undefined; }); return undefined;
      case "flatMap": return walk([], (built, one, index, known) => this.together(built, ask(one, index)(known), known));
      case "filter": return walk([], (kept, one, index, known) => this.branch(ask(one, index)(known), known, held => this.appended(kept, one, held), () => kept));
      case "find": return this.read(walk({}, (found, one, index, known) => this.branch(this.strictly(this.read(found, "one", known), undefined, known), known, open => this.branch(ask(one, index)(open), open, () => ({ one }), () => found), () => found)), "one", facts);
      case "findIndex": return walk(-1, (found, one, index, known) => this.branch(this.binary(">=", found, 0, known), known, () => found, open => this.branch(ask(one, index)(open), open, () => index, () => found)));
      case "some": return walk(false, (found, one, index, known) => this.branch(found, known, () => true, open => this.truth(ask(one, index)(open), open)));
      case "every": return walk(true, (held, one, index, known) => this.branch(held, known, open => this.truth(ask(one, index)(open), open), () => false));
      case "reduce": {
        if (args.length < 2) return this.library(counting ? "reduceAt" : "reduce", [list, callback], facts);
        return walk(args[1], (carried, one, index, known) => ask(carried, one, index)(known));
      }
      default: return this.refuse(`${name} of a list the state holds`);
    }
  }
  standing(key: string): { file: string; line: number; code: string } { return this.places.get(key)!; }

  refuse(what: string): never { throw this.refusal(what); }
  private refusal(what: string): Unread {
    return new Unread(`${this.standingAt()}: ${what}${this.at === undefined ? "" : ` (${this.snippet()})`}`);
  }
  // Where the source stands that is read: a function of the library stands where it is asked.
  private seen(): { readonly at: Ast; readonly where: Where } { let { at, where } = this; while (where.called !== undefined) ({ at, where } = where.called); return { at, where }; }
  private snippet(): string { const { at, where } = this.seen(); return where.text.slice(at.start - 1, at.end - 1).split("\n")[0]!.slice(0, 80); }
  private standingAt(): string {
    const { at, where } = this.seen();
    return `${where.file}:${where.line + where.text.slice(0, Math.max(0, (at?.start ?? 1) - 1)).split("\n").length - 1}`;
  }
  private library(name: keyof typeof LIBRARY, args: readonly unknown[], facts: Facts | undefined): unknown { return this.call(this.libraryFunction(name), args, facts); }
  private libraryFunction(name: keyof typeof LIBRARY): Closure {
    let node = parsedLibrary.get(name);
    if (node === undefined) { node = (parseSync("library.ts", `(${LIBRARY[name]})`).program as Any).body[0].expression as Ast; while (node.type === "ParenthesizedExpression") node = node.expression; parsedLibrary.set(name, node!); }
    return new Closure(node, { names: new Map() }, { file: "", line: 1, text: LIBRARY[name], root: node, called: { at: this.at, where: this.where } });
  }
  // What is made of a place that has a few values only is made of each of them: an enum, or a whole number between bounds that lie close together. Undefined for any other.
  private valued(value: unknown, facts: Facts | undefined, build: (value: unknown, facts: Facts | undefined) => unknown): { readonly answer: unknown } | undefined {
    const values = this.valuesOf(value);
    if (values === undefined) return undefined;
    const left = values.filter(one => decide(this.compared("==", value, one, facts), facts) !== false);
    const under = (index: number, known: Facts | undefined): unknown => index >= left.length - 1 ? build(left[index] ?? values[0], known) : this.either(this.compared("==", value, left[index], known), known, inside => build(left[index], inside), others => under(index + 1, others));
    return { answer: under(0, facts) };
  }
  private valuesOf(value: unknown): readonly unknown[] | undefined {
    if (!(value instanceof Place || value instanceof Computed)) return undefined;
    if (value.schema.kind === "enum") return value.schema.values as string[];
    if (value.schema.kind !== "integer") return undefined;
    const [low, high] = rangeOf(value);
    return high - low < VALUES ? Array.from({ length: Math.max(high - low + 1, 1) }, (_, index) => low + index) : undefined;
  }
  // `build` asked of values alone, each place among them read one value at a time; undefined where one has too many.
  private settled(values: readonly unknown[], facts: Facts | undefined, build: (values: readonly unknown[], facts: Facts | undefined) => unknown): { readonly answer: unknown } | undefined {
    const spread = values.reduce<number>((count, value) => count * (!holdsSymbol(value) ? 1 : value instanceof Choice ? NaN : this.valuesOf(value)?.length ?? NaN), 1);
    if (!(spread <= VALUES * 4)) return undefined;
    const from = (index: number, known: Facts | undefined, held: readonly unknown[]): unknown => index === values.length ? build(held, known) : !holdsSymbol(values[index]) ? from(index + 1, known, [...held, values[index]]) : this.valued(values[index], known, (one, inside) => from(index + 1, inside, [...held, one]))!.answer;
    return { answer: from(0, facts, []) };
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
    const before = this.store;
    const a = attempt(() => yes(assume(facts, known, true))), left = this.store;
    this.store = before;
    const b = attempt(() => no(assume(facts, known, false))), right = this.store;
    if (a === THROWN && b === THROWN) throw THROWN;
    if (a === THROWN) { this.assumes(facts, known); return b; }
    if (b === THROWN) { this.assumes(facts, not(known)); this.store = left; return a; }
    if (left !== right) this.store = new Map([...left, ...right].map(([cell]) => [cell, !left.has(cell) ? right.get(cell) : !right.has(cell) ? left.get(cell) : this.chosen(known, left.get(cell), right.get(cell))]));
    return this.chosen(known, a, b);
  }
  private chosen(rule: Rule, a: unknown, b: unknown): unknown { return a instanceof Kept && b instanceof Kept && a.kind === b.kind ? alike(a.list, b.list) ? a : new Kept(a.kind, this.chosen(rule, a.list, b.list)) : alike(a, b) ? a : isBoolean(a) && isBoolean(b) ? ruleIf(rule, a, b) : new Choice(rule, a, b); }
  truth(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, (value, facts) => {
      if (value instanceof Bool) return value;
      if (value instanceof Place || value instanceof Computed) {
        const { kind } = value.schema;
        if (NUMBERS.has(kind)) return new Bool(this.compared("!=", value, 0, facts));
        if (kind === "string") return new Bool(this.compared("!=", value, "", facts));
        if (kind === "enum") return value.schema.values.includes("") ? new Bool(this.compared("!=", value, "", facts)) : true;
        if (kind === "literal") return Boolean(value.schema.value);
        if (OBJECTS.has(kind)) return true;
        if (["rational", "decimal", "instant", "date", "time", "datetime", "jsDate"].includes(kind)) return true;
        return this.refuse(`whether a ${kind} counts as true`);
      }
      if (value instanceof Unwritten) { if (value.truly) return true; throw value.refusal; }
      if (value instanceof Numerator) return this.refuse("whether a numerator counts as true");
      if (value instanceof Units) return new Bool(this.compared("!=", value.of, "", facts));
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
  private operand(value: unknown, facts: Facts | undefined): Any {
    if (value instanceof Place) return value.term;
    // What no rule reads is worked out first, and its name compared.
    if (value instanceof Computed) return value.term ?? this.operand(this.placed(value, facts), facts);
    if (typeof value === "string" && value !== value.normalize("NFC")) return this.refuse("a text that is not in NFC");
    if (holdsSymbol(value)) return this.refuse("a comparison of a value that holds places of the state");
    return Object.is(value, -0) ? 0 : value;
  }
  private comparable(a: unknown, b: unknown): void { for (const [one, other] of [[a, b], [b, a]]) if (cased(one) && !(typeof other === "string" ? ascii(other) : other instanceof Place && CASED.get((one as Place).schema) === placed(other))) this.refuse("a text in another case compared with anything but an ASCII text written out, which JavaScript compares as it stands and a rule in NFC"); }
  private compared(operator: Any, a: unknown, b: unknown, facts: Facts | undefined): Rule {
    this.comparable(a, b);
    for (const side of [a, b]) if (side instanceof Computed) for (const rounded of side.sums) if (decide(rounded, facts) !== false) this.assumes(facts, rounded);
    const left = this.operand(a, facts), right = this.operand(b, facts);
    if (!isTerm(left)) return compare(({ "<": ">", "<=": ">=", ">": "<", ">=": "<=" } as Any)[operator] ?? operator, right, left);
    return compare(operator, left, right);
  }

  lawOf(answer: Bool): unknown { return this.whole(() => this.writtenRule(answer.rule)); }
  // What an assumption says: a rule, or where it reads what is worked out from a list, an expression that works that out first, worded by the source that does.
  assumption(rule: Rule): Omit<Assumption, "in"> {
    const inside = insideOf(rule).length > 0;
    return { holds: inside ? lawBody(this.lawOf(new Bool(rule))) as Assumption["holds"] : rule, condition: this.worded(describeRule(rule)) };
  }
  // The names of the reader as the source they stand for: a walk throws, or what it makes is read.
  private worded(condition: string): string {
    const said = (name: string) => `\`${this.lets.get(name)?.said ?? name}\``;
    return condition.replace(/(?:\$\.)?(#let[\d.]*\d)\.threw (==|!=) (true|false)/g, (_, name: string, operator: string, side: string) => `${said(name)} ${(operator === "==") === (side === "true") ? "throws" : "does not throw"}`)
      .replace(/(?:\$\.)?(#let[\d.]*\d)(?:\.(?:value|of\d+)\b)?/g, (_, name: string) => `(${said(name)})`);
  }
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
    object = this.gathered(object, facts);
    return this.over(object, facts, (object, facts) => this.over(key, facts, (key, facts) => {
      if (object === undefined || object === null) throw THROWN;
      if (isTuple(object) && !String(key).startsWith(PLACE)) {
        const places = Object.keys(object instanceof Place ? object.schema.shape : object as object).length;
        return key === "length" ? places : typeof key === "number" ? key >= 0 && key < places && Number.isInteger(key) ? this.read(object, `${PLACE}${key}`, facts) : undefined : this.refuse("a list of unlike values read at a place that turns on the state");
      }
      if (object instanceof Computed && this.listLike(object)) return this.read(this.placed(object, facts), key, facts);
      if (object instanceof Place) {
        const { schema, term } = object;
        if (schema.kind === "array") {
          if (wrapped(schema.element)) return this.refuse("a list whose elements may be left out");
          if (schema.element === NEVER) return key === "length" ? 0 : undefined;
          if (key === "length") return this.length(object);
          if (typeof key === "number") return key < 0 || !Number.isInteger(key) ? undefined : this.either(this.compared(">", this.length(object), key, facts), facts, () => this.picked(term, key, schema.element, facts), () => undefined);
          if (!(key instanceof Place || key instanceof Computed) || key.schema.kind !== "integer") return this.refuse("a list read at something else than a whole number");
          const index = this.operand(key, facts);
          return this.either(this.within(index, term), facts, known => this.picked(term, index, schema.element, known), () => undefined);
        }
        if (schema.kind === "string" && key === "length") return new Units(object);
        if (schema.kind === "string" || schema.kind === "enum") {
          const read = this.valued(object, facts, (text, known) => this.read(text, key, known));
          return read === undefined ? this.refuse("a part of a text, which no rule reads") : read.answer;
        }
        // An enum names one of a few fields, so the reading is a choice among them.
        if (key instanceof Place && key.schema.kind === "enum" && schema.kind === "object" && !key.schema.values.some((name: string) => INHERITED.includes(name)))
          return key.schema.values.slice(0, -1).reduceRight((rest: (known: Facts | undefined) => unknown, name: string) => (known: Facts | undefined) => this.either(this.compared("==", key, name, known), known, inside => this.read(object, name, inside), rest), (known: Facts | undefined) => this.read(object, key.schema.values.at(-1), known))(facts);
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
        if (schema.kind === "rational" && key === "numerator") return new Numerator(object);
        if (schema.shape === undefined) return this.refuse(`${key} of a ${schema.kind}`);
        return Object.hasOwn(schema.shape, key) ? this.field(object, key, schema.shape[key], facts) : undefined;
      }
      if (rational(object) && key === "numerator" && symbolic(object)) return new Numerator(object as Place);
      if (object instanceof Characters) return key === "length" ? this.length(object.of) : this.refuse("the characters of a text, of which only how many there are is read");
      if (object instanceof Kept) return key === "size" ? this.read(object.list, "length", facts) : this.refuse(`${String(key)} of a ${object.kind} made here`);
      if (symbolic(object) || object instanceof Closure) return this.refuse(`a field of what is computed`);
      if (symbolic(key)) {
        // A list or object written in the source, read at a place of the state: a choice among what it holds.
        const kind = key instanceof Place || key instanceof Computed ? key.schema.kind as string : "";
        const among = (names: readonly (string | number)[], other: () => unknown = () => undefined) => names.reduceRight<(known: Facts | undefined) => unknown>((rest, name) => known => this.either(this.compared("==", key, name, known), known, () => (object as Any)[name], rest), other)(facts);
        // An enum whose every value is a key reads one of them, so the last is what is left.
        const named = (values: readonly string[]) => { const held = values.filter(name => Object.hasOwn(object as object, name)); return held.length === values.length ? among(held.slice(0, -1), () => (object as Any)[held.at(-1)!]) : among(held); };
        if (Array.isArray(object) && kind === "integer" && this.tabled(object) !== undefined) return this.read(this.tabled(object), key, facts);
        if (Array.isArray(object)) return NUMBERS.has(kind) ? among([...object.keys()]) : this.refuse("a list read at something else than a number");
        if (kind !== "enum" && kind !== "string") return this.refuse("a field whose name is no text");
        const proto = Object.getPrototypeOf(object) as object | null;
        if (proto !== null && proto !== Object.prototype) return this.refuse("a field of an object of a class, by a name computed from the state");
        const inherited = proto === null ? [] : INHERITED.filter(name => !Object.hasOwn(object as object, name));
        if (kind === "enum") return ((key as Place).schema.values as string[]).some(name => inherited.includes(name)) ? this.refuse("a name every object answers to") : named((key as Place).schema.values as string[]);
        // Every object answers to these without holding them, so the reading is claimed of the other names.
        if (inherited.length > 0) this.assumes(facts, or(...inherited.map(name => this.compared("==", key, name, facts))));
        return among(Object.keys(object as object));
      }
      return (object as Any)[key as string];
    }));
  }
  private within(index: Any, list: Any): Rule { return and(compare(">=", index, 0), compare("<", index, list.$length())); }
  // An element picked by an index. A term picked so has no list of its own to walk, and is no index, so one that is read further is named.
  private picked(list: Any, index: Any, element: Any, facts: Facts | undefined): unknown {
    const at = isTerm(index) && termData(index).kind === "at" ? (this.later(int(), facts, () => index) as Place).term : index;
    const place = this.place(list.$at(at), element);
    return isTerm(at) && place instanceof Place && holdsLists(element) ? this.later(bare(element), facts, () => this.emit(place, facts)) : place;
  }
  private length(place: Place): Computed { const term = place.term.$length(); return new Computed(() => this.emit(new Place(term, { kind: "integer" })), { kind: "integer" }, term, [0, 2 ** 32]); }

  // The fields of an object, each with what it holds; a field that may be left out holds a choice with undefined.
  // `told`: whether the caller tells a field written as undefined from one left out, which a list worked out does not.
  private entriesOf(object: unknown, facts: Facts | undefined, told = true): [string, unknown][] {
    if (object === undefined || object === null) return [];
    if (told && isTuple(object)) return this.refuse("the fields of a list of unlike values");
    if (object instanceof Place) {
      const found = this.shapeOf(object, facts) ?? this.refuse(`the fields of a ${object.schema.kind} whose case is not settled`);
      return [...found.tag === undefined ? [] : [[object.schema.discriminant, found.tag] as [string, unknown]], ...Object.keys(found.shape).filter(key => key !== object.schema.discriminant).map((key): [string, unknown] => {
        const held = this.read(object, key, facts);
        return told && MADE.has(found.shape[key]) && maybeUndefined(held) ? this.refuse(`whether ${key}, which may be undefined, is there`) : [key, held];
      })];
    }
    if (symbolic(object)) return this.refuse("the fields of what is computed");
    return Object.entries(object as object);
  }
  private inOrder(object: unknown): void { if (object instanceof Place ? MIXED.has(object.schema) : UNORDERED.has(object as object)) this.refuse("the fields of an object whose order turns on the state"); }

  same(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (!holdsSymbol(a) && !holdsSymbol(b)) return sameValues(a, b);
      for (const one of [a, b]) { if (one instanceof Unwritten) throw one.refusal; if (one instanceof Kept || one instanceof Characters) return this.refuse(one instanceof Kept ? `a ${one.kind} compared with another value` : "the characters of a text compared with another value"); }
      if (a instanceof Units || b instanceof Units) return this.units("===", a, b, facts);
      if (a === undefined || b === undefined || a === null || b === null) return a === b;
      if (isBoolean(a) || isBoolean(b)) return isBoolean(a) && isBoolean(b) ? this.sameBooleans(a, b) : false;
      // A rule reads a Decimal and a number, or a text of digits, as one number; values of two types are never the same.
      if (typeOf(a) !== typeOf(b)) return false;
      if (a instanceof Place && b instanceof Place) { this.comparable(a, b); return new Bool(compare("==", a.term, b.term)); }
      // A list of unlike values is made of its places wherever one that stands in a list is compared with it.
      if (isTuple(a) !== isTuple(b) && [a, b].some(Array.isArray)) { const places = (value: unknown) => Array.isArray(value) ? Object.fromEntries(value.map((one, index) => [`${PLACE}${index}`, one])) : value; return (Array.isArray(a) ? a : b as unknown[]).length === 0 ? false : this.same(places(a), places(b), facts); }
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
      if (a instanceof Numerator || b instanceof Numerator) return a instanceof Numerator && b === 0n ? new Bool(this.compared("==", a.of, new Rational(0n), facts)) : this.refuse("a numerator compared with anything but 0n");
      if (!holdsSymbol(a) && !holdsSymbol(b)) return a === b;
      if (byIdentity(a) || byIdentity(b)) {
        // An object is no text, no number and no boolean.
        if (a === undefined || b === undefined || a === null || b === null || byIdentity(a) !== byIdentity(b)) return false;
        return this.refuse("=== compares two objects by identity; write same(a, b)");
      }
      return this.same(a, b, facts);
    }));
  }
  // The length of a text asked whether there is anything in it.
  private units(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    if (!(a instanceof Units)) return this.units(({ "<": ">", "<=": ">=", ">": "<", ">=": "<=" } as Any)[operator] ?? operator, b, a, facts);
    const some = ({ ">0": true, ">=1": true, "<1": false, "<=0": false, "===0": false } as Readonly<Record<string, boolean>>)[`${operator}${Object.is(b, -0) ? 0 : typeof b === "number" ? b : "?"}`];
    return some === undefined ? this.refuse("the length of a text, which JavaScript counts in UTF-16 units and a rule in characters, compared with anything but nothing; write [...text].length, which counts characters") : new Bool(this.compared(some ? "!=" : "==", a.of, "", facts));
  }
  // Two texts put in order as JavaScript does, by UTF-16 units: undefined where a rule, which goes by characters, may say otherwise.
  private textOrder(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.settled([a, b], facts, ([a, b]) => calculate(operator, a, b))?.answer ?? this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      const each = (one: unknown, build: (text: unknown, known: Facts | undefined) => unknown) => this.valued(one, facts, build)?.answer;
      if (a instanceof Place && a.schema.kind === "enum") return each(a, (a, known) => this.textOrder(operator, a, b, known));
      if (b instanceof Place && b.schema.kind === "enum") return each(b, (b, known) => this.textOrder(operator, a, b, known));
      if (!holdsSymbol(a) && !holdsSymbol(b)) return calculate(operator, a, b);
      if ([a, b].some(one => one instanceof Computed && one.schema.composed)) return this.refuse(`${operator} of a text put together`);
      if ([a, b].some(one => typeof one === "string" && basic(one))) return new Bool(this.compared(operator, a, b, facts));
      return this.refuse(`${operator} of two texts, which JavaScript orders by UTF-16 units and a rule by characters; an enum, or a text written out, is read`);
    }));
  }
  private binary(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    if (operator === "===" || operator === "!==") return this.over(this.strictly(a, b, facts), facts, equal => operator === "===" ? equal : equal instanceof Bool ? new Bool(not(equal.rule)) : !equal);
    if ((operator === "==" || operator === "!=") && b === null) return this.over(a, facts, value => (value === undefined || value === null) === (operator === "=="));
    if (operator === "in") return this.over(a, facts, (a, facts) => typeof a === "string" || a === undefined || a === null || typeof a === "number" || typeof a === "boolean" ? this.holding(b, String(a), facts, true) : typeOf(a) !== "string" ? this.refuse("a key that is no text") : this.valued(a, facts, (key, known) => this.holding(b, key as string, known, true))?.answer ?? this.refuse("a key computed from the state"));
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (a instanceof Unwritten || b instanceof Unwritten) return a instanceof Unwritten ? a : b;
      if (a instanceof Numerator || b instanceof Numerator) {
        if (!(a instanceof Numerator) || b !== 0n || !["<", "<=", ">", ">="].includes(operator)) return this.refuse("a numerator compared with anything but 0n");
        return new Bool(this.compared(operator, a.of, new Rational(0n), facts));
      }
      if (!holdsSymbol(a) && !holdsSymbol(b)) return native(() => calculate(operator, a as Any, b as Any));
      const number = (value: unknown) => typeof value === "number" || ((value instanceof Place || value instanceof Computed) && NUMBERS.has(value.schema.kind));
      if (operator === "+" && [a, b].some(isText)) {
        const text = isText;
        // A number of a few values, and a boolean, are written into it as the text each of them is.
        for (const [one, other, first] of [[a, b, true], [b, a, false]] as const) if (!text(one)) {
          const said = this.textOf(one, facts);
          if (said !== undefined) return this.over(said, facts, (said, known) => first ? this.binary("+", said, other, known) : this.binary("+", other, said, known));
        }
        if (!text(a) || !text(b)) return new Unwritten(this.refusal("something else than a text, or a number whose schema leaves it a few values, written into a text"));
        return new Computed(this.written(() => concat(this.emit(a) as Any, this.emit(b) as Any)), { kind: "string", ...[a, b].every(plainText) ? {} : { composed: true } });
      }
      if (a instanceof Units || b instanceof Units) return this.units(operator, a, b, facts);
      if (["<", "<=", ">", ">="].includes(operator) && isText(a) && isText(b)) return this.textOrder(operator, a, b, facts);
      // A loop is read only as far as the bounds of its end let it go.
      if (["<", "<=", ">", ">="].includes(operator) && this.turning > 0 && number(a) && number(b)) {
        const [[low, high], [from, to]] = [rangeOf(a), rangeOf(b)], ends = [[low, from], [low, to], [high, from], [high, to]].map(([a, b]) => calculate(operator, a, b));
        if ([a, b].every(one => typeof one === "number" || one instanceof Place && one.schema.kind === "integer" || one instanceof Computed && one.schema.kind === "integer" && one.sums.length === 0) && ends.every(one => one === ends[0])) return ends[0];
      }
      // What is not there is less than nothing and more than nothing.
      if (["<", "<=", ">", ">="].includes(operator) && (a === undefined || b === undefined) && [a, b].every(one => one === undefined || number(one) || isText(one) || typeOf(one) === "bigint")) return false;
      if (["<", "<=", ">", ">="].includes(operator)) return number(a) && number(b) || [a, b].every(one => typeOf(one) === "bigint") ? new Bool(this.compared(operator, a, b, facts)) : this.refuse(`${operator} of anything but numbers`);
      const named = ({ "+": "add", "-": "subtract", "*": "multiply" } as Record<string, Any>)[operator];
      if (named === undefined && number(a) && number(b)) return this.settled([a, b], facts, ([a, b]) => calculate(operator, a, b))?.answer ?? this.refuse(`${operator} of a number the state holds, which is read where its schema leaves it no more than ${VALUES} values`);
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

  // How many loops whose end may turn on the state are asked whether they go on.
  private turning = 0;
  // A value written into a text, where that is one of a few; undefined otherwise.
  private textOf(value: unknown, facts: Facts | undefined): unknown {
    if (value instanceof Bool) return this.over(new Choice(value.rule, "true", "false"), facts, text => text);
    if (value instanceof Place || value instanceof Computed) return isText(value) ? value : value.schema.kind === "integer" ? this.valued(value, facts, one => String(one))?.answer : undefined;
    return ["number", "boolean", "bigint", "undefined", "string"].includes(typeof value) || value === null ? String(value) : undefined;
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
    if (value instanceof Bool) { const rule = simplified(value.rule, facts) as Any; return typeof rule === "boolean" ? rule : insideOf(rule).length > 0 ? this.writtenRule(rule) : rule.kind === "compare" && rule.operator === "==" && rule.right === true ? rule.left : rule; }
    if (value instanceof Computed) return value.expression;
    if (value instanceof Performed) return writtenEffect(value.name, inside(value.state) as Any, Object.fromEntries(Object.entries(value.options).map(([key, option]) => [key, inside(option)])) as Any);
    if (value instanceof Unwritten) throw value.refusal;
    if (value instanceof Numerator) return this.refuse("a numerator answered as a value");
    if (value instanceof Kept) return this.refuse(`a ${value.kind} answered as a value; write [...${value.kind}] for the list of what it holds`);
    if (value instanceof Units || value instanceof Characters) return this.refuse(value instanceof Units ? "the length of a text, which JavaScript counts in UTF-16 units and a rule in characters; write [...text].length, which counts characters" : "the characters of a text answered as a value");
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
      if (at.names.has(name)) { const held = at.names.get(name); return held instanceof Cell ? this.store.get(held) : held; }
      if (at.declared?.has(name)) return this.refuse(`${name}, read by a function written before it is given its value`);
      if (at.scope !== undefined && Object.hasOwn(at.scope, name)) return at.scope[name];
    }
    if (name === "undefined") return undefined;
    if (name in globalThis) return (globalThis as Any)[name];
    return this.refuse(`${name}, which is not in sight here`);
  }
  private cellOf(env: Env | undefined, name: string): Cell | undefined {
    for (let at = env; at !== undefined; at = at.outer) if (at.names.has(name)) { const held = at.names.get(name); return held instanceof Cell ? held : undefined; }
    return undefined;
  }
  private lending: readonly number[] | undefined;
  private lentTo(env: Env | undefined, name: string): boolean {
    for (let at = env; at !== undefined; at = at.outer) if (at.names.has(name)) return at.lent?.has(name) ?? false;
    return false;
  }
  // The calls that look as if they made a list (`box.slice()`), of something that is none.
  private readonly unsure = new WeakSet<Ast>();
  private own(name: string, value: Ast | null): void {
    let node = value;
    while (node !== null && node.expression !== undefined) node = node.expression as Ast;
    if (node !== null && this.unsure.has(node) && this.changes().inPlace.has(name)) this.refuse(`${name} changed in place, which a method of no list made`);
  }
  private changes(): Changes { return changesOf(this.where.root); }
  // The variable whose value, a list or an object, is about to be changed in place: one made here that nothing else holds yet, so that changing it is giving the variable another value.
  private owned(name: string, env: Env): Cell {
    const cell = this.cellOf(env, name), shared = this.changes().shared.get(name);
    if (cell === undefined) return this.refuse(`${name}, which is not made in this function, changed in place`);
    return shared === undefined ? cell : this.refuse(`${name} changed in place, ${shared}`);
  }
  private give(cell: Cell, value: unknown): void { this.store = new Map(this.store).set(cell, value); }
  // How many times each variable was given another value as a whole. What is changed in place is what it held before the right side, or the arguments, were worked out.
  private readonly rebound = new Map<Cell, number>();
  private standingStill<T>(name: string, env: Env, run: () => T): T {
    const cell = this.owned(name, env), before = this.rebound.get(cell), answer = run();
    return this.rebound.get(cell) === before ? answer : this.refuse(`${name} changed in place while it is given another value`);
  }
  private keyOf(target: Ast, env: Env, facts: Facts | undefined): unknown { return target.computed ? this.standingStill(target.object.name, env, () => this.eval(target.property, env, facts)) : target.property.name; }
  private grown(name: string, how: string, items: readonly unknown[], env: Env, facts: Facts | undefined): unknown {
    const cell = this.owned(name, env), list = this.gathered(this.store.get(cell), facts);
    if (!GROWING.has(how)) return this.changedList(cell, name, how, list, items, facts);
    if (list instanceof Kept) return this.refuse(`${how} of a ${list.kind}`);
    this.give(cell, how === "push" ? items.reduce<unknown>((list, item) => this.over(this.gathered(list, facts), facts, (list, known) => this.appended(list, item, known)), list) : this.together([...items], list, facts));
    return new Unwritten(this.refusal(`what ${how} answers`));
  }
  // The other methods that change a list, a set or a map in place: the variable holds what they leave, and what they answer is read where it is no other name for it.
  private changedList(cell: Cell, name: string, how: string, held: unknown, items: readonly unknown[], facts: Facts | undefined): unknown {
    const silent = new Unwritten(this.refusal(`what ${how} answers`), how !== "splice" || Array.isArray(held)), wants = (value: unknown, build: (list: unknown, known: Facts | undefined) => unknown) => this.over(value, facts, build);
    if (held instanceof Kept) {
      const { kind, list } = held, [item, value] = items, keep = (next: unknown) => this.give(cell, new Kept(kind, next));
      if (how === "clear") { keep([]); return undefined; }
      if (how === "add" && kind === "set") { this.keyed(item); keep(this.library("added", [list, item], facts)); return silent; }
      if (how === "set" && kind === "map") { this.keyed(item); keep(this.library("put", [list, item, value], facts)); return silent; }
      if (how === "delete") { const was = this.method(held, "has", [item], facts); keep(this.library(kind === "set" ? "removed" : "dropped", [list, item], facts)); return was; }
      return this.refuse(`${how} of a ${kind}`);
    }
    const lists = (value: unknown): boolean => value instanceof Choice ? lists(value.yes) && lists(value.no) : Array.isArray(value) || this.listLike(value);
    if (!lists(held)) return this.refuse(`${how} of ${name}, which changes a value in place`);
    if (how === "pop" || how === "shift") {
      const answer = this.method(held, "at", [how === "pop" ? -1 : 0], facts);
      this.give(cell, wants(held, (list, known) => Array.isArray(list) ? how === "pop" ? list.slice(0, -1) : list.slice(1) : this.library(how === "pop" ? "popped" : "shifted", [list], known)));
      return answer;
    }
    if (!["sort", "reverse", "splice"].includes(how)) return this.refuse(`${how}, which changes a value in place`);
    this.give(cell, this.method(held, ({ sort: "toSorted", reverse: "toReversed", splice: "toSpliced" } as Readonly<Record<string, string>>)[how]!, items, facts));
    return silent;
  }
  // What a set holds and a map is asked by, which both tell apart as === does, a number that is none aside.
  private keyed(value: unknown): void {
    if (value instanceof Choice) { this.keyed(value.yes); this.keyed(value.no); return; }
    if (byIdentity(value) || value instanceof Closure) this.refuse("a set or a map that tells objects apart by identity");
  }
  // What `new Set(…)` and `new Map(…)` make.
  private kept(kind: "set" | "map", from: unknown, facts: Facts | undefined): unknown {
    return this.over(from === undefined ? [] : this.iterated(from, facts), facts, (from, facts) => {
      if (from === null) return new Kept(kind, []);
      if (from instanceof Kept) return new Kept(kind, kind === "set" ? this.iterated(from, facts) : from.kind === "map" ? from.list : this.refuse("a map made of a set"));
      const list = this.iterated(from, facts);
      if (kind === "map" && this.listLike(list)) return new Kept(kind, this.library("paired", [list, this.libraryFunction("itself")], facts));
      if (kind === "map") return !Array.isArray(list) ? this.refuse("a map made of anything but a list of pairs") : new Kept(kind, list.reduce<unknown>((list, one) => { const key = this.read(one, 0, facts); this.keyed(key); return this.library("put", [list, key, this.read(one, 1, facts)], facts); }, []));
      if (Array.isArray(list)) { list.forEach(one => { this.keyed(one); }); return new Kept(kind, holdsSymbol(list) ? this.library("unique", [list], facts) : [...new Set(list)]); }
      if (!this.listLike(list)) return this.refuse("a set made of anything but a list");
      return list.schema.element !== NEVER && !PRIMITIVES.has(list.schema.element.kind) ? this.refuse("a set or a map that tells objects apart by identity") : new Kept(kind, this.library("unique", [list], facts));
    });
  }
  private ofKept({ kind, list }: Kept, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [item] = args;
    if (["has", "get"].includes(name)) this.keyed(item);
    if (name === "has") return kind === "set" ? this.method(list, "includes", [item], facts) : this.library("named", [list, item], facts);
    if (name === "get" && kind === "map") return this.library("got", [list, item], facts);
    if (name === "keys" || name === "values") return kind === "set" ? list : this.library(name, [list], facts);
    if (name === "entries" && kind === "map") return this.iterated(new Kept(kind, list), facts);
    if (name === "forEach") return kind === "map" ? this.library("eachEntry", [list, item], facts) : (this.closureOf(item)?.node.params.length ?? 2) > 1 ? this.refuse("forEach of a set by a function that takes more than what it holds") : this.method(list, name, [item], facts);
    return this.refuse(IN_PLACE.has(name) ? `${name}, which changes a ${kind} in place where no variable of this function holds it` : `${name} of a ${kind}`);
  }
  private changedField(object: string, key: unknown, env: Env, facts: Facts | undefined, build: (fields: Record<string, unknown>, key: string, known: Facts | undefined) => Record<string, unknown>): void {
    const cell = this.owned(object, env);
    this.give(cell, this.over(this.store.get(cell), facts, (held, facts) => this.over(key, facts, (key, facts) => {
      if (Array.isArray(held)) {
        if (typeof key !== "number" || !Number.isInteger(key) || key < 0 || key >= held.length) return this.refuse("an element of a list changed at a place that is none of it");
        return held.map((one, index) => index === key ? build({ [key]: one }, String(key), facts)[key] : one);
      }
      if (!this.objectLike(held) || this.listLike(held)) return this.refuse("an element of a list the state holds changed in place");
      const fields = keptOrder(Object.fromEntries(this.entriesOf(held, facts).filter(([, one]) => one !== undefined || !(held instanceof Place))), held);
      if (typeof key === "string") return key === "__proto__" ? this.refuse("a key that gives an object its prototype") : keptOrder(build(fields, key, facts), fields);
      const names = key instanceof Place && key.schema.kind === "enum" ? key.schema.values as string[] : undefined;
      if (names === undefined || names.some(one => !Object.hasOwn(fields, one))) return this.refuse("a field changed whose name is computed from the state, where the object may lack it");
      return keptOrder({ ...fields, ...Object.fromEntries(names.map(one => [one, this.either(this.compared("==", key, one, facts), facts, known => build(fields, one, known)[one], () => fields[one])])) }, fields);
    })));
  }
  // Whether a method of a variable changes it in place: one of a list does, and \`add\` or \`delete\` of anything but a set made here is a method like any other.
  private changedHere(cell: Cell | undefined, how: string): boolean {
    if (cell === undefined) return false;
    const held = (value: unknown): boolean => value instanceof Choice ? held(value.yes) || held(value.no) : value instanceof Kept || Array.isArray(value) || this.listLike(value);
    return GROWING.has(how) || held(this.store.get(cell));
  }
  private deleted(target: Ast, env: Env, facts: Facts | undefined): unknown {
    if (target.type !== "MemberExpression" || target.object.type !== "Identifier") return this.refuse("a field changed in place");
    const key = this.keyOf(target, env, facts);
    if (typeof key !== "string") return this.refuse("a field whose name is computed from the state, deleted");
    this.changedField(target.object.name, key, env, facts, (fields, key) => Object.fromEntries(Object.entries(fields).filter(([name]) => name !== key)));
    return true;
  }
  private assigned(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const target = node.type === "UpdateExpression" ? node.argument : node.left;
    const member = target.type === "MemberExpression" && target.object.type === "Identifier";
    if ((target.type === "ArrayPattern" || target.type === "ObjectPattern") && node.operator === "=") {
      const value = this.eval(node.right, env, facts), names: Env = { names: new Map(), outer: env };
      this.bindTo(target, value, names, facts);
      for (const name of names.names.keys()) {
        const cell = this.cellOf(env, name) ?? this.refuse(`${name}, which is not declared in this function, given another value`);
        this.give(cell, this.lookup(names, name));
        this.rebound.set(cell, (this.rebound.get(cell) ?? 0) + 1);
      }
      return value;
    }
    if (target.type !== "Identifier" && !member) return this.refuse(target.type === "MemberExpression" ? "a field of a field changed in place, which something else may hold; write { ...one, field: { ...one.field, … } }" : "several variables given values at once");
    const cell = member ? this.owned(target.object.name, env) : this.cellOf(env, target.name) ?? this.refuse(`${target.name}, which is not declared in this function, given another value`);
    const key = !member ? undefined : this.keyOf(target, env, facts);
    const held = (known: Facts | undefined) => member ? this.read(this.store.get(cell), key, known) : this.store.get(cell);
    const given = (value: unknown, known: Facts | undefined): unknown => {
      if (!member) { this.give(cell, value); this.rebound.set(cell, (this.rebound.get(cell) ?? 0) + 1); } else this.changedField(target.object.name, key, env, known, (fields, name) => ({ ...fields, [name]: value }));
      return value;
    };
    if (node.type === "UpdateExpression") {
      const before = held(facts), after = this.binary(node.operator === "++" ? "+" : "-", before, 1, facts);
      given(after, facts);
      return node.prefix ? after : before;
    }
    const { operator } = node, right = (known: Facts | undefined) => member ? this.standingStill(target.object.name, env, () => this.eval(node.right, env, known)) : this.eval(node.right, env, known);
    if (operator === "=") { const value = right(facts); if (!member) this.own(target.name, node.right); return given(value, facts); }
    const before = held(facts);
    if (operator === "??=") return this.over(before, facts, (value, known) => value === undefined || value === null ? given(right(known), known) : value);
    if (operator === "||=") return this.branch(before, facts, () => before, known => given(right(known), known));
    if (operator === "&&=") return this.branch(before, facts, known => given(right(known), known), () => before);
    return given(this.binary(operator.slice(0, -1), before, right(facts), facts), facts);
  }
  // What a method of a Rational answers, one side of which turns on the state.
  private reckoned(object: unknown, name: string, other: unknown, facts: Facts | undefined): unknown {
    return this.over(other, facts, (other, facts) => {
      const nought = new Rational(0n), is = (value: unknown, number: bigint) => isRational(value) && value.denominator === 1n && value.numerator === number;
      if (!["plus", "minus", "times", "dividedBy", "comparedTo"].includes(name)) return this.refuse(`${name} of a rational`);
      if (other === undefined || other === null) throw THROWN;
      if (!rational(other)) return this.refuse(`${name} of a rational and something else`);
      if (name === "comparedTo") return this.either(this.compared("<", object, other, facts), facts, () => -1, known => this.either(this.compared("==", object, other, known), known, () => 0, () => 1));
      const made = (operator: "add" | "subtract" | "multiply" | "divide") => (known: Facts | undefined) => new Computed(this.written(() => arithmetic(operator, this.emit(object, known) as Any, this.emit(other, known) as Any)), rationals());
      if (name === "plus") return is(object, 0n) ? other : is(other, 0n) ? object : made("add")(facts);
      if (name === "minus") return is(other, 0n) ? object : made("subtract")(facts);
      if (name === "times") return is(object, 0n) || is(other, 0n) ? nought : is(object, 1n) ? other : is(other, 1n) ? object : made("multiply")(facts);
      return is(other, 0n) ? this.thrown() : is(other, 1n) ? object : isRational(other) ? made("divide")(facts) : this.either(this.compared("==", other, nought, facts), facts, () => this.thrown(), made("divide"));
    });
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
    return new Closure(node, { names: new Map(), scope: source.scope }, { file: source.file, line: source.line, text: source.code, root: node });
  }

  // `each(names, build)` and the like take a function: the values it is called with stay what they are.
  private handed(value: unknown, facts: Facts | undefined): unknown {
    return value instanceof Closure ? (...args: unknown[]) => this.call(value, args, facts) : value;
  }
  call(fn: unknown, args: readonly unknown[], facts: Facts | undefined): unknown {
    this.counted();
    const lifted = typeof fn === "function" ? (fn as Any)[Symbol.for("chisel.lift")] as { name: string; names?: readonly string[] } | undefined : undefined;
    const { lending } = this;
    // The helpers of `plain.ts` read what they are handed and keep nothing of it but what it holds, save an effect, which keeps the state it leads to.
    if (lifted !== undefined) { if (lifted.name !== "effect") this.lending = undefined; return this.known(lifted, args, facts, fn); }
    const closure = this.closureOf(fn);
    if (closure === undefined) {
      if (typeof fn !== "function") return this.refuse("a call of what is no function");
      if (!args.some(holdsSymbol)) return native(() => (fn as Any)(...args));
      const answer = this.ofNative(fn, args, facts);
      if (answer !== undefined) return answer.answer;
      return this.refuse(`a call of ${fn.name || "a function"}, whose source is not in sight (the plugin reads the file of a helper where source({ include: […] }) names it)`);
    }
    const { node } = closure;
    if (node.async || node.generator) return this.refuse("a function that answers a promise or a generator");
    this.lending = undefined;
    const names = lending?.map(index => readsOnly(node, index, closure.where.root) ?? this.refuse("what is changed in place later, handed to a function that may keep it"));
    const env: Env = { names: new Map(), outer: closure.env, ...names === undefined ? {} : { lent: new Set(names) } };
    const kept = [this.at, this.where] as const;
    this.where = closure.where;
    try {
      node.params.forEach((param: Ast, index: number) => param.type === "RestElement" ? this.bindTo(param.argument, args.slice(index), env, facts) : this.bindTo(param, args[index], env, facts));
      if (node.body.type !== "BlockStatement") return this.eval(node.body, env, facts);
      return this.block(node.body.body, env, facts, () => undefined, {});
    } finally { [this.at, this.where] = kept; }
  }
  // What a function of JavaScript answers of places of the state; undefined where it is not read.
  private ofNative(fn: unknown, args: readonly unknown[], facts: Facts | undefined): { readonly answer: unknown } | undefined {
    const [value] = args, whole = (one: unknown) => one instanceof Place || one instanceof Computed ? one.schema.kind === "integer" : one instanceof Units || Number.isInteger(one);
    const read = (build: (value: unknown, known: Facts | undefined) => unknown) => ({ answer: this.over(value, facts, build) });
    const few = () => { const some = (value: unknown, known: Facts | undefined): unknown => this.over(value, known, (value, known) => value instanceof Bool && fn !== String ? this.either(value.rule, known, () => (fn as Any)(true), () => (fn as Any)(false)) : this.settled([value, ...args.slice(1)], known, given => native(() => (fn as Any)(...given) as unknown))?.answer ?? this.refuse(`${(fn as Any).name} of what the state holds, which is read where that is an enum or a whole number whose schema leaves it no more than ${VALUES} values`)); return { answer: some(value, facts) }; };
    if (fn === Boolean) return read((value, known) => this.truth(value, known));
    if (fn === String) return read((value, known) => this.textOf(value, known) ?? new Unwritten(this.refusal("a text written of a number the state holds, which is read where its schema leaves it a few values")));
    if (fn === Number || WHOLE.has(fn)) return read((one, known) => whole(one) || fn === Number && (one instanceof Place || one instanceof Computed) && one.schema.kind === "number" ? one : this.ofNativeFew(fn, [one, ...args.slice(1)], known));
    if (FINITE.has(fn)) return read((one, known) => whole(one) ? true : one instanceof Place && one.schema.kind === "number" ? this.ofNativeFew(fn, [one], known) : false);
    if (fn === Math.abs || fn === Math.sign) return { answer: this.library(fn === Math.abs ? "abs" : "sign", [value], facts) };
    if (fn === Array.isArray) return read(one => Array.isArray(one) || isTuple(one) || this.listLike(one) || one instanceof Characters);
    if (fn === structuredClone && args.length === 1) return read(one => one instanceof Kept || holdsClosure(one) ? this.refuse("structuredClone of a set, a map or a function") : one);
    if (fn === Array.from) return read((from, known) => {
      const length = plainObject(from) && Object.hasOwn(from, "length") ? from.length : undefined;
      if (length !== undefined && !(typeof length === "number" && length <= 10000)) return this.refuse("Array.from of a length that turns on the state");
      const list = length === undefined ? this.spread([], from, known) : Array.from({ length });
      return args[1] === undefined ? list : this.method(list, "map", [args[1]], known);
    });
    return PURE.has(fn) ? few() : undefined;
  }
  private ofNativeFew(fn: unknown, args: readonly unknown[], facts: Facts | undefined): unknown {
    return this.settled(args, facts, given => native(() => (fn as Any)(...given) as unknown))?.answer ?? this.refuse(`${(fn as Any).name} of what the state holds, which is read where that is an enum or a whole number whose schema leaves it no more than ${VALUES} values`);
  }
  // A method of a text one side of which turns on the state.
  private ofText(text: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    if (isText(text) && text instanceof Place && text.schema.kind === "enum" || typeof text === "string") {
      const read = this.settled([text, ...args], facts, ([text, ...args]) => native(() => typeof (text as Any)[name] === "function" ? (text as Any)[name](...args) as unknown : this.thrown()));
      if (read !== undefined) return read.answer;
    }
    if (typeof text === "string") return this.refuse(`${name} of a text written out, by what the state holds`);
    if (text instanceof Place && text.schema.kind === "enum") return this.valued(text, facts, (one, known) => this.method(one, name, args, known))!.answer;
    if (["toString", "valueOf", "normalize"].includes(name) && args.length === 0) return text;
    if (text instanceof Computed) { if (text.schema.composed) return this.refuse(`${name} of a text put together`); text = this.placed(text, facts); }
    const { term } = text as Place, [other] = args, transform = ({ trim: "$trim", toLowerCase: "$lowercase", toUpperCase: "$uppercase" } as Readonly<Record<string, string>>)[name];
    if (transform !== undefined) {
      const schema = string();
      if (name !== "trim" || cased(text)) CASED.set(schema, cased(text) ? "" : placed(text as Place));
      return new Place(term[transform](), schema);
    }
    const relation = ({ startsWith: "startsWith", endsWith: "endsWith", includes: "contains" } as Readonly<Record<string, string>>)[name];
    if (relation === undefined) return this.refuse(`${name} of a text the state holds, for which there is no term`);
    if (args.length !== 1) return this.refuse(`${name} from a place on`);
    return this.over(other, facts, (other, facts) => !isText(other) || other instanceof Computed && other.schema.composed ? this.refuse(`${name} of anything but a text`) : new Bool(conditionOf({ kind: "relation", relation, subject: term, other: this.operand(other, facts) } as Rule)));
  }
  // Whether a regular expression that says no more than how a text begins, ends, is or what it holds, finds it.
  private matched(expression: RegExp, text: unknown, facts: Facts | undefined): unknown {
    if (/[gy]/.test(expression.flags)) return this.refuse("a regular expression that goes on from where it stopped (g, y)");
    return this.over(text, facts, (text, facts) => {
      if (!holdsSymbol(text)) return native(() => expression.test(text as string));
      if (!isText(text)) return this.refuse("a regular expression asked of anything but a text");
      const read = this.settled([text], facts, ([text]) => expression.test(text as string));
      if (read !== undefined) return read.answer;
      const { source } = expression, blank = ({ "\\S": true, "^\\s*$": false } as Readonly<Record<string, boolean>>)[source];
      if (blank !== undefined && /^u?$/.test(expression.flags)) return this.binary(blank ? "!==" : "===", this.ofText(text, "trim", [], facts), "", facts);
      const ways = /^u?$/.test(expression.flags) ? waysOfText(source) : undefined;
      if (ways === undefined) return this.refuse("a regular expression that says more than how a text begins, ends, is or what it holds, for which there is no term");
      return this.some(ways.map(({ start, end, says }) => known => start && end ? this.same(text, says, known) : says === "" ? true : this.ofText(text, start ? "startsWith" : end ? "endsWith" : "includes", [says], known)), facts);
    });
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
    object = this.gathered(object, facts);
    return this.over(object, facts, (object, facts) => {
      if (object === undefined || object === null) throw THROWN;
      const callback = args[0];
      if (object instanceof Kept) return this.ofKept(object, name, args, facts);
      if (object instanceof Set && args.some(holdsSymbol) || object instanceof Map && args.some(holdsSymbol)) return this.ofKept(this.kept(object instanceof Set ? "set" : "map", object, facts) as Kept, name, args, facts);
      if (object instanceof RegExp && name === "test" && holdsSymbol(args[0])) return this.matched(object, args[0], facts);
      if (object instanceof Place && ["string", "enum"].includes(object.schema.kind) || object instanceof Computed && object.schema.kind === "string" || typeof object === "string" && args.some(holdsSymbol)) return this.each(args, facts, (args, known) => this.ofText(object, name, args, known));
      if (name === "toString" && args.length === 0 && (object instanceof Bool || (object instanceof Place || object instanceof Computed) && object.schema.kind === "integer")) return this.ofNative(String, [object], facts)!.answer;
      if (rational(object) && (symbolic(object) || args.some(holdsSymbol))) return this.reckoned(object, name, callback, facts);
      // A list nothing is put into is the empty one.
      if (this.listLike(object) && object.schema.element === NEVER) object = [];
      if (Array.isArray(object) && name === "concat" && args.some(arg => this.listLike(arg) || arg instanceof Choice) || this.listLike(object) && name === "concat") return args.reduce((list, item) => this.together(list, item, facts), object as unknown);
      if (object instanceof Computed && this.listLike(object)) object = this.placed(object, facts);
      if (WRITTEN_OUT.has(name) && (object instanceof Place && name !== "indexOf" && object.schema.kind === "array" || Array.isArray(object) && (holdsSymbol(object) || args.some(holdsSymbol)))) return this.writtenOut(object, name, args, facts);
      if (object instanceof Place && object.schema.kind === "array") {
        const { element } = object.schema;
        // A function whose source is not seen is handed the index and the list too, and may read them.
        if (WALKS.has(name) && ONE_BY_ONE.has(callback)) return this.method(object, name, [this.closureOver(callback), ...args.slice(1)], facts);
        if (WALKS.has(name) && this.closureOf(callback) === undefined) return this.refuse(`${name} of a list the state holds, by a function whose source is not in sight`);
        if (["map", "flatMap", "filter", "find", "findIndex", "reduce", "forEach"].includes(name)) return this.ofList(name, object, args, facts);
        if (wrapped(element)) return this.refuse("a list whose elements may be left out");
        if (name === "every" || name === "some") {
          const asked = this.closureOf(callback)?.node.params as Ast[] | undefined;
          if (asked !== undefined && (asked.length > 1 || asked[0]?.type === "RestElement")) return this.ofList(name, object, args, facts);
          const known = this.made, base = this.store;
          // What is assumed of one element is assumed of each.
          const outer = this.assumed, mine = this.assumed = new Map<string, Rule>();
          try {
            const rule = object.term[name === "every" ? "$all" : "$any"]((item: Any) => {
              const answer = attempt(() => this.truth(this.call(callback, [this.place(item, element)], facts), facts));
              // It throws whatever the element is, so it answers for a list of none.
              if (answer === THROWN) { mine.set("", or()); return name === "every" ? and() : or(); }
              return answer instanceof Bool ? answer.rule : answer === true ? and() : answer === false ? or() : this.refuse("a condition of each element that is not true or false");
            });
            const assumed = [...mine].map(([key, one]) => {
              const each = conditionOf({ ...rule, kind: "all", each: one } as Rule), known: Rule[] = [];
              // What is assumed of one element says what is known on the way to it, but not where it throws whatever the element is.
              if (key === "") for (let fact = facts; fact !== undefined; fact = fact.next) known.push(fact.holds ? not(fact.rule) : fact.rule);
              return or(...known, each);
            });
            // What is worked out for each element has no name outside the quantifier, and a variable it changes is carried from one to the next, so such a condition is asked in a walk.
            const made = (rule: Rule) => pathsRead(rule).some(path => /^#let/.test(path[0]!) && Number(path[0]!.slice(4)) > known);
            if (this.store !== base || [rule, ...assumed].some(made)) { this.assumed = outer; this.store = base; return this.ofList(name, object, args, facts); }
            for (const one of assumed) outer.set(keyOf(one), one);
            return new Bool(rule);
          } finally { this.assumed = outer; }
        }
        if ((name === "includes" || name === "indexOf") && args.length === 2) return PRIMITIVES.has(element.kind) ? this.library(name === "includes" ? "includesFrom" : "indexOfFrom", [object, ...args], facts) : this.refuse(`${name}, which tells objects apart by identity`);
        if (name === "includes" && args.length !== 1) return this.refuse("includes from a place on");
        if (name === "includes" && !PRIMITIVES.has(element.kind)) return this.refuse("includes, which tells objects apart by identity; write some(one => same(one, item))");
        if (name === "includes") return this.over(callback, facts, item => item === undefined || item === null || typeOf(item) !== typeOf(new Place(undefined, element)) ? false : new Bool(conditionOf({ kind: "relation", relation: "includes", subject: object.term, other: this.operand(item, facts) } as Rule)));
        if (name === "indexOf" && args.length === 1) return PRIMITIVES.has(element.kind) ? this.walkedWith(object, -1, (found, one, index, known) => this.branch(this.binary(">=", found, 0, known), known, () => found, open => this.branch(this.strictly(one, callback, open), open, () => index, () => found)), facts) : this.refuse("indexOf, which tells objects apart by identity; write findIndex(one => same(one, item))");
        if (name === "slice" && args.every(arg => arg === undefined || Number.isInteger(arg))) {
          const [from = 0, to] = args as (number | undefined)[], length = this.length(object);
          if (from === 0 && to === undefined) return object;
          const past = (index: unknown, end: number, known: Facts | undefined) => end < 0 ? this.binary(">=", index, this.binary("+", length, end, known), known) : this.binary(">=", index, end, known);
          return this.walkedWith(object, [], (kept, one, index, known) => this.branch(past(index, from, known), known, inside => to === undefined ? this.appended(kept, one, inside) : this.branch(past(index, to, inside), inside, () => kept, held => this.appended(kept, one, held)), () => kept), facts);
        }
        if (name === "slice" && args.every(arg => this.wholeOr(arg, undefined))) return this.library("slice", [object, ...args], facts);
        if (name === "entries") return this.library("counted", [object], facts);
        if (name === "values") return object;
        if (name === "at") return this.over(callback, facts, (index, known) => typeof index === "number" && Number.isInteger(index) && index < 0 ? this.either(this.compared(">=", this.length(object), -index, known), known, inside => this.picked(object.term, object.term.$length().$minus(-index), element, inside), () => undefined) : (typeof index === "number" && Number.isInteger(index) || (index instanceof Place || index instanceof Computed) && index.schema.kind === "integer") ? this.picking(object, index, known) : this.refuse("at of a place that is no whole number"));
        return this.refuse(`${name} of a list the state holds`);
      }
      if (object instanceof Characters) return this.refuse("the characters of a text, of which only how many there are is read");
      if (symbolic(object)) return this.refuse(`${name} of ${object instanceof Place ? `a ${object.schema.kind}` : "what is computed"}`);
      if (Array.isArray(object)) {
        if (WALKS.has(name) && typeof callback !== "function" && !(callback instanceof Closure)) return symbolic(callback) ? this.refuse(`${name} by a function that turns on the state`) : this.thrown();
        const items = object.map((item, index) => (known: Facts | undefined) => this.call(callback, [item, index, object], known));
        if (name === "at" && holdsSymbol(callback)) return this.over(callback, facts, (index, known) => !holdsSymbol(index) ? object.at(index as number) : this.wholeOr(index) ? this.picking(object, index, known) : this.refuse("at of a place that is no whole number"));
        if (name === "slice" && args.some(holdsSymbol)) return args.every(arg => this.wholeOr(arg, undefined)) ? this.library("slice", [object, ...args], facts) : this.refuse("slice at a place that is no whole number");
        if (ONE_BY_ONE.has(callback) && WALKS.has(name) && holdsSymbol(object)) return this.method(object, name, [this.closureOver(callback), ...args.slice(1)], facts);
        const walked = WALKS.has(name) && this.closureOf(callback) !== undefined ? this.walkedOnce(name, object, args, items, facts) : undefined;
        if (walked !== undefined) return walked.answer;
        if (name === "forEach") return items.reduce<(known: Facts | undefined) => unknown>((before, item) => known => { before(known); item(known); return undefined; }, () => undefined)(facts);
        if (name === "every") return this.every(items, facts);
        if (name === "some") return this.some(items, facts);
        if (name === "map") return items.map(item => item(facts));
        if (name === "flatMap") return items.reduce((list: unknown, item) => this.together(this.gathered(list, facts), item(facts), facts), []);
        if (name === "find") return object.reduceRight<(known: Facts | undefined) => unknown>((rest, item, index) => known => this.branch(items[index]!(known), known, () => item, rest), () => undefined)(facts);
        if (name === "findIndex") return object.reduceRight<(known: Facts | undefined) => unknown>((rest, _, index) => known => this.branch(items[index]!(known), known, () => index, rest), () => -1)(facts);
        if (name === "filter") return object.reduce((kept: unknown, item, index) => this.over(this.gathered(kept, facts), facts, (kept, known) => this.branch(items[index]!(known), known, () => this.appended(kept, item, known), () => kept)), []);
        if (name === "reduce" && object.length === 0 && args.length < 2) throw THROWN;
        if (name === "reduce") return object.slice(args.length > 1 ? 0 : 1).reduce((sum, item, index) => this.call(callback, [sum, item, args.length > 1 ? index : index + 1, object], facts), args.length > 1 ? args[1] : object[0]);
        if (name === "includes") return args.length !== 1 ? holdsSymbol(object) || holdsSymbol(callback) ? this.refuse("includes from a place on") : native(() => object.includes(callback, args[1] as number))
          : this.some(object.map(item => known => holdsSymbol(item) || holdsSymbol(callback) ? this.strictly(item, callback, known) : [item].includes(callback)), facts);
      }
      // A function an object made here holds, which may be another on either side of a choice.
      if (plainObject(object) && Object.hasOwn(object, name) && holdsSymbol(object[name])) return this.over(object[name], facts, (fn, known) => this.call(fn, args, known));
      const fn = (object as Any)[name];
      if (CHANGING.has(name) && !written.has(fn)) return this.refuse(`${name}, which changes a value in place`);
      if (object === Math && name === "random" || object === Date && name === "now") return this.refuse(`${name}, which answers otherwise each time`);
      if (typeof fn !== "function") return this.refuse(`${name}, which is no method`);
      if (object === Object && ["keys", "entries", "values"].includes(name)) return this.cased(callback, facts, (held, known) => {
        if (held === undefined || held === null) throw THROWN;
        this.inOrder(held);
        const entries = held instanceof Place ? this.entriesOf(held, known).filter(([, value]) => value !== undefined) : this.entriesOf(held, known);
        if (entries.some(([, value]) => value instanceof Choice && maybeUndefined(value))) return this.refuse("the keys of an object that turn on the state");
        return name === "entries" ? entries : entries.map(entry => entry[name === "keys" ? 0 : 1]);
      });
      if (object === Object && name === "fromEntries") return Array.isArray(callback) && callback.every(entry => Array.isArray(entry) && typeof entry[0] === "string") ? Object.fromEntries(callback) : this.refuse("fromEntries of keys computed from the state");
      if (object === Object && name === "hasOwn") return this.over(args[1], facts, (key, known) => typeof key === "string" ? this.holding(callback, key, known, false) : this.valued(key, known, (key, inside) => this.holding(callback, String(key), inside, false))?.answer ?? this.refuse("a key computed from the state"));
      if (object === Math && (name === "max" || name === "min") && args.some(holdsSymbol)) return args.reduce((left, right) => this.branch(this.binary(name === "max" ? ">=" : "<=", left, right, facts), facts, () => left, () => right));
      if (written.has(fn) || fn[Symbol.for("chisel.lift")] !== undefined) return this.call(fn, args, facts);
      if (args.some(holdsSymbol) && !Array.isArray(object)) { const answer = this.ofNative(fn, args, facts); if (answer !== undefined) return answer.answer; }
      // Code whose source is not read is never run on a symbol, which it would take for a value of its own; these only move the elements about.
      if (holdsSymbol(object) && !(Array.isArray(object) && (["slice", "at", "toReversed"].includes(name) || (name === "concat" && args.every(Array.isArray))))) return this.refuse(`${name} of a list that holds values of the state`);
      const moved = (arg: unknown) => !(arg instanceof Choice || arg instanceof Unwritten || ((arg instanceof Place || arg instanceof Computed) && arg.schema.kind === "array"));
      if (args.some(holdsSymbol) && !(name === "concat" && Array.isArray(object) && args.every(moved))) return this.refuse(`${name}, whose source is not in sight, of what the state holds${object === JSON ? "; two values are compared with same(a, b)" : ""}`);
      return native(() => fn.apply(object, args));
    });
  }

  private each(values: readonly unknown[], facts: Facts | undefined, build: (values: readonly unknown[], known: Facts | undefined) => unknown): unknown {
    const from = (index: number, held: readonly unknown[], known: Facts | undefined): unknown => index === values.length ? build(held, known) : this.over(values[index], known, (one, inside) => from(index + 1, [...held, one], inside));
    return from(0, [], facts);
  }
  // Whether a value is a whole number, or one of `others`, on every side.
  private wholeOr(value: unknown, ...others: readonly unknown[]): boolean { return value instanceof Choice ? this.wholeOr(value.yes, ...others) && this.wholeOr(value.no, ...others) : others.includes(value) || Number.isSafeInteger(value) || (value instanceof Place || value instanceof Computed) && value.schema.kind === "integer"; }
  // `filter(Boolean)`: a function of JavaScript asked of each element alone.
  private closureOver(fn: unknown): unknown { return new Closure(ONE_BY_ONE.get(fn)!, { names: new Map([["asked", fn]]) }, { file: "", line: 1, text: "", called: { at: this.at, where: this.where } }); }
  private writtenOut(list: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [first, second] = args, params = (this.closureOf(first)?.node.params ?? []) as Ast[], more = (than: number) => params.length > than || params.some(param => param.type === "RestElement");
    const elements = Array.isArray(list) ? list : [new Place(undefined, (list as Place).schema.element)];
    switch (name) {
      case "toSorted":
        if (first === undefined && !elements.every(textual)) return this.refuse("a sort without a function that compares, which orders anything but texts as the texts they would be written as");
        return this.library("toSorted", [list, first ?? this.libraryFunction("inOrder")], facts);
      case "toReversed": return this.library(name, [list], facts);
      case "findLast": case "findLastIndex": return this.library(more(1) ? `${name}At` : name, [list, first], facts);
      case "indexOf": return this.wholeOr(second ?? 0) ? this.library("indexOfFrom", [list, first, second ?? 0], facts) : this.refuse("indexOf from a place that is no whole number");
      case "lastIndexOf": return args.length !== 1 ? this.refuse("lastIndexOf from a place on") : this.library(name, [list, first], facts);
      case "reduceRight": return args.length < 2 ? this.refuse("reduceRight without what it begins from") : this.library(more(2) ? "reduceRightAt" : name, [list, first, second], facts);
      case "join": return elements.some(one => one === undefined || one === null || one instanceof Choice && maybeUndefined(one)) ? this.refuse("join of a list some of whose elements may be undefined") : this.library(name, [list, first], facts);
      case "flat": return args.length > 0 && first !== 1 ? this.refuse("flat of more than the lists in the list") : elements.every(one => !(one instanceof Choice) && !Array.isArray(one) && !this.listLike(one)) ? list : this.library(name, [list], facts);
      case "with": return this.wholeOr(first) ? this.library(name, [list, first, second], facts) : this.refuse("with of a place that is no whole number");
      default: {
        if (args.length === 0) return list;
        if (!this.wholeOr(first) || args.length > 1 && !this.wholeOr(second)) return this.refuse(`${name} at a place that is no whole number`);
        return args.length === 1 ? this.library("cut", [list, first], facts) : this.library("toSpliced", [list, first, second, args.slice(2)], facts);
      }
    }
  }
  private picking(list: unknown, index: unknown, facts: Facts | undefined): unknown { return rangeOf(index)[0] >= 0 ? this.read(list, index, facts) : this.library("at", [list, index], facts); }
  private thrown(): never { throw THROWN; }
  private bindTo(pattern: Ast, value: unknown, env: Env, facts: Facts | undefined): void {
    switch (pattern.type) {
      case "Identifier": {
        value = this.gatheredObject(value, facts);
        if (!this.changes().names.has(pattern.name)) { env.names.set(pattern.name, value); return; }
        const cell = new Cell();
        env.names.set(pattern.name, cell);
        this.store = new Map(this.store).set(cell, value);
        return;
      }
      case "AssignmentPattern": this.bindTo(pattern.left, this.over(value, facts, (held, known) => held === undefined ? this.eval(pattern.right, env, known) : held), env, facts); return;
      case "ArrayPattern":
        if (value instanceof Choice) value = this.gatheredObject(value, facts);
        if (!Array.isArray(value) && !isTuple(value) && !(value instanceof Place && value.schema.kind === "array")) return this.refuse("something else than a list taken apart as one");
        pattern.elements.forEach((element: Ast, index: number) => { if (element !== null) this.bindTo(element, this.read(value, index, facts), env, facts); }); return;
      case "ObjectPattern": {
        const taken: string[] = [];
        // Of what is not there nothing is taken apart, whatever is asked of it.
        value = this.over(value, facts, held => { if (held === undefined || held === null) throw THROWN; return held; });
        for (const property of pattern.properties) {
          if (property.type === "RestElement") { this.bindTo(property.argument, this.cased(value, facts, (held, known) => keptOrder(Object.fromEntries(this.entriesOf(held, known).filter(([key, one]) => !taken.includes(key) && (one !== undefined || !(held instanceof Place)))), held)), env, facts); continue; }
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
  private block(statements: readonly Ast[], env: Env, facts: Facts | undefined, after: (facts: Facts | undefined) => unknown, out: Out, all: readonly Ast[] = statements): unknown {
    const declared = new Set<string>();
    const inside: Env = { names: new Map(), declared, outer: env };
    for (const node of all) {
      if (node.type === "VariableDeclaration") for (const item of node.declarations) for (const name of namesIn(item.id)) declared.add(name);
      // A function stands from the start of its block, whatever comes before it.
      if (node.type === "FunctionDeclaration") inside.names.set(node.id.name, new Closure(node, inside, this.where));
    }
    return this.run(statements, 0, inside, facts, after, out);
  }
  private run(statements: readonly Ast[], from: number, env: Env, facts: Facts | undefined, after: (facts: Facts | undefined) => unknown, out: Out): unknown {
    const node = statements[from];
    if (node === undefined) return after(facts);
    const rest = (known: Facts | undefined, names = env) => this.run(statements, from + 1, names, known, after, out);
    this.at = node;
    const nothing = () => undefined;
    switch (node.type) {
      case "ReturnStatement": { const answer = node.argument === null ? undefined : this.eval(node.argument, env, facts); return out.back === undefined ? answer : out.back(answer); }
      case "ThrowStatement": throw THROWN;
      case "BreakStatement": return out.leave === undefined || node.label !== null ? this.refuse("a break out of anything but a switch or a loop") : out.leave(facts);
      case "ContinueStatement": return out.next === undefined || node.label !== null ? this.refuse("a continue of anything but the loop around it") : out.next(facts);
      case "EmptyStatement": case "TSTypeAliasDeclaration": case "TSInterfaceDeclaration": return rest(facts);
      case "BlockStatement": return this.block(node.body, env, facts, known => rest(known), out);
      // Read here with the names given a value above it.
      case "FunctionDeclaration": { const inner: Env = { names: new Map(), outer: env }; inner.names.set(node.id.name, new Closure(node, inner, this.where)); return rest(facts, inner); }
      case "VariableDeclaration": {
        if (node.kind === "var" && node.declarations.some((item: Ast) => item.init === null)) return this.refuse("a var given its value later; write let");
        // What follows an `if` is read once for each of its sides, so each reading has names of its own.
        const inner: Env = { names: new Map(), outer: env };
        for (const item of node.declarations) { this.bindTo(item.id, item.init === null ? undefined : this.eval(item.init, inner, facts), inner, facts); if (item.id.type === "Identifier") this.own(item.id.name, item.init); }
        return rest(facts, inner);
      }
      case "IfStatement": {
        const test = this.eval(node.test, env, facts);
        // Both sides go on to what follows, which is then read once, with what each side gave the variables.
        if (leavesOf(node).size === 0) {
          this.branch(test, facts, known => this.run([node.consequent], 0, env, known, nothing, out), known => node.alternate === null ? undefined : this.run([node.alternate], 0, env, known, nothing, out));
          return rest(facts);
        }
        return this.branch(test, facts, known => this.run([node.consequent], 0, env, known, rest, out), known => node.alternate === null ? rest(known) : this.run([node.alternate], 0, env, known, rest, out));
      }
      case "SwitchStatement": {
        const on = this.eval(node.discriminant, env, facts), written: readonly Ast[] = node.cases.flatMap((item: Ast) => item.consequent), once = leavesOf(node).size === 0;
        const past = (known: Facts | undefined) => once ? undefined : rest(known);
        const body = (index: number, known: Facts | undefined): unknown => this.block(node.cases.slice(index).flatMap((item: Ast) => item.consequent), env, known, past, { ...out, leave: past }, written);
        const pick = (index: number, known: Facts | undefined): unknown => {
          const item = node.cases[index];
          if (item === undefined) { const other = node.cases.findIndex((one: Ast) => one.test === null); return other < 0 ? past(known) : body(other, known); }
          return item.test === null ? pick(index + 1, known) : this.branch(this.strictly(on, this.eval(item.test, env, known), known), known, held => body(index, held), left => pick(index + 1, left));
        };
        // A sum or an enum read to its last case has no other left, so the way past every case is not taken where they are all written.
        const values = on instanceof Place && on.schema.kind === "enum" ? on.schema.values as string[] : undefined;
        const cases = node.cases.filter((item: Ast) => item.test !== null).map((item: Ast) => item.test.value);
        let answer: unknown;
        if (values !== undefined && values.every(value => cases.includes(value)) && node.cases.every((item: Ast) => item.test === null || item.test.type === "Literal")) {
          const last = node.cases.findLastIndex((item: Ast) => item.test !== null);
          const closing = (index: number, known: Facts | undefined): unknown => index === last ? body(index, assume(known, this.compared("==", on, node.cases[index].test.value, known), true))
            : node.cases[index].test === null ? closing(index + 1, known) : this.branch(this.strictly(on, node.cases[index].test.value, known), known, held => body(index, held), left => closing(index + 1, left));
          answer = closing(0, facts);
        } else answer = pick(0, facts);
        return once ? rest(facts) : answer;
      }
      case "ForOfStatement": {
        if (node.await || node.left.type !== "VariableDeclaration") return this.refuse("a loop that gives its elements to anything but a variable of its own");
        // `list.entries()` hands each element with its place.
        const { right } = node, counted = right.type === "CallExpression" && right.arguments.length === 0 && right.callee.type === "MemberExpression" && !right.callee.computed && right.callee.property.name === "entries" && right.callee.object.name !== "Object";
        let list = this.eval(counted ? right.callee.object : right, env, facts);
        // Each entry of a map is its key and its value.
        const entries = list instanceof Kept && list.kind === "map" || list instanceof Map;
        if (counted && !entries && (list instanceof Kept || list instanceof Set)) return this.refuse("the entries of a set");
        if (entries) list = (list instanceof Map ? this.kept("map", list, facts) as Kept : list as Kept).list;
        else list = this.over(list, facts, (list, known) => this.iterated(list, known));
        const named = (one: unknown, index: unknown, known: Facts | undefined): Env => {
          const inside: Env = { names: new Map(), outer: env };
          this.bindTo(node.left.declarations[0].id, entries ? [this.read(one, "key", known), this.read(one, "value", known)] : counted ? [index, one] : one, inside, known);
          return inside;
        };
        this.at = node;
        return this.looped(list, counted && !entries, node.body, named, facts, rest, out);
      }
      case "ForInStatement": {
        if (node.left.type !== "VariableDeclaration") return this.refuse("a loop that gives its keys to anything but a variable of its own");
        const held = this.eval(node.right, env, facts), keys = this.method(Object, "keys", [this.over(held, facts, one => Array.isArray(one) || this.listLike(one) ? this.refuse("the places of a list as the texts for … in makes of them") : one ?? {})], facts);
        this.at = node;
        return this.looped(keys, false, node.body, (key, _, known) => { const inside: Env = { names: new Map(), outer: env }; this.bindTo(node.left.declarations[0].id, key, inside, known); return inside; }, facts, rest, out);
      }
      case "ForStatement": case "WhileStatement": case "DoWhileStatement": {
        const first: Env = { names: new Map(), outer: env };
        if (node.init?.type === "VariableDeclaration") { if (node.init.kind === "var") return this.refuse("a var in a loop; write let"); for (const item of node.init.declarations) this.bindTo(item.id, item.init === null ? undefined : this.eval(item.init, first, facts), first, facts); }
        else if (node.init) this.eval(node.init, first, facts);
        const leaves = leavesOf(node.body), onward = leaves.has("return") || leaves.has("break");
        // What follows a loop nothing leaves is read once, with what each way through it gave the variables.
        const past = onward ? rest : nothing;
        const asked = (names: Env, known: Facts | undefined) => { this.turning++; try { return this.truth(this.eval(node.test, names, known), known); } finally { this.turning--; } };
        let turns = 0;
        const turn = (names: Env, known: Facts | undefined, started = false): unknown => {
          this.counted();
          this.at = node;
          const test = node.test && !(started && node.type === "DoWhileStatement") ? asked(names, known) : true;
          if (test === false) return past(known);
          // Each turn has variables of its own, which a function made in it keeps.
          const next = (known: Facts | undefined): unknown => {
            const own: Env = { names: new Map(), outer: env };
            for (const [name, held] of names.names) { const cell = new Cell(); if (held instanceof Cell) { this.give(cell, this.store.get(held)); own.names.set(name, cell); } else own.names.set(name, held); }
            if (node.update) this.eval(node.update, own, known);
            return turn(own, known);
          };
          const body = (known: Facts | undefined): unknown => {
            if (onward) return this.run([node.body], 0, names, known, next, { ...out, next, leave: known => rest(known) });
            this.run([node.body], 0, names, known, nothing, { ...out, next: nothing });
            return next(known);
          };
          if (test !== true) {
            const over = names === first ? this.countedOver(node, first) : undefined;
            if (over === undefined) return ++turns > VALUES || test instanceof Choice ? this.refuse(`a loop whose end turns on the state; write for … of, for (let i = 0; i < list.length; i++), or one that ends within ${VALUES} turns by the bounds of the schema`) : this.branch(test, known, body, past);
            const cell = this.cellOf(first, over.root), held = cell && this.store.get(cell);
            const named = (_: unknown, index: unknown): Env => cell !== undefined && this.store.get(cell) !== held ? this.refuse(`${over.root}, which the loop over it changes`) : { names: new Map([[over.name, index]]), outer: env };
            const list = this.eval(over.list, first, known);
            this.at = node;
            return this.looped(list, true, node.body, named, known, past, out);
          }
          return body(known);
        };
        const answer = turn(first, facts, true);
        return onward ? answer : rest(facts);
      }
      case "ExpressionStatement": this.eval(node.expression, env, facts); return rest(facts);
      default: return this.refuse(`a ${node.type}`);
    }
  }
  // `for (let i = 0; i < list.length; i++)` over a list nothing in the loop changes, whose every element is read at its place.
  private countedOver(node: Ast, env: Env): { readonly name: string; readonly list: Ast; readonly root: string } | undefined {
    const [item, ...more] = node.init?.type === "VariableDeclaration" ? node.init.declarations : [], { test, update } = node, name = item?.id.name as string | undefined;
    if (name === undefined || more.length > 0 || this.lookup(env, name) !== 0 || test.type !== "BinaryExpression" || test.operator !== "<" || test.left.name !== name) return undefined;
    if (test.right.type !== "MemberExpression" || test.right.computed || test.right.property.name !== "length") return undefined;
    const steps = update?.type === "UpdateExpression" ? update.operator === "++" && update.argument.name === name : update?.type === "AssignmentExpression" && update.operator === "+=" && update.left.name === name && update.right.value === 1;
    const list = test.right.object, inside = changesOf(node.body, true).names;
    for (let at = list; at.type !== "Identifier"; at = at.object) if (at.type !== "MemberExpression" || at.computed) return undefined;
    let root = list;
    while (root.type === "MemberExpression") root = root.object;
    return steps && !inside.has(name) && !inside.has(root.name) ? { name, list, root: root.name } : undefined;
  }
  // The body of a loop over each element. `indexed`: whether the body is handed the place of the element.
  private looped(list: unknown, indexed: boolean, body: Ast, named: (one: unknown, index: unknown, known: Facts | undefined) => Env, facts: Facts | undefined, rest: (facts: Facts | undefined) => unknown, out: Out): unknown {
    const leaves = leavesOf(body), back = leaves.has("return"), onward = back || leaves.has("break"), nothing = () => undefined;
    let nothingAnswered = false;
    const each = (list: unknown, facts: Facts | undefined): unknown => {
      if (Array.isArray(list)) {
        const step = (index: number, known: Facts | undefined): unknown => {
          if (index === list.length) return onward ? rest(known) : undefined;
          const names = named(list[index], index, known), next = (known: Facts | undefined) => step(index + 1, known);
          if (onward) return this.run([body], 0, names, known, next, { ...out, next, leave: known => rest(known) });
          this.run([body], 0, names, known, nothing, { ...out, next: nothing });
          return next(known);
        };
        return step(0, facts);
      }
      if (!this.listLike(list)) return this.refuse("a loop over anything but a list");
      const on = { how: "on" };
      const walk = (carried: unknown, one: unknown, index: unknown, known: Facts | undefined): unknown => {
        const turn = (known: Facts | undefined) => this.run([body], 0, named(one, index, known), known, () => onward ? on : undefined, { next: () => onward ? on : undefined, leave: () => ({ how: "left" }), back: value => this.over(value, known, value => value === undefined ? (nothingAnswered = true, { how: "none" }) : { how: "back", value }) });
        return onward ? this.branch(this.strictly(this.read(carried, "how", known), "on", known), known, turn, () => carried) : turn(known);
      };
      const place = this.placed(list, facts), within = (index: unknown, known: Facts | undefined) => assume(known, this.within((index as Place).term, place.term), true);
      const end = indexed ? this.walkedWith(place, onward ? on : undefined, (carried, one, index, known) => walk(carried, one, index, index instanceof Place ? within(index, known) : known), facts)
        : this.walked(place, onward ? on : undefined, (carried, one, known) => walk(carried, one, undefined, known), facts);
      if (!onward) return undefined;
      if (!back) return rest(facts);
      const answer = (value: unknown) => out.back === undefined ? value : out.back(value), how = (one: string, known: Facts | undefined) => this.strictly(this.read(end, "how", known), one, known);
      // What it answered is there whenever it says it answered something.
      return this.branch(how("back", facts), facts, known => answer(this.read(end, "value", end instanceof Place && isTerm(end.term.value) ? assume(known, { kind: "relation", relation: "hasKey", subject: end.term, other: "value" } as Rule, true) : known)),
        known => nothingAnswered ? this.branch(how("none", known), known, () => answer(undefined), rest) : rest(known));
    };
    if (onward) return this.over(this.gathered(list, facts), facts, each);
    this.over(this.gathered(list, facts), facts, (list, known) => { each(list, known); return undefined; });
    return rest(facts);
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
      case "Literal": return node.regex ? new RegExp(node.regex.pattern, node.regex.flags) : node.bigint ? BigInt(node.bigint) : node.value;
      case "Identifier": return this.lookup(env, node.name);
      case "TSNonNullExpression": case "ParenthesizedExpression": case "TSAsExpression": case "TSSatisfiesExpression": case "TSInstantiationExpression": return read(node.expression);
      case "ChainExpression": return this.over(read(node.expression), facts, value => value === SKIPPED ? undefined : value);
      case "ArrowFunctionExpression": case "FunctionExpression": return new Closure(node, env, this.where);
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
        if (node.operator === "typeof") return this.over(read(node.argument), facts, value => value instanceof Closure ? "function" : value instanceof Unwritten ? "string" : value instanceof Numerator ? "bigint"
          : ((kind: string) => kind === "decimal" || kind === "rational" ? "object" : kind)(typeOf(value)));
        if (node.operator === "delete") return this.deleted(node.argument, env, facts);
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
        const object = this.gathered(read(node.object), facts);
        const key = (known: Facts | undefined) => node.computed ? read(node.property, known) : node.property.name;
        return this.over(object, facts, (value, known) => value === SKIPPED || ((value === undefined || value === null) && node.optional) ? SKIPPED : this.read(value, key(known), known));
      }
      case "NewExpression": {
        // `new Map(list.map(one => [key, value]))`: the pairs are no list a model holds, so each is put into the map as it is made.
        const [from] = node.arguments as Ast[], pairs = from?.type === "CallExpression" && from.arguments.length === 1 && from.callee.type === "MemberExpression" && !from.callee.computed && from.callee.property.name === "map" ? from : undefined;
        if (pairs !== undefined && node.arguments.length === 1 && node.callee.type === "Identifier" && read(node.callee) === Map) {
          const list = this.gathered(read(pairs.callee.object), facts), pair = read(pairs.arguments[0]);
          if (!Array.isArray(list)) return this.over(list, facts, (list, known) => Array.isArray(list) ? this.kept("map", this.method(list, "map", [pair], known), known) : this.listLike(list) ? new Kept("map", this.library(this.closureOf(pair)?.node.params.length === 1 ? "paired" : "pairedAt", [list, pair], known)) : this.refuse("a map made of anything but a list"));
        }
        const made = read(node.callee), args = node.arguments.map((arg: Ast) => read(arg)) as unknown[];
        if (made === Set || made === Map) return args.length > 1 ? this.refuse("a set or a map made of more than one value") : this.kept(made === Set ? "set" : "map", args[0], facts);
        if (typeof made !== "function" || made === Date && args.length === 0) return this.refuse("a value made by new that is not the same each time");
        return [made, ...args].some(holdsSymbol) ? this.refuse("a value made by new of what the state holds") : native(() => Reflect.construct(made, args) as unknown);
      }
      case "AssignmentExpression": case "UpdateExpression": return this.assigned(node, env, facts);
      case "CallExpression": {
        const { callee } = node;
        // The arguments whose owner changes them later, by their places.
        const lent = (node.arguments as Ast[]).flatMap((arg, index) => arg.type === "Identifier" && (this.changes().lends.has(arg) || this.lentTo(env, arg.name)) ? [index] : []);
        if (lent.length > 0 && node.arguments.some((arg: Ast) => arg.type === "SpreadElement")) return this.refuse("a list spread into a call beside what is changed in place later");
        const lending = (run: () => unknown): unknown => {
          this.lending = lent.length > 0 ? lent : undefined;
          const answer = run();
          return this.lending === undefined ? answer : this.refuse("what is changed in place later, handed to a function that may keep it");
        };
        const spread = node.arguments.some((arg: Ast) => arg.type === "SpreadElement");
        const args = (known: Facts | undefined): unknown[] => {
          const given = !spread ? node.arguments.map((arg: Ast) => read(arg, known)) as unknown[] : this.list({ ...node, elements: node.arguments }, env, known);
          return Array.isArray(given) ? given : this.refuse("a list of the state spread into a call");
        };
        // `Math.max(...list)`, and `list.push(...more)`: what is spread is a list whose length turns on the state.
        const method = callee.type === "MemberExpression" && !callee.computed ? callee.property.name as string : undefined;
        if (spread && (method === "max" || method === "min") && read(callee.object) === Math) {
          const given = (node.arguments as Ast[]).map(arg => arg.type === "SpreadElement" ? this.gathered(this.list({ ...node, elements: [arg] }, env, facts), facts) : [read(arg)]), written = given.filter(Array.isArray).flat() as unknown[];
          return given.filter(one => !Array.isArray(one)).reduce((most, list) => this.over(most, facts, (most, known) => this.over(list, known, (list, inside) => this.library(method, [list, most], inside))), written.length === 0 ? undefined : this.method(Math, method, written, facts));
        }
        if (spread && method === "push" && callee.object.type === "Identifier" && this.cellOf(env, callee.object.name) !== undefined && lent.length === 0) {
          const more = this.standingStill(callee.object.name, env, () => this.list({ ...node, elements: node.arguments }, env, facts));
          if (!Array.isArray(more)) { const cell = this.owned(callee.object.name, env); this.give(cell, this.together(this.store.get(cell), more, facts)); return new Unwritten(this.refusal("what push answers")); }
          return this.grown(callee.object.name, method, more, env, facts);
        }
        if (IN_PLACE.has(callee.property?.name) && !callee.computed && callee.object.type === "Identifier" && this.changedHere(this.cellOf(env, callee.object.name), callee.property.name)) {
          if (lent.length > 0) return this.refuse("what is changed in place later, put into a list that holds it");
          return this.grown(callee.object.name, callee.property.name, this.standingStill(callee.object.name, env, () => args(facts)), env, facts);
        }
        if (callee.type === "MemberExpression") return this.over(this.gathered(read(callee.object), facts), facts, (object, known) => {
          if (object === SKIPPED || ((object === undefined || object === null) && callee.optional)) return SKIPPED;
          if (node.optional) return this.refuse("a method that may not be there");
          const name = callee.computed ? this.eval(callee.property, env, known) : callee.property.name;
          if (typeof name !== "string") return this.refuse("a method whose name is computed from the state");
          // What a reduce begins from is handed on as what is carried, and is the answer where there is nothing to walk.
          if (name === "reduce" && lent.includes(1)) return this.refuse("what is changed in place later, handed to a reduce that may answer it");
          if (!(Array.isArray(object) || this.listLike(object) || object === Object || object === Array || isText(object) || object instanceof Kept)) this.unsure.add(node);
          const given = args(known);
          // A list made by the very expression is no one else's, so sorting it in place is answering it sorted.
          if (name === "sort" || name === "reverse") { if (!freshList(callee.object) || this.unsure.has(callee.object)) return this.refuse(`${name}, which changes a list in place; write ${name === "sort" ? "toSorted" : "toReversed"}, or [...list].${name}`); return lending(() => this.method(object, name === "sort" ? "toSorted" : "toReversed", given, known)); }
          return lending(() => this.method(object, name, given, known));
        });
        return this.over(read(callee), facts, (fn, known) => fn === SKIPPED || ((fn === undefined || fn === null) && node.optional) ? SKIPPED : ((given: unknown[]) => lending(() => this.call(fn, given, known)))(args(known)));
      }
      default: return this.refuse(`a ${node.type}`);
    }
  }
  private object(properties: readonly Ast[], from: number, built: Record<string, unknown>, env: Env, facts: Facts | undefined): unknown {
    const property = properties[from];
    if (property === undefined) return built;
    if (property.type === "SpreadElement") return this.cased(this.eval(property.argument, env, facts), facts, (value, known) => {
      const next = keptOrder({ ...built }, built, value);
      if (value instanceof Closure) return this.refuse("a function spread into an object");
      if (isTuple(value)) return this.refuse("a list of unlike values spread into an object");
      for (const [key, held] of isBoolean(value) ? [] : this.entriesOf(value, known, false)) {
        // Whether such a field is there is not known, nor asked where nothing stands in its place: what is made has it as the one it is made of does.
        if (value instanceof Place && value.schema.shape !== undefined && MADE.has(value.schema.shape[key]) && maybeUndefined(held)) {
          if (Object.hasOwn(built, key)) return this.refuse(`whether ${key}, which may be undefined, is there`);
          next[key] = this.read(value, key, undefined);
          continue;
        }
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
    if (typeof key !== "string" && holdsSymbol(key)) return this.over(key, facts, (key, known) => this.keyedBy(key, properties, from, built, env, known));
    if (typeof key !== "string") return this.refuse("a key computed from the state");
    if (key === "__proto__") return this.refuse("a key that gives an object its prototype");
    const value = this.eval(property.value, env, facts);
    return this.object(properties, from + 1, keptOrder({ ...built, [key]: value }, built), env, facts);
  }
  // `{ ...counts, [item.kind]: 1 }`: each field the name may be holds the value where it is, or, where the object lacks one of them, an object for each name.
  private keyedBy(key: unknown, properties: readonly Ast[], from: number, built: Record<string, unknown>, env: Env, facts: Facts | undefined): unknown {
    const names = this.valuesOf(key), property = properties[from]!, goOn = (made: Record<string, unknown>, known: Facts | undefined) => this.object(properties, from + 1, keptOrder(made, built), env, known);
    if (typeof key === "string") return key === "__proto__" ? this.refuse("a key that gives an object its prototype") : goOn({ ...built, [key]: this.eval(property.value, env, facts) }, facts);
    if (names === undefined || names.includes("__proto__") || names.some(name => typeof name !== "string")) return this.refuse("a key computed from the state");
    const value = this.eval(property.value, env, facts);
    if (!names.every(name => Object.hasOwn(built, name as string))) return this.valued(key, facts, (name, known) => goOn({ ...built, [name as string]: value }, known))!.answer;
    return goOn({ ...built, ...Object.fromEntries((names as string[]).map(name => [name, this.either(this.compared("==", key, name, facts), facts, () => value, () => built[name])])) }, facts);
  }
  private list(node: Ast, env: Env, facts: Facts | undefined): unknown {
    let built: unknown = [];
    for (const element of node.elements) {
      if (element === null) return this.refuse("a list with a hole in it");
      const value = this.eval(element.type === "SpreadElement" ? element.argument : element, env, facts);
      if (built instanceof Characters) return this.refuse("the characters of a text put into a list with others");
      built = element.type === "SpreadElement" ? this.spread(built, value, facts) : this.over(built, facts, (list, known) => this.appended(list, value, known));
    }
    return built;
  }
}
// The functions of JavaScript that read of what a list hands them no more than the element.
const ONE_BY_ONE = new Map<unknown, Ast>([Boolean, String, Number, Number.isInteger, Number.isSafeInteger, Number.isFinite, Array.isArray, Math.abs, Math.floor, Math.ceil, Math.round, Math.trunc].map(fn => [fn, (parseSync("one.ts", "one => asked(one)").program as Any).body[0].expression as Ast]));
const holdsClosure = (value: unknown): boolean => value instanceof Closure || typeof value === "function" || (Array.isArray(value) ? value.some(holdsClosure) : plainObject(value) && Object.values(value).some(holdsClosure));
// The texts a regular expression finds, where it is made of texts alone: each at the start, at the end, both or anywhere. Undefined for any other.
function waysOfText(source: string): readonly { readonly start: boolean; readonly end: boolean; readonly says: string }[] | undefined {
  const split = (text: string): string[] | undefined => {
    const parts = [""];
    let depth = 0;
    for (let index = 0; index < text.length; index++) {
      const one = text[index]!;
      if (one === "\\") { parts[parts.length - 1] += one + (text[++index] ?? ""); continue; }
      if (one === "(") depth++;
      if (one === ")" && --depth < 0) return undefined;
      if (one === "|" && depth === 0) parts.push(""); else parts[parts.length - 1] += one;
    }
    return depth === 0 ? parts : undefined;
  };
  const literal = (text: string): string | undefined => /^(?:[^\\^$.*+?()[\]{}|]|\\[\\^$.*+?()[\]{}|/-])*$/.test(text) ? text.replace(/\\(.)/g, "$1") : undefined;
  const ways = split(source)?.flatMap(way => {
    const start = way.startsWith("^"), end = /(?:^|[^\\])(?:\\\\)*\$$/.test(way), body = way.slice(start ? 1 : 0, end ? -1 : undefined);
    const group = /^\((?:\?:)?(.*)\)$/s.exec(body), inside = group && split(group[1]!);
    return (inside && split(body)?.length === 1 && inside.every(one => literal(one) !== undefined) ? inside : [body]).map(one => ({ start, end, says: literal(one) }));
  });
  return ways?.every((way): way is { start: boolean; end: boolean; says: string } => way.says !== undefined) ? ways : undefined;
}
// Whether an expression answers a list nothing else holds.
function freshList(node: Ast): boolean {
  if (["ParenthesizedExpression", "TSAsExpression", "TSSatisfiesExpression", "TSNonNullExpression"].includes(node.type)) return freshList(node.expression);
  if (node.type === "ArrayExpression") return true;
  if (node.type !== "CallExpression" || node.callee.type !== "MemberExpression" || node.callee.computed) return false;
  const { object, property } = node.callee;
  if (object.type === "Identifier" && (object.name === "Object" && ["keys", "values", "entries"].includes(property.name) || object.name === "Array" && ["from", "of"].includes(property.name))) return true;
  return ["map", "filter", "flatMap", "slice", "concat", "toSorted", "toReversed", "toSpliced", "with", "flat", "split"].includes(property.name) || ["sort", "reverse"].includes(property.name) && freshList(object);
}
const calculate = (operator: string, a: Any, b: Any): unknown => {
  switch (operator) {
    case "+": return a + b; case "-": return a - b; case "*": return a * b; case "/": return a / b; case "%": return a % b; case "**": return a ** b;
    case "<": return a < b; case "<=": return a <= b; case ">": return a > b; case ">=": return a >= b;
    default: throw new Unread(`${operator} is not read`);
  }
};

// Where a statement goes on other than to the next one: out of the loop or switch around it, to the next turn of the loop, and out of the function where a loop stands between.
interface Out { readonly leave?: (facts: Facts | undefined) => unknown; readonly next?: (facts: Facts | undefined) => unknown; readonly back?: (value: unknown) => unknown }
const LOOPS = new Set(["ForOfStatement", "ForStatement", "WhileStatement", "DoWhileStatement", "ForInStatement"]);
const childrenOf = (node: Ast): Ast[] => Object.entries(node).flatMap(([key, value]) => key === "source" ? [] : (Array.isArray(value) ? value : [value]).filter(one => one !== null && typeof one === "object" && typeof one.type === "string"));
const leaving = new WeakMap<object, ReadonlySet<string>>();
// The ways a statement may leave itself by.
function leavesOf(node: Ast): ReadonlySet<string> {
  const known = leaving.get(node);
  if (known !== undefined) return known;
  const found = new Set<string>();
  if (!isFunction(node)) {
    const own = ({ ReturnStatement: "return", ThrowStatement: "throw", BreakStatement: "break", ContinueStatement: "continue" } as Readonly<Record<string, string>>)[node.type];
    if (own !== undefined) found.add(own);
    for (const child of childrenOf(node)) for (const one of leavesOf(child)) found.add(one);
    if (LOOPS.has(node.type)) { found.delete("break"); found.delete("continue"); }
    if (node.type === "SwitchStatement") found.delete("break");
  }
  leaving.set(node, found);
  return found;
}
function namesIn(pattern: Ast): readonly string[] {
  switch (pattern?.type) {
    case "Identifier": return [pattern.name];
    case "ObjectPattern": return pattern.properties.flatMap((property: Ast) => namesIn(property.type === "RestElement" ? property.argument : property.value));
    case "ArrayPattern": return pattern.elements.flatMap(namesIn);
    case "AssignmentPattern": return namesIn(pattern.left);
    case "RestElement": return namesIn(pattern.argument);
    default: return [];
  }
}
// The variables of a function given another value somewhere, and of those whose value is changed in place, why it may be held by something else too.
// `lends`: where one of them is handed to a function before it is changed again, which is well where that function only reads it.
interface Changes { readonly names: ReadonlySet<string>; readonly inPlace: ReadonlySet<string>; readonly shared: ReadonlyMap<string, string>; readonly lends: ReadonlySet<Ast>; readonly uses: ReadonlyMap<string, readonly Standing[]>; readonly declared: ReadonlyMap<string, readonly Standing[]> }
interface Standing { readonly node: Ast; readonly above: readonly Ast[] }
const changed = new WeakMap<object, Changes>();
const NO_CHANGES: Changes = { names: new Set(), inPlace: new Set(), shared: new Map(), lends: new Set(), uses: new Map(), declared: new Map() };
// Methods that read a list and keep nothing of it but its elements.
const READING = new Set(["at", "every", "some", "filter", "find", "findIndex", "findLast", "findLastIndex", "map", "flatMap", "reduce", "includes", "indexOf", "slice", "concat", "join", "forEach", "entries", "toSorted", "toReversed", "lastIndexOf", "reduceRight", "with", "toSpliced", "flat", "has", "get", "keys", "values"]);
function changesOf(root: Ast | undefined, namesOnly = false): Changes {
  if (root === undefined) return NO_CHANGES;
  const known = changed.get(root);
  if (known !== undefined) return known;
  const names = new Set<string>(), inPlace = new Map<string, Standing[]>(), uses = new Map<string, Standing[]>(), declared = new Map<string, Standing[]>(), lends = new Set<Ast>();
  const note = (to: Map<string, Standing[]>, name: string, at: Standing) => { to.set(name, [...to.get(name) ?? [], at]); };
  const visit = (node: Ast, above: readonly Ast[]): void => {
    if (node.type.startsWith("TS") && !["TSAsExpression", "TSNonNullExpression", "TSSatisfiesExpression", "TSInstantiationExpression"].includes(node.type)) return;
    const at = { node, above }, parent = above.at(-1);
    const changedIn = (target: Ast): void => { if (target.type === "MemberExpression" && target.object.type === "Identifier") { names.add(target.object.name); note(inPlace, target.object.name, at); } else for (const name of namesIn(target)) names.add(name); };
    if (node.type === "AssignmentExpression") changedIn(node.left);
    if (node.type === "UpdateExpression" || node.type === "UnaryExpression" && node.operator === "delete") changedIn(node.argument);
    if (node.type === "CallExpression" && node.callee.type === "MemberExpression" && !node.callee.computed && IN_PLACE.has(node.callee.property.name)) changedIn(node.callee);
    if (node.type === "VariableDeclarator") for (const name of namesIn(node.id)) note(declared, name, at);
    if (isFunction(node)) { for (const param of node.params) for (const name of namesIn(param)) note(declared, name, at); if (node.id) note(declared, node.id.name, at); }
    if (node.type === "Identifier" && !(parent?.type === "MemberExpression" && parent.property === node && !parent.computed) && !(parent?.type === "Property" && parent.key === node && !parent.computed && !parent.shorthand)) note(uses, node.name, at);
    for (const child of childrenOf(node)) visit(child, [...above, node]);
  };
  visit(root, []);
  const shared = new Map<string, string>();
  if (!namesOnly) for (const [name, changes] of inPlace) { const why = sharedBy(name, changes, uses.get(name) ?? [], declared.get(name) ?? [], lends); if (why !== undefined) shared.set(name, why); }
  const made = { names, inPlace: new Set(inPlace.keys()), shared, lends, uses, declared };
  if (!namesOnly) changed.set(root, made);
  return made;
}
const inside = (node: Ast, { node: one, above }: Standing): boolean => one === node || above.includes(node);
// Whether a variable is read where it stands and nothing keeps it: the method that reads it, or true where nothing is run while it does.
function readAt({ node, above }: Standing): boolean | { readonly method: string; readonly call: Ast } {
  const parent = above.at(-1), over = above.at(-2);
  if (parent.type === "MemberExpression" && parent.object === node) {
    if (!(over?.type === "CallExpression" && over.callee === parent)) return true;
    const method = parent.computed ? undefined : parent.property.name as string;
    if (IN_PLACE.has(method!)) return true;
    return method !== undefined && READING.has(method) && (over.arguments as Ast[]).every(arg => !isFunction(arg) || arg.params.length <= (method === "reduce" ? 3 : 2) && arg.params.every((param: Ast) => param.type !== "RestElement")) ? { method, call: over } : false;
  }
  return parent.type === "SpreadElement" || parent.type === "VariableDeclarator" && parent.init === node && parent.id.type !== "Identifier" || parent.type === "ForOfStatement" && parent.right === node;
}
const argument = ({ node, above }: Standing): boolean => above.at(-1)?.type === "CallExpression" && above.at(-1).arguments.includes(node);
// A function written in the call of a list's method is run there; any other may be run at any time.
const inline = (fn: Ast, above: readonly Ast[]): boolean => { const call = above[above.indexOf(fn) - 1]; return call?.type === "CallExpression" && call.arguments.includes(fn) && call.callee.type === "MemberExpression" && !call.callee.computed && READING.has(call.callee.property.name); };
// Whether a function does nothing with a parameter but read it, or hand it on to another that may be asked the same.
function readsOnly(fn: Ast, index: number, root: Ast | undefined): string | undefined {
  const param = fn.params[index], { uses, declared, names } = changesOf(root);
  if (param?.type !== "Identifier" || names.has(param.name) || (declared.get(param.name) ?? []).filter(one => inside(fn, one)).length !== 1) return undefined;
  return (uses.get(param.name) ?? []).filter(use => inside(fn, use) && use.node !== param).every(use => (argument(use) || readAt(use) !== false) && use.above.slice(use.above.indexOf(fn) + 1).every(one => !isFunction(one) || inline(one, use.above))) ? param.name as string : undefined;
}
// The value a variable holds is its own while it was made for it (`[]`, `{ … }`) and nothing else was handed it before the last time it is changed.
function sharedBy(name: string, changes: readonly Standing[], uses: readonly Standing[], declared: readonly Standing[], lends: Set<Ast>): string | undefined {
  const fresh = (value: Ast | null): boolean => value !== null && (["ArrayExpression", "ObjectExpression"].includes(value.type) || ["TSAsExpression", "TSSatisfiesExpression", "TSNonNullExpression", "ParenthesizedExpression"].includes(value.type) && fresh(value.expression) || freshList(value) || value.type === "NewExpression" && value.callee.type === "Identifier" && ["Set", "Map"].includes(value.callee.name));
  const [at, ...more] = declared;
  if (at === undefined || more.length > 0) return more.length > 0 ? "where another variable has the same name" : "though it is not made in this function";
  if (at.node.type !== "VariableDeclarator" || at.node.id.type !== "Identifier" || !fresh(at.node.init)) return "though it is not made here as a list or an object of its own (`[]`, `{ … }`)";
  const home = at.above.findLastIndex(isFunction), within = (above: readonly Ast[]): readonly Ast[] => above.slice(at.above.findLastIndex((one, index) => above[index] === one) + 1);
  const repeats = (above: readonly Ast[]): readonly Ast[] => within(above).filter(one => LOOPS.has(one.type) || isFunction(one));
  for (const { above } of changes) if (within(above).some(one => isFunction(one) && !inline(one, above))) return "in a function that may be called at any time";
  for (const use of uses) {
    const { node, above } = use, parent = above.at(-1);
    if (parent === undefined || parent === at.node && parent.id === node) continue;
    if (parent.type === "AssignmentExpression" && parent.left === node) { if (parent.operator === "=" && fresh(parent.right)) continue; return "though it is given a value made elsewhere"; }
    const read = readAt(use), reading = typeof read === "object" ? read.call : parent.type === "ForOfStatement" ? parent.body : undefined;
    if (read !== false && !(reading !== undefined && changes.some(change => inside(reading, change)))) continue;
    if (read !== false) return typeof read === "object" ? `while ${read.method} reads it` : "while a loop goes over it";
    const answering = above.findLast(one => one.type === "ReturnStatement");
    const returned = answering !== undefined && above.findLastIndex(isFunction) === home;
    for (const change of changes) {
      if (returned && !inside(answering, change)) continue;
      const again = repeats(change.above);
      if (node.start >= change.node.end && !repeats(above).some(one => again.includes(one)) && !within(above).some(one => isFunction(one) && !inline(one, above))) continue;
      if (argument(use) && !(parent.callee.type === "MemberExpression" && parent.callee.object.name === name)) { lends.add(node); break; }
      return "after or while something else holds it";
    }
  }
  return undefined;
}


// The schema of what an expression computes, read off the values it may take: nothing in the source says it, and the types are not looked at.
const ABSENT = { kind: "absent" }, NEVER = { kind: "never" };
function schemaOf(value: unknown, refuse: (what: string) => never): Any {
  if (value === undefined) return ABSENT;
  if (value instanceof Choice) return joined(schemaOf(value.yes, refuse), schemaOf(value.no, refuse), refuse);
  if (cased(value) || value instanceof Computed && value.schema.composed) return refuse("a text put together in a walk, which a rule compares in NFC and JavaScript as it is");
  if (value instanceof Computed && value.schema.kind === "string") return plainly(string());
  if (value instanceof Computed && value.schema.kind === "integer") return ranged(rangeOf(value));
  if (value instanceof Place || value instanceof Computed) return tight(value.schema);
  if (isBoolean(value)) return boolean();
  if (typeof value === "string") return value === value.normalize("NFC") ? literal(value) : refuse("a text that is not in NFC");
  if (typeof value === "number") return !Number.isFinite(value) ? refuse(`${value} carried in a walk`) : Number.isSafeInteger(value) ? ranged([value, value]) : number();
  if (typeof value === "bigint") return int64();
  if (isDecimal(value)) return decimal();
  if (isRational(value)) return rationals();
  if (Array.isArray(value)) return listOf(value.map(item => schemaOf(item, refuse)).reduce((a, b) => joined(a, b, refuse), NEVER), refuse);
  if (plainObject(value) && Object.getPrototypeOf(value) === Object.prototype) return mixed(object(Object.fromEntries(Object.entries(value).map(([key, held]) => { const schema = schemaOf(held, refuse); return [key, key.startsWith("$") ? refuse(`a field named ${key} in what is worked out from a list`) : schema === ABSENT ? refuse("a field written as undefined in what is worked out from a list") : schema]; })) as Any), UNORDERED.has(value));
  return refuse("a value computed from a list, of a kind that is not read");
}
const plainly = (schema: Any): Any => { PLAIN.add(schema); return schema; };
const listOf = (element: Any, refuse: (what: string) => never): Any => element === ABSENT || wrapped(element) ? refuse("a list whose elements may be left out") : holdsNever(element) ? { kind: "array", element } : array(element);
// The optional fields of an object made in the source: written as undefined and left out read alike in a list worked out, and not where the source asks which fields there are.
const MADE = new WeakSet<object>();
// Objects that hold their fields in one order on one side of a choice and in another on the other.
const MIXED = new WeakSet<object>();
// And the objects made here of what such a one holds.
const UNORDERED = new WeakSet<object>();
const keptOrder = <T extends object>(made: T, ...from: readonly unknown[]): T => { if (from.some(one => one instanceof Place ? MIXED.has(one.schema) : typeof one === "object" && one !== null && UNORDERED.has(one))) UNORDERED.add(made); return made; };
const mixed = (schema: Any, whether: boolean): Any => { if (whether) MIXED.add(schema); return schema; };
const optional = (schema: Any, made: boolean): Any => { const held = inner(schema), one = held.optional?.() ?? { kind: "optional", schema: held }; if (made || MADE.has(schema)) MADE.add(one); return one; };
// A field one of two objects does not have: it is left out there, and not written as undefined.
const lacked = (schema: Any): Any => wrapped(schema) ? schema : optional(schema, false);
const COUNTED = int().min(0).max(2 ** 32);
const holdsLists = (schema: Any): boolean => ["array", "record"].includes(schema.kind) || schema.kind === "optional" && holdsLists(schema.schema)
  || schema.kind === "object" && Object.values(schema.shape).some(holdsLists) || schema.kind === "variants" && Object.values(schema.variants).some(holdsLists);
const identities = new WeakMap<object, number>();
let identified = 0;
const holdsNever = (schema: Any): boolean => schema === NEVER || schema.kind === "array" && holdsNever(schema.element) || schema.kind === "optional" && holdsNever(schema.schema)
  || schema.kind === "object" && Object.values(schema.shape).some(holdsNever) || schema.kind === "variants" && Object.values(schema.variants).some(holdsNever);
// The whole numbers an expression may come to, which is what the reader knows of it: no schema it writes is held to them, so a list or a sum is what it is when they are passed.
const TIGHT = new WeakSet<object>();
const ranged = ([low, high]: Range): Any => { if (low <= -SAFE && high >= SAFE) return int(); const schema = int().min(Math.max(low, -SAFE)).max(Math.min(high, SAFE)); TIGHT.add(schema); return schema; };
const tight = (schema: Any): Any => bare(schema, held => ranged(held.kind === "literal" ? [held.value, held.value] : rangeOf(new Place(undefined, held))));
const holdsTight = (schema: Any): boolean => TIGHT.has(schema) || [schema.schema, schema.element, schema.value, ...Object.values(schema.shape ?? {}), ...Object.values(schema.variants ?? {})].some(part => typeof part === "object" && part !== null && "kind" in part && holdsTight(part));
const PLACE = "#place";
const isTuple = (value: unknown): boolean => value instanceof Place ? value.schema.kind === "object" && Object.hasOwn(value.schema.shape, `${PLACE}0`) : plainObject(value) && Object.hasOwn(value, `${PLACE}0`);
// Without what bounds it: an accumulator may pass what the list it began from was held to.
function bare(schema: Any, whole: (schema: Any) => Any = () => int()): Any {
  switch (schema.kind) {
    case "integer": return whole(schema);
    case "number": return number();
    case "string": return PLAIN.has(schema) ? schema : string();
    case "enum": return enumOf(schema.values);
    case "optional": return optional(bare(schema.schema, whole), MADE.has(schema));
    case "literal": return typeof schema.value === "string" ? schema : typeof schema.value === "boolean" ? boolean() : typeof schema.value === "number" ? Number.isSafeInteger(schema.value) ? whole(schema) : number() : schema;
    case "decimal": return decimal(schema.scale);
    case "int64": return int64();
    case "rational": return rationals();
    case "rawString": return rawString();
    case "instant": return instant();
    case "date": return date();
    case "time": return time();
    case "datetime": return datetime();
    case "jsDate": return jsDate();
    case "record": return schema.value === undefined ? schema : record(bare(schema.value, whole));
    case "array": return holdsNever(schema.element) ? { kind: "array", element: schema.element } : array(bare(schema.element, whole));
    case "object": return mixed(object(Object.fromEntries(Object.entries(schema.shape).map(([key, held]) => [key, bare(held, whole)])) as Any), MIXED.has(schema));
    case "variants": return mixed(variants(schema.discriminant, Object.fromEntries(Object.entries(schema.variants).map(([tag, held]) => [tag, bare(held, whole)])) as Any), MIXED.has(schema));
    default: return schema;
  }
}
// Marks each object of a schema whose values hold their fields in another order than it does.
function reordered(schema: Any, values: readonly unknown[]): Any {
  const held = values.filter(value => value !== undefined) as Any[];
  switch (schema.kind) {
    case "optional": return optional(reordered(schema.schema, held), MADE.has(schema));
    case "array": return array(reordered(schema.element, held.flat(1)));
    case "record": return record(reordered(schema.value, held.flatMap(value => Object.values(value))));
    case "object": {
      const keys = Object.keys(schema.shape);
      return mixed(object(Object.fromEntries(keys.map(key => [key, reordered(schema.shape[key], held.map(value => value[key]))])) as Any), held.some(value => Object.keys(value).map(key => keys.indexOf(key)).some((place, index, all) => index > 0 && all[index - 1]! > place)));
    }
    case "variants": {
      const cases = Object.fromEntries(Object.entries(schema.variants as Record<string, Any>).map(([tag, one]) => [tag, reordered(one, held.filter(value => value[schema.discriminant] === tag).map(({ [schema.discriminant]: _, ...rest }) => rest))]));
      return mixed(variants(schema.discriminant, cases as Any), Object.values(cases).some(one => MIXED.has(one)) || held.some(value => Object.keys(value)[0] !== schema.discriminant));
    }
    default: return schema;
  }
}
// Every object and sum a schema is made of.
function partsOf(schema: Any, found: Set<Any> = new Set()): Set<Any> {
  if (schema === undefined || found.has(schema)) return found;
  found.add(schema);
  for (const part of [schema.schema, schema.element, schema.value, ...Object.values(schema.shape ?? {}), ...Object.values(schema.variants ?? {})]) if (typeof part === "object" && part !== null && "kind" in part) partsOf(part, found);
  return found;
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
    case "string": return PLAIN.has(schema) ? "plain" : "string";
    case "integer": return TIGHT.has(schema) ? `integer ${rangeOf(new Place(undefined, schema)).join("..")}` : "integer";
    case "number": case "boolean": return schema.kind;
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
  if ([a, b].every(one => one.kind === "string" || texts(one) !== undefined)) return [a, b].every(one => PLAIN.has(one) || texts(one)?.every(ascii)) ? plainly(string()) : string();
  if (a.kind === "integer" && b.kind === "integer") { const [[low, high], [from, to]] = [a, b].map(one => rangeOf(new Place(undefined, one))) as [Range, Range]; return ranged([Math.min(low, from), Math.max(high, to)]); }
  if (NUMBERS.has(a.kind) && NUMBERS.has(b.kind)) return number();
  if (a.kind === "array" && b.kind === "array") return listOf(joined(a.element, b.element, refuse), refuse);
  if (a.kind === "object" && b.kind === "object") return mixed(object(Object.fromEntries([...new Set([...Object.keys(a.shape), ...Object.keys(b.shape)])].map(key => [key, a.shape[key] === undefined ? lacked(b.shape[key]) : b.shape[key] === undefined ? lacked(a.shape[key]) : joined(a.shape[key], b.shape[key], refuse)])) as Any), MIXED.has(a) || MIXED.has(b) || !ordered(a.shape, b.shape));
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
const settledLists = (schema: Any): Any => !holdsNever(schema) && !holdsTight(schema) ? schema : TIGHT.has(schema) ? int() : schema === NEVER ? literal("never") : schema.kind === "array" ? array(settledLists(schema.element)) : schema.kind === "optional" ? optional(settledLists(schema.schema), false)
  : schema.kind === "object" ? object(Object.fromEntries(Object.entries(schema.shape).map(([key, held]) => [key, settledLists(held)])) as Any)
  : schema.kind === "variants" ? variants(schema.discriminant, Object.fromEntries(Object.entries(schema.variants).map(([tag, held]) => [tag, settledLists(held)])) as Any) : schema;

// A condition under which a function of the model throws none of its errors.
export interface Assumption { readonly in: string; readonly holds: Rule | Expression<boolean>; readonly condition: string }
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
// A law that takes long is compared on fewer states: on these many at least, and on more until its reading has taken so many steps.
const ASKED = 30, SPENT = 1_000_000;
// What one answer of the general path counts for, which says nothing of the steps it took.
const GENERAL = 10_000;
// How many steps what is read here may take, a law that tries every event of a list holding what the functions work out for each.
const ROOM = 10_000_000;
// A condition on a sum too large to work out stops there, which is where it does not hold.
// A sum past the whole numbers that are exact fails the assumption that says it stays within them; anything else that stops one is no failure of what it says.
const inexact = (error: unknown): boolean => /outside the exact number range|exceeds the safe range/.test(String((error as Error | undefined)?.message));
const fails = (one: Assumption, scope: unknown): boolean => { try { return !checks(one.holds, scope); } catch (error) { return inexact(error); } };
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
  type Asked = { what: string; scope: unknown; run: () => unknown; quick?: (theirs: unknown) => boolean; counted: Counted };
  // What is read is compiled where it can be. Where that does not answer as the function does, the general path says what there is to say.
  const counts = new Map<string, Counted>(), laws = new Map<unknown, ReturnType<typeof lawOf>>();
  const countOf = (what: string) => { let counted = counts.get(what); if (counted === undefined) counts.set(what, counted = { steps: 0 }); return counted; };
  const quickly = (what: string, law: unknown, roots: Record<string, AnySchema>, whole?: AnySchema) => {
    if (!laws.has(law)) laws.set(law, lawOf(law, roots, whole, countOf(what)));
    return laws.get(law);
  };
  const scopes = <One>(all: readonly One[]): One[] => { const seen = new Set<string>(); return all.filter(one => { const key = shown(one); return !seen.has(key) && (seen.add(key), true); }); };
  const walked = scopes(traces.flatMap(({ steps }) => steps.map(({ before, after, command, events = [] }) => ({ before, after, command, events })))), all: typeof drawn = [];
  for (let index = 0; index < Math.max(walked.length, drawn.length); index++) all.push(...walked.slice(index, index + 1), ...drawn.slice(index, index + 1));
  const places = new Map<string, number>(), given: Any[] = [], model = read.machine as Any, updates = countOf("update");
  const placeOf = (command: Any) => { const key = shown(command); let place = places.get(key); if (place === undefined) { places.set(key, place = given.length); given.push(command); } return place; };
  const quickUpdate = compiledOutputs({ ...model, update: model.recording ?? model.update }, given, updates), quickRefusal = model.refusals === undefined ? undefined : compiledOutputs({ ...model, update: model.refusals }, given, updates);
  const compared = new Map<string, Set<string>>();
  const ofUpdate = { state: machine.state, command: machine.command }, ofMove = { before: machine.state, after: machine.state }, ofStep = { before: machine.state, command: machine.command, after: machine.state, ...machine.event === undefined ? {} : { events: array(machine.event) } };
  const rootsOf = new Map<string, Record<string, AnySchema>>([ofUpdate, ofMove, ofStep].map(roots => [Object.keys(roots).join(), roots]));
  // Whether an assumption fails there, where nothing is claimed.
  const excused = (what: string, scopes: readonly Any[]) => assumes.some(one => one.in === what && scopes.some(scope => {
    const named = rootsOf.get(typeof scope === "object" && scope !== null ? Object.keys(scope).join() : "");
    const ask = quickly(what, one.holds, named ?? {}, named === undefined ? machine.state : undefined);
    return (ask === undefined ? undefined : named === undefined ? ask(scope) : ask(...Object.keys(named).map(name => scope[name]))) !== true && fails(one, scope);
  }));
  for (const { before, after, command, events } of all) {
    const both = { state: before, command }, tag = discriminant === undefined ? undefined : command[discriminant] as string;
    const answers = (one: MachineSpecification<State, Command>): Asked[] => {
      const law = (what: string, holds: unknown, scope: unknown, roots?: Record<string, AnySchema>): Asked => ({
        what, scope, counted: countOf(what), run: () => checks(holds as Any, scope),
        quick: theirs => { const ask = quickly(what, holds, roots ?? {}, roots === undefined ? machine.state : undefined); return ask !== undefined && (roots === undefined ? ask(scope) : ask(...Object.keys(roots).map(name => (scope as Any)[name]))) === theirs; },
      });
      return [
        { what: "update", scope: both, counted: updates, run: () => {
          const outcomes = runMachineOutcomes(one.machine, before, command), stopped = outcomes.find(outcome => outcome.error !== undefined);
          if (stopped !== undefined) throw stopped.error;
          return outcomes;
        }, quick: theirs => {
          const [outcome, ...others] = theirs as readonly { readonly result?: { readonly state: unknown; readonly steps: readonly Any[] } }[], step = outcome?.result?.steps[0];
          if (others.length > 0 || outcome?.result?.steps.length !== 1 || step.performed !== undefined || step.died !== undefined) return false;
          const output = quickUpdate(before, placeOf(command)) as Any;
          if (typeof output !== "object" || output === null || !Object.hasOwn(output, "state") || Object.keys(output).some(key => key !== "state" && key !== "events") || !deepSame(output.events ?? [], step.events ?? [])) return false;
          const next = machine.state.parse(output.state);
          if (!next.success || !deepSame(next.value, outcome.result.state)) return false;
          return (!deepSame(next.value, before) || quickRefusal === undefined ? null : quickRefusal(before, placeOf(command))) === (step.refused ?? null);
        } },
        ...[...one.invariants, ...one.reaches].map(item => law(item.name, item.holds, before)),
        ...one.transitions.map(item => law(item.name, item.holds, { before, after }, ofMove)),
        ...(one.events ?? []).map(item => law(item.name, item.holds, { before, command, after, events }, ofStep)),
        ...one.terminal === undefined ? [] : [law("terminal", one.terminal, before)],
        ...tag === undefined || !Object.hasOwn(one.requires, tag) ? [] : [law(`the precondition of ${tag}`, (one.requires as Any)[tag], both, ofUpdate)],
      ];
    };
    const ours = answers(read);
    answers(specification).forEach(({ what, scope, run }, place) => {
      const mineAsked = ours[place]!, { counted } = mineAsked;
      let seen = compared.get(what);
      if (seen === undefined) compared.set(what, seen = new Set());
      const key = shown(scope);
      if (seen.has(key) || seen.size >= ASKED && counted.steps > (what === "update" ? 5 : 1) * SPENT) return;
      seen.add(key);
      const ran = (one: () => unknown): { answer?: unknown; error?: unknown } => { try { return { answer: one() }; } catch (error) { return { error }; } };
      const theirs = ran(run);
      if (theirs.error === undefined ? mineAsked.quick!(theirs.answer) : excused(what, [scope])) return;
      const mine = ran(mineAsked.run);
      counted.steps += GENERAL;
      if (theirs.error !== undefined && mine.error !== undefined) return;
      if (theirs.error === undefined && mine.error === undefined && deepSame(mine.answer, theirs.answer)) return;
      // Nothing is claimed of where an assumption fails, and a model that stops at a sum it cannot work out exactly answers nothing wrong.
      // An update that emits commands is asked again for each of them.
      const asked = what !== "update" ? [scope] : [scope, ...[mine, theirs].flatMap(({ answer = [] }) => (answer as readonly { result?: { steps: readonly { before: unknown; command: unknown }[] } }[])
        .flatMap(({ result }) => (result?.steps ?? []).map(step => ({ state: step.before, command: step.command }))))];
      if (excused(what, asked)) return;
      if (inexact(mine.error)) return;
      if (/evaluation step budget/.test(String((mine.error as Error | undefined)?.message))) throw new Unread(`${what} of ${machine.name} walks lists in more steps than a run of the terms may take`);
      throw new SpecificationError(`terms read ${what} of ${machine.name} as something else than its function answers, from ${shown(before)} by ${shown(command)}${theirs.error === undefined ? "" : `, where it throws (${(theirs.error as Error).message})`}${mine.error === undefined ? "" : `, where the reading throws (${(mine.error as Error).message})`}: this is a mistake of the reader`);
    });
  }
}
function roomy<Read extends object>(read: Read): Read {
  const { machine, requires, invariants, transitions, reaches, events = [], terminal } = read as Any;
  for (const template of [machine.update, machine.recording, machine.refusals, terminal, ...Object.values(requires), ...[...invariants, ...transitions, ...events, ...reaches].map(({ holds }) => holds)]) allowSteps(template, ROOM);
  return read;
}
function lifted<State, Command, Event>(specification: MachineSpecification<State, Command, Event>, updating: Reader): Lifted<State, Command, Event> {
  registerAt();
  const laws = (specification as Any)[WRITTEN], machine = specification.machine as Any, functions = machine[WRITTEN];
  if (laws === undefined || functions === undefined) throw new SpecificationError("terms takes a specification written with @toiroakr/chisel/plain");
  const readers: [string, Reader][] = [["update", updating]], kinds = [machine.state, machine.command].flatMap(schema => [...partsOf(schema)]).filter(schema => schema.kind === "object" || schema.kind === "variants");
  updating.kinds = kinds;
  const sourced = (what: string, fn: unknown, by: Reader) => by.closureOf(fn) ?? (() => { throw new Unread(`The source of ${what} is not in sight: write it as a function (\`${what.split(" ").at(-1)}: state => …\`, not as a method \`${what.split(" ").at(-1)}(state) { … }\`), in a file the plugin of @toiroakr/chisel/source reads`); })();
  const answering = (by: Reader, fn: unknown, args: readonly unknown[], facts?: Facts): unknown => { const answer = attempt(() => by.call(fn, args, facts)); return answer === THROWN ? by.refuse("a function that answers nothing but an error") : answer; };
  const update = answering(updating, sourced("update", functions.update, updating), [updating.place(termOf("state"), machine.state), updating.place(termOf("command"), machine.command)]);
  const read = writtenMachine(machine.name, { state: machine.state, command: machine.command, ...machine.event === undefined ? {} : { event: machine.event }, initialFrom: { schema: machine.state }, update: () => updating.whole(() => updating.emit(update)) } as Any) as Any;
  const { initialFrom: _starts, ...body } = read;
  const model = { ...body, initial: machine.initial, ...machine.initialFrom === undefined ? {} : { initialFrom: machine.initialFrom }, ...machine.description === undefined ? {} : { description: machine.description } };
  const law = (name: string, fn: unknown, tag?: string) => (...given: Any[]) => {
    const reader = new Reader();
    reader.kinds = kinds;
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
  const asTerms = roomy(specifyMachine(model, {
    ...rest,
    invariants: Object.entries(invariants).map(([name, fn]) => invariant(name, law(name, fn) as Any)),
    transitions: Object.entries(transitions).map(([name, fn]) => transition(name, law(name, fn) as Any)),
    events: Object.fromEntries(Object.entries(events).map(([name, fn]) => [name, ofStep(name, fn)])),
    reaches: Object.entries(reaches).map(([name, fn]) => reach(name, law(name, fn) as Any)),
    requires: Object.fromEntries(Object.entries(requires).map(([tag, fn]) => [tag, law(`the precondition of ${tag}`, fn, tag)])),
    ...terminal === undefined ? {} : { terminal: law("terminal", terminal) },
  } as Any) as MachineSpecification<State, Command, Event>);
  const assumes = readers.flatMap(([name, reader]) => [...reader.assumed.values()].map(rule => ({ in: name, ...reader.assumption(rule) })));
  for (const { holds } of assumes) allowSteps(holds, ROOM);
  return { specification: asTerms, assumes };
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
  const assumed = new Set(original.assumes.map(one => `${one.in}: ${one.condition}`));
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
      yield { description, specification: { ...changed.specification, reaches: specification.reaches }, assumes: changed.assumes.filter(one => !assumed.has(`${one.in}: ${one.condition}`)) };
    }
  }
}
