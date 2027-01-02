// Reads a machine written with values (`plain.ts`) as one written with terms: the source of each function is run on a state that stands for any state, both sides of a choice
// that turns on it are taken, and what comes out is the expression the analyses read. The value of every other name is the one the program holds, so constants, helpers and lists are what they are.
// What it does not read it refuses, saying where; it never guesses.
import { parseSync } from "vite";
import { deepEqual as deepSame, withoutUndefined } from "./equal.js";
import { takesUnit, temporalKindOf } from "./temporal.js";
import { integralBounds } from "./domain.js";
import { rootTerm as termOf } from "./rule.js";
import { SpecificationError } from "./behavior.js";
import { decimalConstructor, isRational, Rational } from "./exact.js";
import type { Rounding } from "./exact.js";
import { registerAt } from "./at-term.js";
import { effect as writtenEffect, machine as writtenMachine, runMachineOutcomes } from "./machine.js";
import type { Machine } from "./machine.js";
import { reach, specifyMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { append, arithmetic, bind, choose, concat, fold, map as mapped, minus as earlier, plus as later, between as unitsBetween, round } from "./model.js";
import { builtin, isBuiltin, PLACE, runBuiltin } from "./builtin.js";
import { LIBRARY } from "./lift-library.js";
import type { Library } from "./lift-library.js";
import type { Expression } from "./model.js";
import { identityKey } from "./feasibility.js";
import { same as sameValues } from "./plain.js";
import { compare, conditionOf, describeRule, holds, isDecimal, isTerm, pathsRead, rebaseRule, termData } from "./rule.js";
import type { Rule, Term } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { array, boolean, date, datetime, decimal, enumOf, instant, int, int64, jsDate, literal, number, object, object as object_, rational as rationals, rawString, record, string, time, variants } from "./schema.js";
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
// `total`: it is worked out whatever the state is, so it may be worked out ahead of the place that reads it.
class Computed { total = false; get expression(): unknown { return this.write(); } constructor(private readonly write: () => unknown, readonly schema: Any, readonly term?: Any, readonly range?: Range, readonly sums: readonly Rule[] = []) {} }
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
interface Where { readonly file: string; readonly line: number; readonly text: string; readonly root?: Ast }
class Closure { constructor(readonly node: Ast, readonly env: Env, readonly where: Where) {} }
// A variable given more than one value: what it holds is kept in the store, which each side of a choice changes for itself.
class Cell {}
type Store = ReadonlyMap<Cell, unknown>;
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
// Where the functions of the library are said to stand: what is refused in one is refused of the call of it.
const WRITTEN_OUT = "@library";
const libraries = new Map<Library, Ast>();
// Methods that answer a list of their own, and those that change the one they are called on.
const ANEW = new Set(["map", "filter", "slice", "concat", "flatMap", "flat", "toSorted", "toReversed", "toSpliced", "with", "keys", "values", "entries", "fromEntries", "split"]);
const IN_PLACE = new Set(["push", "unshift", "pop", "shift", "splice", "sort", "reverse", "fill"]);
// And those of a Set or a Map.
// The filling of a list of its own, by a name no list has.
// What answers an iterator of a list, a Set or a Map, and what may stand around the call and is not there when it runs.
const ITERATORS = new Set(["keys", "values", "entries"]);
const AROUND = new Set(["ParenthesizedExpression", "TSAsExpression", "TSNonNullExpression", "TSSatisfiesExpression", "TSInstantiationExpression"]);
const PLACES = "toFixed of anything but a number of places from 0 to 100 written out";
const FILLED = "#filled";
const KEPT = new Set(["add", "set", "delete", "clear"]);
// The texts an enum names are few, so what is asked of one is asked of each of them.
const NAMED = 32;
const insides = new WeakMap<Rule, readonly string[]>();
const insideOf = (rule: Rule): readonly string[] => { let roots = insides.get(rule); if (roots === undefined) insides.set(rule, roots = [...new Set(pathsRead(rule).map(path => path[0]!))].filter(root => INSIDE.test(root))); return roots; };
// A text no expression writes, refused only where the model answers it: the message of an error the model never throws is none.
// `there`: what kind of thing it is where it is no text, which is all a condition asks of it.
class Unwritten { constructor(readonly refusal: Unread, readonly there: "object" | "number" | undefined = undefined) {} }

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
const ruleOf = (value: unknown): Rule => value instanceof Bool ? value.rule : value === true ? and() : or();
const ruleIf = (rule: Rule, yes: boolean | Bool, no: boolean | Bool): boolean | Bool => {
  if (typeof yes === "boolean" && typeof no === "boolean") return yes === no ? yes : new Bool(yes ? rule : not(rule));
  if (yes === true) return new Bool(or(rule, (no as Bool).rule));
  if (yes === false) return new Bool(and(not(rule), (no as Bool).rule));
  if (no === true) return new Bool(or(not(rule), yes.rule));
  if (no === false) return new Bool(and(rule, yes.rule));
  return new Bool(or(and(rule, yes.rule), and(not(rule), no.rule)));
};
const alike = (a: unknown, b: unknown): boolean => Object.is(a, b) || (a instanceof Place && b instanceof Place && placeKey(a.term) === placeKey(b.term) && (a.schema === b.schema || boundKey(a.schema) === boundKey(b.schema))) || (a instanceof Bool && b instanceof Bool && keyOf(a.rule) === keyOf(b.rule));
const rational = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? value.schema.kind === "rational" : isRational(value);
const symbolic = (value: unknown): boolean => value instanceof Place || value instanceof Bool || value instanceof Computed || value instanceof Choice || value instanceof Performed || value instanceof Unwritten || value instanceof Numerator || value instanceof Characters;
// A Set or a Map made in the source: an object holding its elements in the order they were put in (`lift-library.ts`).
const SET = "#set", MAP = "#map";
// The names of those and of the places of a tuple: what a source or a state holds under one of them would be taken for what is made here.
const RESERVED = /^#(?:set|map|place\d+)$/;
const reserved = (value: unknown): boolean => typeof value === "object" && value !== null && Object.keys(value).some(key => RESERVED.test(key));
const collectionOf = (value: unknown): typeof SET | typeof MAP | undefined => {
  const held = value instanceof Place ? value.schema.shape as object | undefined : typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype ? value : undefined;
  return held === undefined ? undefined : Object.hasOwn(held, SET) ? SET : Object.hasOwn(held, MAP) ? MAP : undefined;
};
// Whether a value holds a symbol somewhere: one that does not is handed to a function of the program as it is.
const holdsSymbol = (value: unknown): boolean => symbolic(value) || collectionOf(value) !== undefined || isTuple(value) || value instanceof Closure || (Array.isArray(value) ? value.some(holdsSymbol)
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
const PRIMITIVES = new Set(["integer", "number", "int64", "string", "rawString", "enum", "literal", "boolean"]);
const byIdentity = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? !PRIMITIVES.has(value.schema.kind) : typeof value === "object" && value !== null && !symbolic(value);
const TYPES: Readonly<Record<string, string>> = { integer: "number", number: "number", int64: "bigint", string: "string", rawString: "string", enum: "string", decimal: "decimal", rational: "rational", boolean: "boolean" };
const typeOf = (value: unknown): string => value instanceof Bool ? "boolean" : value instanceof Place || value instanceof Computed ? value.schema.kind === "literal" ? typeof value.schema.value : TYPES[value.schema.kind] ?? "object" : isDecimal(value) ? "decimal" : isRational(value) ? "rational" : typeof value;
// A text nothing put before or after it changes when it is brought to NFC.
const ascii = (text: string): boolean => /^[\x00-\x7f]*$/.test(text); // eslint-disable-line no-control-regex
const plainText = (value: unknown): boolean => typeof value === "string" ? ascii(value) : value instanceof Place ? value.schema.kind === "enum" && value.schema.values.every(ascii) : value instanceof Computed && !value.schema.composed && !value.schema.normal;
const textual = (value: unknown): boolean => !(value instanceof Unwritten) && typeOf(value) === "string";
// A text that need not be in NFC: JavaScript compares it as it is, where a rule compares what it reads in NFC.
const rawText = (value: unknown): boolean => typeof value === "string" ? value !== value.normalize("NFC") : value instanceof Place ? value.schema.kind === "rawString" : value instanceof Computed && value.schema.composed === true;
// What is in NFC and may be in it no longer beside another text.
const NORMAL = { kind: "string", normal: true } as const, RAW = { kind: "string", composed: true } as const, ASCII = { kind: "string" } as const;
const whole = (value: unknown): boolean => Number.isInteger(value) || (value instanceof Place || value instanceof Computed) && value.schema.kind === "integer";
const recordLike = (value: unknown): value is Place | Computed => (value instanceof Place || value instanceof Computed) && value.schema.kind === "record";
const TEMPORAL = new Set(["instant", "date", "time", "datetime"]);
const kindIn = (value: unknown): string | undefined => value instanceof Place || value instanceof Computed ? value.schema.kind as string : temporalKindOf(value) ?? (isDecimal(value) ? "decimal" : undefined);
// What is held in the state as its schema parsed it, which holds no nought with a sign.
const parsedPlace = (value: unknown): boolean => value instanceof Place && !INSIDE.test(String((termData(value.term) as Any).path?.[0] ?? "#let0"));
// A list of a fixed length whose elements are of no one kind, as an element of a list a model holds: an object with a field for each place, which no source can name.
const isTuple = (value: unknown): boolean => value instanceof Place || value instanceof Computed ? value.schema.kind === "object" && Object.hasOwn(value.schema.shape as object, `${PLACE}0`) : plainObject(value) && Object.hasOwn(value, `${PLACE}0`);
const placedEach = (items: readonly unknown[]): Record<string, unknown> => Object.fromEntries(items.map((one, index) => [`${PLACE}${index}`, one]));
// The characters of a text, of which only how many there are is read.
class Characters { constructor(readonly of: Place) {} }
const maybeUndefined = (value: unknown): boolean => value === undefined || (value instanceof Choice && [value.yes, value.no].some(maybeUndefined));
// An object written out that holds a choice whether a field is there is read as the sides of that choice.
// Methods that change what they are called on: run once for both sides of a choice, they would answer for neither.
const CLASSES: Readonly<Record<string, string>> = { instant: "Instant", date: "PlainDate", time: "PlainTime", datetime: "PlainDateTime" };
const CHANGING = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear", "assign", "defineProperty", "defineProperties", "setPrototypeOf", "next"]);

// The turns read of a loop whose end turns on a number of the state.
const UNROLLED = 64;
const REMOVED = (fields: Record<string, unknown>, key: string): Record<string, unknown> => Object.fromEntries(Object.entries(fields).filter(([name]) => name !== key));
// The facts of the first that the second knows too.
const sharedBetween = (facts: Facts | undefined, other: Facts | undefined): Facts | undefined => {
  if (facts === undefined || facts === other) return facts;
  const next = sharedBetween(facts.next, other);
  return decide(facts.rule, other) !== facts.holds ? next : next === facts.next ? facts : { key: facts.key, holds: facts.holds, rule: facts.rule, ...next === undefined ? {} : { next } };
};
const madeAt = (name: string): number => Number(name.slice(4));
// The rules of the facts that are not known in `scope`.
const rulesOf = (facts: Facts | undefined, scope: Facts | undefined | string): readonly Rule[] => { const rules: Rule[] = []; for (let fact = facts; fact !== undefined && fact !== scope; fact = fact.next) rules.unshift(fact.holds ? fact.rule : not(fact.rule)); return rules; };
const COUNTED_TEXT = int(), FOUND_TEXT = int();
const PARTS: Readonly<Record<string, readonly string[]>> = {
  date: ["year", "month", "day", "dayOfWeek", "dayOfYear", "daysInMonth", "daysInYear"], time: ["hour", "minute", "second", "millisecond"],
  datetime: ["year", "month", "day", "dayOfWeek", "dayOfYear", "hour", "minute", "second", "millisecond"], instant: ["epochMilliseconds"],
};
const BARE: Readonly<Record<string, () => Any>> = { date, time, datetime, instant };
const DECIMALS: Readonly<Record<string, string>> = { add: "plus", sub: "minus", mul: "times", cmp: "comparedTo", eq: "equals", lt: "lessThan", lte: "lessThanOrEqualTo", gt: "greaterThan", gte: "greaterThanOrEqualTo", neg: "negated", abs: "absoluteValue", toDP: "toDecimalPlaces", isNeg: "isNegative", isPos: "isPositive", isInt: "isInteger" };
// By the number decimal.js gives each.
const ROUNDINGS: readonly (Rounding | undefined)[] = ["up", "down", "ceiling", "floor", "half-up", "half-down", "half-even"];
// A list of the state spread into a call, which only the largest or the smallest of it is asked of.
// Whether `structuredClone` answers the value as it is: a Decimal, a Temporal value and a Rational lose what they are.
const CLONED = new Set([...PRIMITIVES, "object", "variants", "array", "record", "optional", "jsDate"]);
const cloned = (value: unknown): boolean => value instanceof Choice ? cloned(value.yes) && cloned(value.no) : value instanceof Place || value instanceof Computed ? [...partsOf(value.schema)].every(part => CLONED.has(part.kind) || part === NEVER)
  : value instanceof Bool || typeof value !== "object" || value === null || (Array.isArray(value) ? value.every(cloned) : !(value instanceof Closure) && Object.getPrototypeOf(value) === Object.prototype && Object.values(value).every(cloned));
class Spread { constructor(readonly list: unknown) {} }
class Reader {
  // What the source would have thrown for: the model read here holds where these do.
  assumed = new Map<string, Rule>();
  at: Ast; where: Where = { file: "", line: 1, text: "" };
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
    if ((rule.kind === "and" || rule.kind === "or") && rule.rules.length === 0) return rule.kind === "and";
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
    if (value instanceof Computed && value.total) facts = undefined;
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
    const pack = (value: unknown, store: Store, threw: unknown): unknown => !boxed ? value : lone() ? store.get(cells[0]!) : Object.fromEntries([["value", value], ...cells.map((cell, index) => [`of${index}`, store.get(cell)]), ["threw", flagged ? threw : undefined]].filter(([, held]) => held !== undefined));
    const opened = (from: unknown): Store => cells.reduce<Store>((store, cell, index) => new Map(store).set(cell, lone() ? from : this.read(from, `of${index}`, facts)), base);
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
  private tupled(item: unknown, facts: Facts | undefined): unknown {
    return this.over(item, facts, (item, known) => {
      if (!Array.isArray(item) || item.length === 0) return item;
      const held = item.map(one => this.tupled(one, known)), refuse = (what: string) => this.refuse(what);
      if (held.some(maybeUndefined)) return item;
      try { listOf(held.map(one => schemaOf(one, refuse)).reduce((a, b) => joined(a, b, refuse), NEVER), refuse); return held; } catch (error) { if (!(error instanceof Unread)) throw error; }
      return placedEach(held);
    });
  }
  // Such a list as one written out again, which everything but a list that holds it reads.
  private untupled(value: unknown, facts: Facts | undefined): unknown {
    if (!isTuple(value)) return value;
    if (!(value instanceof Place || value instanceof Computed)) return Object.values(value as object);
    const place = this.placed(value, facts);
    return Object.entries(place.schema.shape as object).map(([key, schema]) => this.field(place, key, schema, facts));
  }
  private appended(list: unknown, item: unknown, facts: Facts | undefined): unknown {
    if (Array.isArray(list)) return [...list, item];
    item = this.tupled(item, facts);
    // What the facts settle is not written as a choice, so an item an error above leaves no other way for is there.
    item = this.over(item, facts, one => one);
    const held = (list as Place).schema, refuse = (what: string) => this.refuse(what);
    // Asked only where the list is walked or compared: one that is only kept is held to the schema it is kept under.
    let element: Any;
    return new Computed(this.written(() => append(this.emit(list, facts) as Any, this.emit(item, facts) as Any)), { kind: "array", get element() { return element ??= listOf(joined(tight(held.element), schemaOf(item, refuse), refuse), refuse).element; } });
  }
  // What a spread, a loop, a Set or Array.from takes one after another; of what is none of these nothing is taken.
  private iterated(value: unknown, facts: Facts | undefined): unknown {
    return this.over(this.elementsOf(this.gathered(value, facts), facts), facts, (value, facts) => {
      if (Array.isArray(value) || this.listLike(value)) return value;
      if (isTuple(value)) return this.untupled(value, facts);
      if (typeof value === "string" || value instanceof Set || value instanceof Map) return [...value];
      if (textual(value)) {
        if (value instanceof Place && value.schema.kind === "enum") return value.schema.values.length <= NAMED ? this.eachOf(value, facts, one => [...one]) : this.refuse("the characters of a text");
        return rawText(value) ? this.refuse("the characters of a text that need not be in NFC") : new Characters(this.placed(value, facts));
      }
      if (value === undefined || value === null || isBoolean(value) || ["number", "bigint"].includes(typeOf(value)) || value instanceof Place && OBJECTS.has(value.schema.kind) || plainObject(value) && Object.getPrototypeOf(value) === Object.prototype) return this.thrown();
      return this.refuse("something else than a list taken apart as one");
    });
  }
  // `[...a, ...b]`.
  private spread(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(this.iterated(b, facts), facts, (b, known) => b instanceof Characters ? Array.isArray(a) && a.length === 0 ? b : this.refuse("the characters of a text put into a list with others") : this.together(a, b, known));
  }
  // `a.concat(b)`, which puts anything but a list into it as it is.
  private together(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      a = this.untupled(a, facts);
      b = this.untupled(b, facts);
      if (Array.isArray(a) && Array.isArray(b)) return [...a, ...b];
      if (!Array.isArray(a) && !this.listLike(a) || b instanceof Closure || b instanceof Unwritten || b instanceof Characters) return this.refuse("something else than a list put into one");
      if (!Array.isArray(b) && !this.listLike(b)) return this.appended(a, b, facts);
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
    const ask = (...given: unknown[]) => (known: Facts | undefined) => this.call(callback, rest || params.length > given.length ? [...given, list] : given, known);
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
        if (args.length < 2) return this.refuse("reduce without what it begins from");
        return walk(args[1], (carried, one, index, known) => ask(carried, one, index)(known));
      }
      default: return this.refuse(`${name} of a list the state holds`);
    }
  }
  standing(key: string): { file: string; line: number; code: string } { return this.places.get(key)!; }

  // Where the source calls a method written out in the library, while that is read.
  private calling: { readonly at: Ast; readonly where: Where } | undefined;
  private get here(): { readonly at: Ast; readonly where: Where } { return this.where.file === WRITTEN_OUT && this.calling !== undefined ? this.calling : this; }
  refuse(what: string): never { throw this.refusal(what); }
  private refusal(what: string): Unread {
    return new Unread(`${this.standingAt()}: ${what}${this.here.at === undefined ? "" : ` (${this.snippet()})`}`);
  }
  private snippet(): string { const { at, where } = this.here; return where.text.slice(at.start - 1, at.end - 1).split("\n")[0]!.slice(0, 80); }
  private standingAt(): string {
    const { at, where } = this.here;
    return `${where.file}:${where.line + where.text.slice(0, Math.max(0, (at?.start ?? 1) - 1)).split("\n").length - 1}`;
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
  private chosen(rule: Rule, a: unknown, b: unknown): unknown { return alike(a, b) ? a : isBoolean(a) && isBoolean(b) ? ruleIf(rule, a, b) : new Choice(rule, a, b); }
  truth(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, (value, facts) => {
      if (value instanceof Bool) return value;
      if (value instanceof Place || value instanceof Computed) {
        const { kind } = value.schema;
        if (NUMBERS.has(kind)) return this.asBool(this.compared("!=", value, 0, facts));
        if (kind === "string" || kind === "rawString") return this.asBool(this.compared("!=", value, "", facts));
        if (kind === "enum") return value.schema.values.includes("") ? this.asBool(this.compared("!=", value, "", facts)) : true;
        if (kind === "literal") return Boolean(value.schema.value);
        if (OBJECTS.has(kind)) return true;
        if (["rational", "decimal", "instant", "date", "time", "datetime", "jsDate"].includes(kind)) return true;
        return this.refuse(`whether a ${kind} counts as true`);
      }
      if (value instanceof Unwritten) { if (value.there === "object") return true; throw value.refusal; }
      if (value instanceof Numerator) return this.refuse("whether a numerator counts as true");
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
  private readonly lengths = new WeakMap<object, unknown>();
  private compared(operator: Any, a: unknown, b: unknown, facts: Facts | undefined): Rule {
    if (!holdsSymbol(a) && !holdsSymbol(b)) return holds(compare(operator, a as Any, b as Any), undefined) ? and() : or();
    const text = a instanceof Computed ? this.lengths.get(a) : undefined;
    // Whether a text has a character is whether it is the empty one, which every backend reads.
    if (text !== undefined && (b === 0 || b === 1)) {
      const some = b === 0 ? ({ ">": true, "!=": true, "==": false, "<=": false } as Any)[operator] : ({ ">=": true, "<": false } as Any)[operator];
      if (some !== undefined) return this.compared(some ? "!=" : "==", text, "", facts);
    }
    if (textual(a) && textual(b) && (!["==", "!="].includes(operator) || rawText(a) || rawText(b))) {
      if (operator === ">" || operator === ">=") return this.compared(operator === ">" ? "<" : "<=", b, a, facts);
      const rule = ruleOf(this.applied(operator === "<" ? "text <" : operator === "<=" ? "text <=" : "text ===", [a, b], boolean(), facts));
      return operator === "!=" ? not(rule) : rule;
    }
    // A difference of two whole numbers is rounded to one of its own sign, and to nought only where it is nought.
    for (const side of [a, b]) if (side instanceof Computed && !(this.differences.has(side) && (side === a ? b : a) === 0)) for (const rounded of side.sums) if (decide(rounded, facts) !== false) this.assumes(facts, rounded);
    const left = this.operand(a, facts), right = this.operand(b, facts);
    if (!isTerm(left)) return compare(({ "<": ">", "<=": ">=", ">": "<", ">=": "<=" } as Any)[operator] ?? operator, right, left);
    return compare(operator, left, right);
  }

  private asBool(rule: Any): boolean | Bool { return rule.kind === "and" && rule.rules.length === 0 ? true : rule.kind === "or" && rule.rules.length === 0 ? false : new Bool(rule); }
  lawOf(answer: Bool): unknown { const law = this.whole(() => this.writtenRule(answer.rule)); return typeof law === "boolean" ? law ? and() : or() : law; }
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
      if (isTuple(object) && !String(key).startsWith(PLACE)) return this.read(this.untupled(object, facts), key, facts);
      if (object instanceof Characters) return key === "length" ? this.length(object.of) : this.refuse("the characters of a text, of which only how many there are is read");
      // An object reads a number as the text of it.
      if (this.numeral(key) !== undefined || whole(key) && symbolic(key) && this.objectLike(object)) return this.spelled(key, facts, (key, known) => this.read(object, key, known));
      if (object instanceof Computed && !textual(object) && (this.listLike(object) || ["object", "variants", "record", ...TEMPORAL].includes((object as Computed).schema.kind))) return this.read(this.placed(object as Computed, facts), key, facts);
      if (object instanceof Computed && textual(object) || typeof object === "string" && symbolic(key)) return this.ofText(object, key, [], facts, true);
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
        if (textual(object)) return this.ofText(object, key, [], facts, true);
        if (schema.kind === "record") return this.entry(object, key, facts);
        if (collectionOf(object) !== undefined) return this.ofCollection(object, String(key), undefined, facts);
        if (TEMPORAL.has(schema.kind) && typeof key === "string") return PARTS[schema.kind]!.includes(key) ? this.applied("property", [object, key], int(), facts) : this.refuse(`${key} of a ${schema.kind}`);
        // An enum names one of a few fields, so the reading is a choice among them.
        if (key instanceof Place && key.schema.kind === "enum" && schema.kind === "object" && !key.schema.values.some((name: string) => INHERITED.includes(name)))
          return key.schema.values.slice(0, -1).reduceRight((rest: (known: Facts | undefined) => unknown, name: string) => (known: Facts | undefined) => this.either(this.compared("==", key, name, known), known, inside => this.read(object, name, inside), rest), (known: Facts | undefined) => this.read(object, key.schema.values.at(-1), known))(facts);
        if (textual(key) && typeof key !== "string" && schema.kind === "object") {
          this.uninherited(key, facts);
          return Object.keys(schema.shape).reduceRight<(known: Facts | undefined) => unknown>((rest, name) => known => this.branch(this.strictly(key, name, known), known, inside => this.read(object, name, inside), rest), () => undefined)(facts);
        }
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
      if (symbolic(object) || object instanceof Closure) return this.refuse(`a field of what is computed`);
      if (collectionOf(object) !== undefined) return this.ofCollection(object, String(key), undefined, facts);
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

  // What an update answers, written out as the machine reads it: a refusal or a state that a loop answered is held by what the loop carried.
  stepOf(answer: unknown): unknown {
    return this.over(answer, undefined, (answer, facts) => {
      const held = answer instanceof Computed && answer.schema.kind === "object" ? this.placed(answer, facts) : answer;
      if (!(held instanceof Place) || held.schema.kind !== "object") return answer;
      const shape = held.schema.shape as Record<string, Any>, there = (key: string) => this.place(held.term[key], shape[key]);
      const whether = (key: string, facts: Facts | undefined, yes: (known: Facts | undefined) => unknown, no: (known: Facts | undefined) => unknown): unknown => !Object.hasOwn(shape, key) ? no(facts) : !wrapped(shape[key]) ? yes(facts) : this.either(conditionOf({ kind: "relation", relation: "hasKey", subject: held.term, other: key } as Rule), facts, yes, no);
      if (Object.hasOwn(shape, "effects")) return answer;
      const beside = (keys: readonly string[], made: Record<string, unknown>, facts: Facts | undefined): unknown => keys.length === 0 ? made : whether(keys[0]!, facts, known => beside(keys.slice(1), { ...made, [keys[0]!]: there(keys[0]!) }, known), known => beside(keys.slice(1), made, known));
      const moved = (facts: Facts | undefined) => Object.hasOwn(shape, "state") ? beside(["commands", "events"], { state: there("state") }, facts) : this.refuse("an update that answers neither a state nor a refusal");
      return Object.keys(shape).some(key => !["refused", "state", "commands", "events"].includes(key)) ? answer : Object.hasOwn(shape, "refused") && !wrapped(shape.refused) ? { refused: there("refused") } : whether("refused", facts, () => ({ refused: there("refused") }), moved);
    });
  }
  // The fields of an object, each with what it holds; a field that may be left out holds a choice with undefined.
  // `told`: whether the caller tells a field written as undefined from one left out, which a list worked out does not.
  private entriesOf(object: unknown, facts: Facts | undefined, told = true): [string, unknown][] {
    if (object === undefined || object === null) return [];
    if (isTuple(object)) return this.refuse("the fields of a list of unlike values");
    if (object instanceof Place) {
      const found = this.shapeOf(object, facts) ?? this.refuse(`the fields of a ${object.schema.kind} whose case is not settled`);
      return [...found.tag === undefined ? [] : [[object.schema.discriminant, found.tag] as [string, unknown]], ...Object.keys(found.shape).filter(key => key !== object.schema.discriminant).map((key): [string, unknown] => {
        const held = this.read(object, key, facts);
        return told && MADE.has(found.shape[key]) && maybeUndefined(held) ? this.refuse(`whether ${key}, which may be undefined, is there`) : [key, held];
      })];
    }
    if (symbolic(object)) return this.refuse("the fields of what is computed");
    if (collectionOf(object) !== undefined) return this.refuse("the fields of a Set or a Map");
    return Object.entries(object as object);
  }
  private inOrder(object: unknown): void { if (object instanceof Place ? MIXED.has(object.schema) : UNORDERED.has(object as object)) this.refuse("the fields of an object whose order turns on the state"); }

  same(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (!holdsSymbol(a) && !holdsSymbol(b)) return sameValues(a, b);
      if (a === undefined || b === undefined || a === null || b === null) return a === b;
      if (isBoolean(a) || isBoolean(b)) return isBoolean(a) && isBoolean(b) ? this.sameBooleans(a, b) : false;
      // A rule reads a Decimal and a number, or a text of digits, as one number; values of two types are never the same.
      if (typeOf(a) !== typeOf(b)) return false;
      if (a instanceof Unwritten || b instanceof Unwritten) throw (a instanceof Unwritten ? a : b as Unwritten).refusal;
      if (collectionOf(a) !== undefined || collectionOf(b) !== undefined) return this.refuse("a Set or a Map compared with something");
      if (textual(a) && (rawText(a) || rawText(b))) return this.asBool(this.compared("==", a, b, facts));
      if (a instanceof Place && b instanceof Place) return new Bool(compare("==", a.term, b.term));
      if (recordLike(a) || recordLike(b)) {
        const [one, other] = recordLike(a) ? [a, b] : [b as Place, a];
        if (recordLike(other)) return new Bool(compare("==", this.placed(one, facts).term, this.placed(other, facts).term));
        if (!plainObject(other) || Object.getPrototypeOf(other) !== Object.prototype) return this.refuse("a record compared with something else than an object written out");
        return new Bool(compare("==", this.placed(one, facts).term, holdsSymbol(other) ? this.placed(this.asRecord(other, facts), facts).term : withoutUndefined(other)));
      }
      if (isTuple(a) && isTuple(b)) return this.same(this.untupled(a, facts), this.untupled(b, facts), facts);
      const list = (value: unknown) => Array.isArray(value) || this.listLike(value);
      if (isTuple(a) || isTuple(b)) {
        const [places, other] = isTuple(a) ? [this.untupled(a, facts) as unknown[], b] : [this.untupled(b, facts) as unknown[], a];
        if (Array.isArray(other)) return this.same(places, other, facts);
        return list(other) && this.every([known => this.strictly(this.read(other, "length", known), places.length, known), ...places.map((one, index) => (known: Facts | undefined) => this.same(one, this.read(other, index, known), known))], facts);
      }
      if (list(a) || list(b)) return Array.isArray(a) && Array.isArray(b)
        ? a.length === b.length && this.every(a.map((item, index) => (known: Facts | undefined) => this.same(item, (b as unknown[])[index], known)), facts)
        : [a, b].every(one => Array.isArray(one) || this.listLike(one)) ? new Bool(compare("==", this.placed(a, facts).term, this.placed(b, facts).term)) : false;
      if (this.objectLike(a) && this.objectLike(b)) return this.cased(a, facts, (a, facts) => this.cased(b, facts, (b, facts) => {
        const [left, right] = [new Map(this.entriesOf(a, facts, false)), new Map(this.entriesOf(b, facts, false))];
        return this.every([...new Set([...left.keys(), ...right.keys()])].map(key => known => this.same(left.get(key), right.get(key), known)), facts);
      }));
      return this.asBool(this.compared("==", a, b, facts));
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
      if ((a instanceof Unwritten || b instanceof Unwritten) && ![a, b].some(one => one === undefined || one === null)) throw (a instanceof Unwritten ? a : b as Unwritten).refusal;
      if (a instanceof Numerator || b instanceof Numerator) return a instanceof Numerator && b === 0n ? this.asBool(this.compared("==", a.of, new Rational(0n), facts)) : this.refuse("a numerator compared with anything but 0n");
      if (!holdsSymbol(a) && !holdsSymbol(b)) return a === b;
      if (byIdentity(a) || byIdentity(b)) {
        // An object is no text, no number and no boolean.
        if (a === undefined || b === undefined || a === null || b === null || byIdentity(a) !== byIdentity(b)) return false;
        return this.refuse("=== compares two objects by identity; write same(a, b)");
      }
      return this.same(a, b, facts);
    }));
  }
  private binary(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    if (operator === "===" || operator === "!==") return this.over(this.strictly(a, b, facts), facts, equal => operator === "===" ? equal : equal instanceof Bool ? new Bool(not(equal.rule)) : !equal);
    if ((operator === "==" || operator === "!=") && b === null) return this.over(a, facts, value => (value === undefined || value === null) === (operator === "=="));
    if (operator === "in") return this.over(a, facts, (key, facts) => this.keyed(b, key, facts, true));
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (a instanceof Unwritten || b instanceof Unwritten) { const unwritten = (a instanceof Unwritten ? a : b) as Unwritten; if (operator !== "+" || unwritten.there !== undefined) throw unwritten.refusal; return unwritten; }
      if (a instanceof Numerator || b instanceof Numerator) {
        if (!(a instanceof Numerator) || b !== 0n || !["<", "<=", ">", ">="].includes(operator)) return this.refuse("a numerator compared with anything but 0n");
        return this.asBool(this.compared(operator, a.of, new Rational(0n), facts));
      }
      if (!holdsSymbol(a) && !holdsSymbol(b)) return native(() => calculate(operator, a as Any, b as Any));
      const number = (value: unknown) => typeof value === "number" || ((value instanceof Place || value instanceof Computed) && NUMBERS.has(value.schema.kind));
      if (operator === "+" && [a, b].some(textual)) {
        // What `+` makes of a Temporal value is an error, where a template writes it.
        if ([a, b].some(one => TEMPORAL.has(kindIn(one) ?? ""))) return this.refuse("a Temporal value added to a text; write it in a template");
        // `+` asks a Decimal for its `valueOf`, which writes the sign of a nought that a template leaves out.
        if ([a, b].some(one => kindIn(one) === "decimal" && !parsedPlace(one) && symbolic(one))) return this.refuse("a decimal worked out added to a text; write it in a template");
        return this.over(this.textOf(a, facts), facts, (a, facts) => this.over(this.textOf(b, facts), facts, (b, facts) => {
          if (a instanceof Unwritten || b instanceof Unwritten) { const unwritten = (a instanceof Unwritten ? a : b) as Unwritten; if (operator !== "+" || unwritten.there !== undefined) throw unwritten.refusal; return unwritten; }
          if (a === "") return b;
          if (b === "") return a;
          if (!holdsSymbol(a) && !holdsSymbol(b)) return (a as string) + (b as string);
          return [a, b].every(plainText) ? new Computed(this.written(() => concat(this.emit(a) as Any, this.emit(b) as Any)), ASCII) : new Computed(this.written(() => builtin("text +", [this.emit(a), this.emit(b)])), RAW);
        }));
      }
      if (["<", "<=", ">", ">="].includes(operator)) {
        // What is not there is no number, which is neither more nor less than another.
        if (a === undefined || b === undefined) return false;
        if (number(a) && number(b)) return (this.settling ? this.byRange(operator, a, b) : undefined) ?? this.asBool(this.compared(operator, a, b, facts));
        return [a, b].every(one => typeOf(one) === "bigint") || [a, b].every(textual) || [a, b].every(one => kindIn(one) === "jsDate") ? this.asBool(this.compared(operator, a, b, facts)) : this.refuse(`${operator} of anything but numbers`);
      }
      // Worked out with what is not there, nothing is a number: of that nothing is claimed, as of an error.
      if (["+", "-", "*", "/", "%", "**"].includes(operator) && (a === undefined && number(b) || b === undefined && number(a))) throw THROWN;
      if (["/", "%", "**"].includes(operator) && number(a) && number(b)) return this.divided(operator, a, b, facts);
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
      const sum = answer(linear, [Math.max(least, -SAFE), Math.min(most, SAFE)], [a, b].flatMap(side => side instanceof Computed ? side.sums : []).concat(past.length === 0 ? [] : [or(...past)]));
      if (operator === "-" && [a, b].every(side => !(side instanceof Computed) || side.sums.length === 0)) this.differences.add(sum);
      return sum;
    }));
  }

  // `"key" in object`, and `Object.hasOwn`, which does not see what every object answers to.
  private holding(object: unknown, key: string, facts: Facts | undefined, inherited: boolean): unknown {
    return this.cased(object, facts, (object, facts) => {
      if (object === undefined || object === null) throw THROWN;
      if (!holdsSymbol(object)) return native(() => inherited ? key in (object as object) : Object.hasOwn(object as object, key));
      if (inherited && INHERITED.includes(key)) return this.refuse("a name every object answers to");
      if (object instanceof Place) return new Map(this.entriesOf(object, facts)).has(key) ? this.over(this.read(object, key, facts), facts, value => value !== undefined) : false;
      if (!plainObject(object) || isTuple(object)) return this.refuse("a key looked for in something else than an object");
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
      if (at.scope !== undefined && Object.hasOwn(at.scope, name)) { const held = at.scope[name]; return reserved(held) ? this.refuse(`${name}, which has a field the reader gives to what it makes`) : held; }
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
  private changes(): Changes { return changesOf(this.where.root); }
  // The variable whose value, a list or an object, is about to be changed in place: one made here that nothing else holds yet, so that changing it is giving the variable another value.
  private owned(name: string, env: Env): Cell {
    const cell = this.cellOf(env, name), shared = this.changes().shared.get(name);
    if (cell === undefined) return this.refuse(`${name}, which is not made in this function, changed in place`);
    return shared === undefined ? cell : this.refuse(`${name} changed in place, ${shared}`);
  }
  private keepsIn(cell: Cell | undefined): boolean { const sides = (one: unknown): boolean => one instanceof Choice ? sides(one.yes) || sides(one.no) : collectionOf(one) !== undefined; return cell !== undefined && sides(this.store.get(cell)); }
  // An object the source gave a function named as such a method is asked that one.
  private listIn(cell: Cell | undefined): boolean { const sides = (one: unknown): boolean => one instanceof Choice ? sides(one.yes) || sides(one.no) : !plainObject(one) || isTuple(one); return cell !== undefined && sides(this.store.get(cell)); }
  private give(cell: Cell, value: unknown): void { this.store = new Map(this.store).set(cell, value); }
  // How many times each variable was given another value as a whole. What is changed in place is what it held before the right side, or the arguments, were worked out.
  private readonly rebound = new Map<Cell, number>();
  private standingStill<T>(name: string, env: Env, run: () => T): T {
    const cell = this.owned(name, env), before = this.rebound.get(cell), answer = run();
    return this.rebound.get(cell) === before ? answer : this.refuse(`${name} changed in place while it is given another value`);
  }
  private keyOf(target: Ast, env: Env, facts: Facts | undefined): unknown { return target.computed ? this.standingStill(target.object.name, env, () => this.eval(target.property, env, facts)) : target.property.name; }
  private grown(name: string, how: string, items: readonly unknown[], env: Env, facts: Facts | undefined): unknown {
    const cell = this.owned(name, env), held = this.store.get(cell), [first, second] = items;
    const nothing = (there: "object" | "number" | undefined = "object") => new Unwritten(this.refusal(`what ${how} answers`), there);
    if (KEPT.has(how)) {
      if (held instanceof Choice) { const answer = this.over(held, facts, (one, known) => { const before = this.store; this.give(cell, one); const said = this.grown(name, how, items, env, known), after = this.store.get(cell); this.store = before; return { said, after }; }); this.give(cell, this.over(answer, facts, one => (one as Any).after as unknown)); return this.over(answer, facts, one => (one as Any).said as unknown); }
      const kind = collectionOf(held) ?? this.refuse(`${how} of something else than a Set or a Map`), list = this.elementsOf(held, facts), keep = (one: unknown) => this.give(cell, this.over(one, facts, one => ({ [kind]: one })));
      if (how === "clear") { keep([]); return undefined; }
      if (how === "delete") {
        const had = this.library(kind === SET ? "includes" : "held", [list, first], facts);
        keep(this.library(kind === SET ? "excluding" : "dropped", [list, first], facts));
        return had;
      }
      if (how === "add" && kind === SET) { if (byIdentity(first)) return this.refuse("a Set of objects, which it tells apart by identity"); keep(this.library("added", [list, first], facts)); } else if (how === "set" && kind === MAP) { if (byIdentity(first)) return this.refuse("a Map by objects, which it tells apart by identity"); keep(this.library("entered", [list, first, second], facts)); } else return this.refuse(`${how} of a ${kind === SET ? "Set" : "Map"}`);
      return nothing();
    }
    const list = this.gathered(held, facts), put = (next: unknown) => this.give(cell, next), ask = (method: string, ...given: unknown[]) => this.method(list, method, given, facts);
    switch (how) {
      case "push": put(items.reduce<unknown>((list, item) => item instanceof Spread ? this.together(list, item.list, facts) : this.over(this.gathered(list, facts), facts, (list, known) => this.appended(list, item, known)), list)); return nothing("number");
      case "unshift": put(this.together(items.reduce<unknown>((list, item) => item instanceof Spread ? this.together(list, item.list, facts) : this.over(list, facts, (list, known) => this.appended(list, item, known)), []), list, facts)); return nothing("number");
      case "pop": { const last = ask("at", -1); put(ask("slice", 0, -1)); return last; }
      case "shift": { const last = ask("at", 0); put(ask("slice", 1)); return last; }
      case "splice": put(ask("toSpliced", ...items)); return nothing();
      case "sort": put(ask("toSorted", ...items)); return nothing();
      case "reverse": put(ask("toReversed")); return nothing();
      default: put(ask(FILLED, ...items)); return nothing();
    }
  }
  private changedField(object: string, key: unknown, env: Env, facts: Facts | undefined, build: (fields: Record<string, unknown>, key: string, known: Facts | undefined) => Record<string, unknown>): void {
    const cell = this.owned(object, env);
    const made = (held: unknown, key: unknown, facts: Facts | undefined): unknown => {
      if (!Array.isArray(held) && !recordLike(held) && this.objectLike(held) && !isTuple(held) && (this.numeral(key) !== undefined || whole(key) && symbolic(key))) return this.spelled(key, facts, (key, known) => made(held, key, known));
      if (Array.isArray(held)) {
        if (symbolic(key) && whole(key) && build !== REMOVED) return this.library("replaced", [held, key, build({}, "", facts)[""]], facts);
        if (typeof key !== "number" || !Number.isInteger(key) || key < 0 || key >= held.length) return this.refuse("an element of a list changed at a place that is none of it");
        return held.map((one, index) => index === key ? build({ [key]: one }, String(key), facts)[key] : one);
      }
      if (recordLike(held)) {
        if (key === "__proto__") return this.refuse("a key that gives an object its prototype");
        if (typeof key !== "string") this.assumes(facts, this.compared("==", key, "__proto__", facts));
        return build === REMOVED ? this.without(held, key, facts) : this.put(held, key, build({}, "", facts)[""], facts);
      }
      if (this.listLike(held)) return whole(key) && build !== REMOVED ? this.library("replaced", [held, key, build({}, "", facts)[""]], facts) : this.refuse("an element of a list changed at something else than a whole number");
      if (!this.objectLike(held)) return this.refuse("something else than a list or an object changed in place");
      if (isTuple(held)) return this.refuse("something else than a list or an object changed in place");
      const fields = keptOrder(Object.fromEntries(this.entriesOf(held, facts).filter(([, one]) => one !== undefined || !(held instanceof Place))), held);
      if (build === REMOVED && typeof key !== "string") return this.without(this.asRecord(fields, facts), key, facts);
      if (typeof key === "string") return key === "__proto__" ? this.refuse("a key that gives an object its prototype") : keptOrder(build(fields, key, facts), fields);
      const names = key instanceof Place && key.schema.kind === "enum" ? key.schema.values as string[] : undefined;
      if (build !== REMOVED && textual(key) && !(names !== undefined && names.every(one => Object.hasOwn(fields, one)))) {
        if (names !== undefined && names.length <= NAMED && Object.keys(fields).length > 0) return this.eachOf(key as Place, facts, (one, known) => keptOrder(build(fields, one, known), fields));
        // An object written to by any text is a record from there on.
        return this.put(fields, key, build({}, "", facts)[""], facts);
      }
      if (names === undefined || names.some(one => !Object.hasOwn(fields, one))) return this.refuse("a field changed whose name is computed from the state, where the object may lack it");
      return keptOrder({ ...fields, ...Object.fromEntries(names.map(one => [one, this.either(this.compared("==", key, one, facts), facts, known => build(fields, one, known)[one], () => fields[one])])) }, fields);
    };
    this.give(cell, this.over(this.store.get(cell), facts, (held, facts) => this.over(key, facts, (key, facts) => made(held, key, facts))));
  }
  private deleted(target: Ast, env: Env, facts: Facts | undefined): unknown {
    if (target.type !== "MemberExpression" || target.object.type !== "Identifier") return this.refuse("a field changed in place");
    this.changedField(target.object.name, this.keyOf(target, env, facts), env, facts, REMOVED);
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
    if (target.type !== "Identifier" && !member) return this.refuse(target.type === "MemberExpression" ? "a field of a field changed in place" : "several variables given values at once");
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
    if (operator === "=") return given(right(facts), facts);
    const before = held(facts);
    if (operator === "??=") return this.over(before, facts, (value, known) => value === undefined || value === null ? given(right(known), known) : value);
    if (operator === "||=") return this.branch(before, facts, () => before, known => given(right(known), known));
    if (operator === "&&=") return this.branch(before, facts, known => given(right(known), known), () => before);
    return given(this.binary(operator.slice(0, -1), before, right(facts), facts), facts);
  }
  // ---- What JavaScript's own functions answer, asked of what the state holds.
  // One and the same place for one question, whatever asks it.
  private readonly asked = new Map<string, unknown>();
  private readonly numbered = new WeakMap<object, number>();
  private numbers = 0;
  private keyFor(value: unknown): string | undefined {
    if (value instanceof Place) { const read = compare("==", value.term, 0); return pathsRead(read).some(path => path[0]?.startsWith("#") && !INSIDE.test(path[0])) ? undefined : `${placeKey(value.term)} ${boundKey(value.schema)}`; }
    if (typeof value !== "object" || value === null) return `${typeof value} ${String(value)}`;
    let id = this.numbered.get(value);
    if (id === undefined) this.numbered.set(value, id = ++this.numbers);
    return `#${id}`;
  }
  // `other`: what it answers where it is worked out ahead of a place the source never comes to, so that it is worked out once for every place; without one it is worked out only where the source does.
  private applied(name: string, args: readonly unknown[], schema: Any, facts: Facts | undefined, { other = schema.kind === "string" ? "" : schema.kind === "boolean" ? false : schema.kind === "integer" || schema.kind === "number" ? 0 : undefined, range }: { readonly other?: string | number | boolean | undefined; readonly range?: Range | undefined } = {}): unknown {
    const split = args.findIndex(arg => arg instanceof Choice);
    if (split >= 0) return this.over(args[split], facts, (arg, known) => this.applied(name, args.with(split, arg), schema, known, { other, range }));
    const few = args.findIndex(arg => arg instanceof Place && arg.schema.kind === "enum" && arg.schema.values.length <= NAMED);
    if (few >= 0) return this.eachOf(args[few] as Place, facts, (one, known) => this.applied(name, args.with(few, one), schema, known, { other, range }));
    if (!args.some(holdsSymbol)) return native(() => runBuiltin(name, args));
    const keys = other === undefined ? [undefined] : args.map(arg => this.keyFor(arg)), key = keys.includes(undefined) ? undefined : JSON.stringify([name, ...keys]);
    const known = key === undefined ? undefined : this.asked.get(key);
    if (known !== undefined) return known;
    const write = this.written(() => builtin(name, args.map(arg => this.emit(arg)), other));
    let answer: unknown;
    if (schema.kind === "boolean") answer = this.later(boolean(), other === undefined ? facts : undefined, write);
    else { answer = new Computed(write, schema, undefined, range); (answer as Computed).total = other !== undefined; }
    if (key !== undefined) this.asked.set(key, answer);
    return answer;
  }
  // Each name an enum has, as the value it is there.
  private eachOf(key: Place, facts: Facts | undefined, build: (name: string, facts: Facts | undefined) => unknown): unknown {
    const under = ([one, ...rest]: readonly string[], known: Facts | undefined): unknown => rest.length === 0 ? build(one!, known) : this.either(this.compared("==", key, one, known), known, mine => build(one!, mine), others => under(rest, others));
    return under(key.schema.values as string[], facts);
  }
  private library(name: Library, args: readonly unknown[], facts: Facts | undefined): unknown { return this.call(this.libraryOf(name), args, facts); }
  private libraryOf(name: Library): Closure {
    let node = libraries.get(name);
    if (node === undefined) libraries.set(name, node = (parseSync("library.js", `(${LIBRARY[name]})`).program as Any).body[0].expression as Ast);
    while (node.type === "ParenthesizedExpression") node = node.expression;
    return new Closure(node, { names: new Map() }, { file: WRITTEN_OUT, line: 1, text: LIBRARY[name], root: node });
  }
  // A value as the text a template writes of it.
  private textOf(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, (value, facts) => {
      if (value instanceof Unwritten) return value;
      if (!holdsSymbol(value)) return native(() => String(value));
      if (value instanceof Bool) return this.either(value.rule, facts, () => "true", () => "false");
      if (textual(value)) return value;
      const kind = kindIn(value);
      if (kind === "integer" || kind === "number" || kind === "int64" || kind === "decimal" || TEMPORAL.has(kind ?? "")) {
        const text = this.applied("String", [value], ASCII, facts), [low, high] = rangeOf(value);
        if (kind === "integer" && high - low < NAMED && text instanceof Computed) this.numerals.set(text, value);
        return text;
      }
      return new Unwritten(this.refusal(`${kind === undefined ? "a value of the source" : `a ${kind}`} written into a text`));
    });
  }
  // `reads`: a field (`text.length`, `text[0]`) rather than a method.
  private ofText(text: unknown, name: unknown, given: readonly unknown[], facts: Facts | undefined, reads = false): unknown {
    const split = given.findIndex(arg => arg instanceof Choice);
    if (split >= 0) return this.over(given[split], facts, (arg, known) => this.ofText(text, name, given.with(split, arg), known, reads));
    const args = given.slice(0, given.findLastIndex(arg => arg !== undefined) + 1), ask = (schema: Any, named = `text ${String(name)}`, by: readonly unknown[] = args) => this.applied(named, [text, ...by], schema, facts, schema === COUNTED_TEXT ? { range: [0, 2 ** 30] } : {});
    const made = [text, ...args].every(arg => !textual(arg) || plainText(arg)) ? ASCII : RAW, numbers = args.every(whole), texts = args.every(textual);
    if (reads) {
      if (name === "length") { const length = ask(COUNTED_TEXT); if (length instanceof Computed) this.lengths.set(length, text); return length; }
      if (name instanceof Choice) return this.over(name, facts, (one, known) => this.ofText(text, one, given, known, true));
      if (!whole(name)) return this.refuse(`${typeof name === "string" ? name : "a field"} of a text`);
      if (typeof name === "number" && name < 0) return undefined;
      return this.over(name, facts, (index, facts) => this.branch(this.every([known => this.binary(">=", index, 0, known), known => this.binary(">", this.ofText(text, "length", [], known, true), index, known)], facts), facts, known => this.applied("text charAt", [text, index], made, known), () => undefined));
    }
    const shaped = args[0] instanceof RegExp ? args[0] : undefined;
    switch (name) {
      case "includes": case "startsWith": case "endsWith":
        if (!textual(args[0]) || args.length > 1) return this.refuse(`${name} of a text, asked anything but whether it holds another text`);
        if (text instanceof Place && text.schema.kind !== "enum" && (typeof args[0] === "string" || args[0] instanceof Place && args[0].schema.kind !== "enum"))
          return new Bool(conditionOf({ kind: "relation", relation: name === "includes" ? "contains" : name, subject: text.term, other: typeof args[0] === "string" ? args[0] : args[0].term } as Rule));
        return ask(boolean());
      case "trim": case "trimStart": case "trimEnd": if (args.length > 0) break; return ask(rawText(text) ? RAW : plainText(text) ? ASCII : NORMAL);
      case "toLowerCase": case "toUpperCase": if (args.length > 0) break; return ask(made);
      case "normalize": if (args.length > 0) break; return ask(made);
      case "charAt": case "slice": case "substring": if (!numbers || args.length > 2) break; return ask(made);
      case "padStart": case "padEnd": if (!whole(args[0]) || args.length > 2 || args.length === 2 && !textual(args[1])) break; return ask(made);
      case "repeat": if (typeof args[0] !== "number" || args[0] < 0 || !numbers) break; return ask(made);
      case "concat": if (!texts) break; return args.reduce((all, one) => this.binary("+", all, one, facts), text);
      case "at": { const index = args[0] ?? 0; if (!whole(index) || args.length > 1) break; return this.ofText(text, typeof index === "number" && index >= 0 ? index : this.branch(this.binary("<", index, 0, facts), facts, known => this.binary("+", this.ofText(text, "length", [], known, true), index, known), () => index), [], facts, true); }
      case "indexOf": case "lastIndexOf": if (!textual(args[0]) || args.length > 1) break; return ask(FOUND_TEXT);
      case "search": if (shaped === undefined || args.length > 1) break; return ask(FOUND_TEXT, "text search", [shaped.source, shaped.flags]);
      case "toString": case "valueOf": return text;
      case "match": if (shaped === undefined || shaped.global || shaped.sticky || args.length > 1) break; return this.branch(this.matching(shaped, text, facts), facts, () => new Unwritten(this.refusal("what match answers, beyond whether it is null"), "object"), () => null);
      case "split": if (args.length !== 1 || shaped === undefined && !textual(args[0])) break; return ask(array(rawString()), shaped === undefined ? undefined : "text split by", shaped === undefined ? args : [shaped.source, shaped.flags]);
      case "replace": case "replaceAll":
        if (args.length !== 2 || !textual(args[1]) || shaped === undefined && !textual(args[0])) return this.refuse(`${name} of a text, by anything but a text or a regular expression and a text`);
        if (shaped?.sticky || name === "replaceAll" && shaped?.global === false) break;
        return ask(made, shaped === undefined ? undefined : `text ${name} by`, shaped === undefined ? args : [shaped.source, shaped.flags, args[1]]);
      case "localeCompare": if (!textual(args[0]) || args.slice(1).some(holdsSymbol)) break; native(() => "a".localeCompare("b", ...args.slice(1) as [string])); return ask(FOUND_TEXT);
    }
    return this.refuse(`${String(name)} of a text${args.length > 0 ? ", asked this way" : ""}`);
  }
  // Whether a regular expression finds something: one that starts where the last match ended answers otherwise each time.
  private matching(by: RegExp, text: unknown, facts: Facts | undefined): unknown {
    if (by.global || by.sticky) return this.refuse("a regular expression that starts where its last match ended (the flag g or y)");
    return this.over(text, facts, (text, facts) => !holdsSymbol(text) ? native(() => by.test(text as string)) : textual(text) ? this.found(by, text, facts) ?? this.applied("text test", [text, by.source, by.flags], boolean(), facts) : this.matching(by, this.textOf(text, facts), facts));
  }

  // One that says no more than how a text of the state begins, ends, is or what it holds is asked as that; undefined for any other.
  private found(by: RegExp, text: unknown, facts: Facts | undefined): unknown {
    const ways = text instanceof Place && text.schema.kind === "string" && /^u?$/.test(by.flags) ? waysOfText(by.source) : undefined;
    return ways === undefined ? undefined : this.some(ways.map(({ start, end, says }) => known => start && end ? this.same(text, says, known) : says === "" ? true : this.ofText(text, start ? "startsWith" : end ? "endsWith" : "includes", [says], known)), facts);
  }

  // A divisor of nought answers no number, of which nothing is claimed.
  private divided(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    const wholes = whole(a) && whole(b), [low, high] = rangeOf(a), [from, to] = rangeOf(b);
    if (operator === "**") return typeof b === "number" && Number.isInteger(b) && b >= 0 ? this.applied("**", [a, b], number(), facts) : this.refuse("a power by anything but a whole number written out");
    if (b === 0) return this.refuse("a division by nought");
    if (b instanceof Place && b.schema.kind === "number" || b instanceof Computed || b instanceof Place && from <= 0 && to >= 0) { const is = this.compared("==", b, 0, facts); if (decide(is, facts) !== false) this.assumes(facts, is); }
    const most = Math.max(Math.abs(low), Math.abs(high));
    if (operator === "%") {
      const rest = Math.min(most, Math.max(Math.abs(from), Math.abs(to)) - 1);
      return this.applied("%", [a, b], wholes ? int() : number(), facts, wholes ? { range: [low >= 0 ? 0 : -rest, high <= 0 ? 0 : rest] } : {});
    }
    const answer = this.applied("/", [a, b], number(), facts);
    // Of two whole numbers, the quotient rounded to a whole one is no larger than the first of them.
    if (answer instanceof Computed && wholes) this.ratios.set(answer, from > 0 ? [Math.min(Math.floor(low / from), Math.floor(low / to)), Math.max(Math.ceil(high / from), Math.ceil(high / to))] : [-most, most]);
    return answer;
  }
  private readonly differences = new WeakSet<object>();
  private readonly ratios = new WeakMap<object, Range>();
  // A comparison the ranges of its two sides settle, asked where a loop ends.
  private settling = false;
  private settled<T>(ask: () => T): T { const before = this.settling; this.settling = true; try { return ask(); } finally { this.settling = before; } }
  private byRange(operator: string, a: unknown, b: unknown): boolean | undefined {
    if (operator === ">" || operator === ">=") return this.byRange(operator === ">" ? "<" : "<=", b, a);
    if (!whole(a) || !whole(b)) return undefined;
    const [low, high] = rangeOf(a), [from, to] = rangeOf(b);
    return operator === "<" ? high < from ? true : low >= to ? false : undefined : high <= from ? true : low > to ? false : undefined;
  }
  // Whether the source asks for `Object.groupBy`, whose answer inherits nothing where what `lift-library.ts` makes does.
  private grouping = false;
  private ofMath(name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [value] = args;
    if (name === "max" || name === "min") {
      // JavaScript turns anything else into a number first, or answers NaN.
      for (const one of args) this.over(one, facts, one => (holdsSymbol(one) ? NUMBERS.has(kindIn(one) ?? "") : typeof one === "number" && !Number.isNaN(one)) ? one : this.refuse(`${name} of something else than a number`));
      return args.reduce((left, right) => this.branch(this.binary(name === "max" ? ">=" : "<=", left, right, facts), facts, () => left, () => right));
    }
    return this.over(value, facts, (value, facts) => {
      if (!holdsSymbol(value)) return native(() => (Math as Any)[name](value) as unknown);
      if (!NUMBERS.has(kindIn(value) ?? "")) return this.refuse(`${name} of something else than a number`);
      if (name === "abs") return this.branch(this.binary("<", value, 0, facts), facts, known => this.binary("*", value, -1, known), () => value);
      if (name === "sign") return this.branch(this.binary("<", value, 0, facts), facts, () => -1, known => this.branch(this.binary(">", value, 0, known), known, () => 1, () => 0));
      if (name === "pow") return this.binary("**", value, args[1], facts);
      if (!["floor", "ceil", "round", "trunc"].includes(name)) return PURE.has((Math as Any)[name]) ? this.ofFew((Math as Any)[name] as (...args: Any[]) => unknown, args.with(0, value), facts) : this.refuse(`${name}, whose source is not in sight, of what the state holds`);
      const ratio = this.ratios.get(value as object);
      return whole(value) ? value : this.applied(`Math.${name}`, [value], ratio === undefined ? number() : int(), facts, { range: ratio });
    });
  }

  private asRecord(value: unknown, facts: Facts | undefined): Place | Computed {
    if (recordLike(value)) return value;
    if (!plainObject(value) || collectionOf(value) !== undefined || isTuple(value)) return this.refuse("something else than an object taken as a record");
    const held = Object.values(value), refuse = (what: string) => this.refuse(what);
    if (held.some(maybeUndefined)) return this.refuse("an object with a field that may be undefined taken as a record");
    return new Computed(this.written(() => this.emit(value, facts)), { kind: "record", value: held.map(one => schemaOf(one, refuse)).reduce((a, b) => joined(a, b, refuse), NEVER) });
  }
  // A key that is a text is asked as the text it is.
  private keyPlace(key: unknown, facts: Facts | undefined): unknown { return typeof key === "string" ? key : this.placed(key, facts).term; }
  private hasEntry(held: Place | Computed, key: unknown, facts: Facts | undefined): boolean | Bool {
    if (!textual(key)) return this.refuse("a key that is no text");
    return held.schema.value === NEVER ? false : new Bool(conditionOf({ kind: "relation", relation: "hasKey", subject: this.placed(held, facts).term, other: this.keyPlace(key, facts) } as Rule));
  }
  // What every object answers to without holding it is claimed of no key.
  private uninherited(key: unknown, facts: Facts | undefined): void {
    if (typeof key === "string") { if (INHERITED.includes(key)) this.refuse("a name every object answers to"); return; }
    const values = key instanceof Place && key.schema.kind === "enum" ? key.schema.values as string[] : undefined;
    if (values !== undefined) { if (values.some(name => INHERITED.includes(name))) this.refuse("a name every object answers to"); return; }
    const is = or(...INHERITED.map(name => this.compared("==", key, name, facts)));
    if (decide(is, facts) !== false) this.assumes(facts, is);
  }
  private readonly entriesRead = new Map<string, Map<Facts | undefined, unknown>>();
  private entry(held: Place | Computed, key: unknown, facts: Facts | undefined): unknown {
    return this.over(key, facts, (key, facts) => {
      if (typeof key === "number" || whole(key)) return this.entry(held, this.textOf(key, facts), facts);
      if (wrapped(held.schema.value)) return this.refuse("a record whose values may be left out");
      const has = this.hasEntry(held, key, facts);
      this.uninherited(key, facts);
      return has === false ? undefined : this.either(ruleOf(has), facts, known => {
        const place = this.placed(held, facts), said = `${this.keyFor(place) ?? ""} ${typeof key === "string" ? JSON.stringify(key) : this.keyFor(this.placed(key, facts))}`;
        let read = this.entriesRead.get(said);
        if (read === undefined) this.entriesRead.set(said, read = new Map());
        if (!read.has(known)) read.set(known, this.later(held.schema.value, known, () => builtin("get", [this.emit(place), this.emit(key)])));
        return read.get(known);
      }, () => undefined);
    });
  }
  private put(held: unknown, key: unknown, value: unknown, facts: Facts | undefined): unknown {
    return this.over(key, facts, (key, facts) => this.over(value, facts, (value, facts) => {
      if (whole(key)) return this.put(held, this.textOf(key, facts), value, facts);
      if (!textual(key)) return this.refuse("a key that is no text");
      if (value === undefined) return this.refuse("a record written with an entry that is undefined");
      // A state keeps no entry of that name.
      if (key === "__proto__") return this.refuse("a key that gives an object its prototype");
      if (typeof key !== "string" && !(key instanceof Place && key.schema.kind === "enum")) this.assumes(facts, this.compared("==", key, "__proto__", facts));
      const from = this.asRecord(held, facts), refuse = (what: string) => this.refuse(what);
      let schema: Any;
      return new Computed(this.written(() => builtin("put", [this.emit(from), this.emit(key), this.emit(value)])), { kind: "record", get value() { return schema ??= joined(bare(from.schema.value), schemaOf(value, refuse), refuse); } });
    }));
  }
  private without(held: Place | Computed, key: unknown, facts: Facts | undefined): unknown {
    return this.over(key, facts, (key, facts) => textual(key) ? new Computed(this.written(() => builtin("without", [this.emit(held), this.emit(key)])), { kind: "record", value: held.schema.value }) : this.refuse("a key that is no text"));
  }
  private beside(first: unknown, second: unknown, facts: Facts | undefined): unknown {
    const [a, b] = [this.asRecord(first, facts), this.asRecord(second, facts)], refuse = (what: string) => this.refuse(what);
    if (plainObject(first) && Object.keys(first).length === 0) return b;
    return new Computed(this.written(() => builtin("spread", [this.emit(a), this.emit(b)])), { kind: "record", value: joined(bare(a.schema.value), bare(b.schema.value), refuse) });
  }
  // `key in object` and `Object.hasOwn`, by a key that may turn on the state.
  private keyed(object: unknown, key: unknown, facts: Facts | undefined, inherited: boolean): unknown {
    return this.over(object, facts, (object, facts) => {
      if (inherited && typeof key === "string" && INHERITED.includes(key) && !(object instanceof Closure) && typeof object === "object" && object !== null && !textual(object)) return this.grouping ? this.refuse("whether a name every object answers to is in an object, beside Object.groupBy, whose answer has none of them") : true;
      if (recordLike(object)) { if (inherited) this.uninherited(key, facts); return this.hasEntry(object, key, facts); }
      if (typeof key === "string") return this.holding(object, key, facts, inherited);
      if (key instanceof Place && key.schema.kind === "enum" && key.schema.values.length <= NAMED) return this.eachOf(key, facts, (one, known) => this.holding(object, one, known, inherited));
      const names = plainObject(object) ? Object.keys(object) : object instanceof Place && object.schema.kind === "object" ? Object.keys(object.schema.shape as object) : undefined;
      if (!textual(key) || names === undefined || collectionOf(object) !== undefined) return this.refuse("a key computed from the state");
      if (inherited) this.uninherited(key, facts);
      return this.some(names.map(name => known => this.branch(this.holding(object, name, known, false), known, inside => this.strictly(key, name, inside), () => false)), facts);
    });
  }
  // The elements of a Set or a Map, as those of a list; anything else as it is.
  private elementsOf(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, (value, facts) => { const kind = collectionOf(value); return kind === undefined ? value : value instanceof Place ? this.field(value, kind, value.schema.shape[kind], facts) : (value as Any)[kind] as unknown; });
  }
  private collected(made: unknown, from: unknown, facts: Facts | undefined): unknown {
    const list = this.gathered(this.over(from, facts, (from, facts) => from === undefined || from === null ? [] : this.iterated(from, facts)), facts);
    return this.over(list, facts, (list, facts) => {
      if (!Array.isArray(list) && !this.listLike(list)) return this.refuse("a Set or a Map made of something else than a list");
      if (made === Map) return { [MAP]: this.library("mapped", [[], list], facts) };
      if (Array.isArray(list) ? list.some(byIdentity) : !PRIMITIVES.has(list.schema.element.kind) && list.schema.element !== NEVER) return this.refuse("a Set of objects, which it tells apart by identity");
      return { [SET]: this.library("distinct", [list], facts) };
    });
  }
  // A Set and a Map hand themselves to the function as well, which could then change or keep them.
  private ofTwo(fn: unknown): unknown {
    const params = this.closureOf(fn)?.node.params as Ast[] | undefined;
    return params !== undefined && params.length <= 2 && params.every(param => param.type !== "RestElement") ? fn : this.refuse("forEach of a Set or a Map, by a function that may read the Set or the Map it is handed");
  }
  private ofCollection(held: unknown, name: string, args: readonly unknown[] | undefined, facts: Facts | undefined): unknown {
    const kind = collectionOf(held)!, list = this.elementsOf(held, facts), [a] = args ?? [];
    if (args === undefined) return name === "size" ? this.read(list, "length", facts) : this.refuse(`${name} of a ${kind === SET ? "Set" : "Map"}`);
    if (kind === SET) {
      if (name === "has") return this.library("includes", [list, a], facts);
      if (name === "values" || name === "keys") return list;
      if (name === "forEach") return this.library("each", [list, this.ofTwo(a)], facts);
    } else {
      if (name === "has") return this.library("held", [list, a], facts);
      if (name === "get") return this.library("looked", [list, a], facts);
      if (name === "entries") return list;
      if (name === "keys" || name === "values") return this.library(name === "keys" ? "firsts" : "seconds", [list], facts);
      if (name === "forEach") return this.library("eachEntry", [list, this.ofTwo(a)], facts);
    }
    return this.refuse(`${name} of a ${kind === SET ? "Set" : "Map"}${KEPT.has(name) ? " nothing names" : ""}`);
  }

  private ofDecimal(object: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    const named = DECIMALS[name] ?? name, whose = (value: unknown): number | undefined => isDecimal(value) ? value.decimalPlaces() : (value as Place).schema.scale as number | undefined;
    const Decimal = decimalConstructor();
    const other = (value: unknown): unknown => {
      if (typeof value === "number" || typeof value === "string") return native(() => new Decimal(value));
      if (kindIn(value) === "decimal") return value;
      if (whole(value)) return new Computed(this.written(() => round(this.emit(value) as Any, 0, "floor")), { kind: "decimal", scale: 0 });
      return this.refuse(`${name} of a decimal and something else`);
    };
    const signed = () => parsedPlace(object) ? undefined : this.refuse(`${name} of what is computed, which tells nought from its negative`);
    const made = (operator: "add" | "subtract" | "multiply", a: unknown, b: unknown): unknown => {
      const [left, right] = [whose(a), whose(b)];
      if (left === undefined || right === undefined) return this.refuse(`${name} of a decimal with any number of digits, which decimal.js rounds`);
      const scale = operator === "multiply" ? left + right : Math.max(left, right), answer = new Computed(this.written(() => arithmetic(operator, this.emit(a) as Any, this.emit(b) as Any)), { kind: "decimal", scale });
      // decimal.js keeps as many digits of an answer as it is set to, twenty unless a program says otherwise, which is all of them below this.
      const room = (Decimal as unknown as { readonly precision: number }).precision - scale;
      if (room <= 0) return this.refuse(`${name} of decimals with more digits than decimal.js keeps`);
      const term = this.placed(answer, facts).term, most = new Decimal(10).pow(room), past = or(compare(">=", term, most), compare("<=", term, most.negated()));
      if (decide(past, facts) !== false) this.assumes(facts, past);
      return answer;
    };
    if (["plus", "minus", "times", "comparedTo", "equals", "lessThan", "lessThanOrEqualTo", "greaterThan", "greaterThanOrEqualTo"].includes(named)) return this.over(args[0], facts, (given, facts) => {
      if (given === undefined || given === null) throw THROWN;
      const by = other(given);
      if (named === "comparedTo") return this.ordered(object, by, facts);
      const compares = ({ equals: "==", lessThan: "<", lessThanOrEqualTo: "<=", greaterThan: ">", greaterThanOrEqualTo: ">=" } as Record<string, string>)[named];
      return compares !== undefined ? this.asBool(this.compared(compares, object, by, facts)) : made(named === "plus" ? "add" : named === "minus" ? "subtract" : "multiply", object, by);
    });
    const nought = new Decimal(0);
    switch (named) {
      case "isZero": return this.asBool(this.compared("==", object, nought, facts));
      case "isNegative": return signed() ?? this.asBool(this.compared("<", object, nought, facts));
      case "isPositive": return signed() ?? this.asBool(this.compared(">=", object, nought, facts));
      case "isInteger": return this.asBool(this.compared("==", object, new Computed(this.written(() => round(this.emit(object) as Any, 0, "floor")), { kind: "decimal", scale: 0 }), facts));
      case "isFinite": return true;
      case "isNaN": return false;
      case "negated": return made("multiply", object, new Decimal(-1));
      case "absoluteValue": return this.branch(this.asBool(this.compared("<", object, nought, facts)), facts, () => made("multiply", object, new Decimal(-1)), () => object);
      case "toNumber": return this.applied("toNumber", [object], number(), facts);
      case "toString": return this.applied("String", [object], ASCII, facts);
      case "toFixed": return args.length === 1 ? this.toFixed(object, args[0], facts) : this.refuse(PLACES);
      case "toDecimalPlaces": {
        const [places, how = (Decimal as Any).rounding as unknown] = args, mode = typeof how === "number" ? ROUNDINGS[how] : undefined;
        if (typeof places !== "number" || mode === undefined) return this.refuse("toDecimalPlaces of anything but a number of places and a way of rounding written out");
        return new Computed(this.written(() => round(this.emit(object) as Any, places, mode)), { kind: "decimal", scale: places });
      }
      default: return this.refuse(`${name} of a decimal`);
    }
  }
  // Of more places than these a number throws, whatever it is.
  private toFixed(object: unknown, places: unknown, facts: Facts | undefined): unknown {
    return typeof places === "number" && Number.isInteger(places) && places >= 0 && places <= 100 ? this.applied("toFixed", [object, places], ASCII, facts) : this.refuse(PLACES);
  }
  private ordered(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.either(this.compared("<", a, b, facts), facts, () => -1, known => this.either(this.compared("==", a, b, known), known, () => 0, () => 1));
  }
  // Values of two calendars are compared as chisel compares them, by the day alone.
  private ofTemporal(object: unknown, kind: string, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    const [other] = args;
    if (name === "equals" && args.length === 1) return this.over(other, facts, (one, known) => kindIn(one) === kind ? this.asBool(this.compared("==", object, one, known)) : this.refuse(`equals of a ${kind} and something else`));
    if ((name === "add" || name === "subtract") && args.length === 1 && plainObject(other)) {
      const [[unit, count] = ["", 0], ...more] = Object.entries(other);
      if (more.length > 0 || !takesUnit(kind as Any, unit)) return this.refuse(`${name} of a ${kind} by anything but one unit of it`);
      return this.over(count, facts, count => whole(count) ? new Computed(this.written(() => (name === "add" ? later : earlier)(this.emit(object) as Any, this.emit(count) as Any, unit as Any) as unknown), BARE[kind]!()) : this.refuse(`${name} of a ${kind} by anything but a whole number`));
    }
    if ((name === "until" || name === "since") && args.length === 1 && kind === "date") return this.over(other, facts, one => {
      if (kindIn(one) !== kind) return this.refuse(`${name} of a ${kind} and something else`);
      const [from, to] = name === "until" ? [object, one] : [one, object];
      return { days: new Computed(this.written(() => unitsBetween(this.emit(from) as Any, this.emit(to) as Any, "days")), int()), hours: 0, minutes: 0, seconds: 0, weeks: 0, months: 0, years: 0 };
    });
    if (name === "toString" && args.length === 0) return this.textOf(object, facts);
    return this.refuse(`${name} of a ${kind}`);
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

  // A function of JavaScript asked of each of the few values its arguments may be.
  private ofFew(fn: (...args: Any[]) => unknown, args: readonly unknown[], facts: Facts | undefined): unknown {
    const at = args.findIndex(holdsSymbol);
    if (at < 0) return native(() => fn(...args));
    return this.over(args[at], facts, (one, known) => holdsSymbol(one) ? this.eachValue(one, known, (one, known) => this.ofFew(fn, args.with(at, one), known)) ?? this.refuse(`${fn.name} of what the state holds, which is read of an enum or a whole number whose schema leaves it no more than ${NAMED} values`) : this.ofFew(fn, args.with(at, one), known));
  }
  // Each of the values an enum names or a whole number has, where they are few; undefined where they are not.
  private eachValue(value: unknown, facts: Facts | undefined, build: (one: unknown, facts: Facts | undefined) => unknown): unknown {
    if (value instanceof Bool) return this.either(value.rule, facts, known => build(true, known), known => build(false, known));
    if (value instanceof Place && value.schema.kind === "enum") return value.schema.values.length <= NAMED ? this.eachOf(value, facts, build) : undefined;
    const [low, high] = rangeOf(value);
    if (!whole(value) || high - low >= NAMED) return undefined;
    const under = (one: number, known: Facts | undefined): unknown => one === high ? build(one, known) : this.either(this.compared("==", value, one, known), known, mine => build(one, mine), others => under(one + 1, others));
    return under(low, facts);
  }
  // The number a text was written of, where it is one of a few.
  private readonly numerals = new WeakMap<object, unknown>();
  private numeral(key: unknown): unknown { return typeof key === "object" && key !== null ? this.numerals.get(key) : undefined; }
  private spelled(key: unknown, facts: Facts | undefined, build: (key: unknown, facts: Facts | undefined) => unknown): unknown {
    const number = this.numeral(key) ?? key, [low, high] = rangeOf(number);
    return high - low < NAMED ? this.eachValue(number, facts, (one, known) => build(String(one), known)) : build(this.textOf(number, facts), facts);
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
      if (fn === Boolean) return this.over(args[0], facts, (one, known) => this.truth(one, known));
      if (fn === String) return this.textOf(args[0], facts);
      if (fn === Number && args.length === 1) return this.over(args[0], facts, (one, known) => NUMBERS.has(kindIn(one) ?? "") ? one : one instanceof Bool ? this.either(one.rule, known, () => 1, () => 0) : this.ofFew(Number, [one], known));
      const home = HOMES.get(fn);
      if (home !== undefined) return this.method(home[0], home[1], args, facts);
      if (PURE.has(fn)) return this.ofFew(fn as (...args: Any[]) => unknown, fn === Math.hypot ? args : args.slice(0, fn === parseInt ? 2 : 1), facts);
      if (fn === structuredClone && args.length === 1) return this.over(args[0], facts, one => cloned(one) ? one : this.refuse("structuredClone of a value of a class, which it makes a plain object of"));
      return this.refuse(`a call of ${fn.name || "a function"}, whose source is not in sight (the plugin reads the file of a helper where source({ include: […] }) names it)`);
    }
    const { node } = closure;
    if (node.async || node.generator) return this.refuse("a function that answers a promise or a generator");
    this.lending = undefined;
    const names = lending?.map(index => readsOnly(node, index, closure.where.root) ?? this.refuse("what is changed in place later, handed to a function that may keep it"));
    const env: Env = { names: new Map(), outer: closure.env, ...names === undefined ? {} : { lent: new Set(names) } };
    const kept = [this.at, this.where, this.calling] as const;
    if (closure.where.file === WRITTEN_OUT && this.where.file !== WRITTEN_OUT) this.calling = { at: this.at, where: this.where };
    this.where = closure.where;
    try {
      node.params.forEach((param: Ast, index: number) => param.type === "RestElement" ? this.bindTo(param.argument, args.slice(index), env, facts) : this.bindTo(param, args[index], env, facts));
      if (node.body.type !== "BlockStatement") return this.eval(node.body, env, facts);
      return this.block(node.body.body, env, facts, () => undefined, {});
    } finally { [this.at, this.where, this.calling] = kept; }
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
      if (ASKING.has(name) && ONE_BY_ONE.has(callback) && (Array.isArray(object) && holdsSymbol(object) || this.listLike(object))) return this.method(object, name, [this.closureOver(callback), ...args.slice(1)], facts);
      if (isTuple(object)) return this.method(this.untupled(object, facts), name, args, facts);
      if (object instanceof Characters) return this.refuse("the characters of a text, of which only how many there are is read");
      if (object instanceof RegExp && (name === "test" || name === "exec") && args.some(holdsSymbol)) return name === "test" ? this.matching(object, callback, facts) : this.refuse("exec; write test where only whether it matches is asked");
      if (object === Math && args.some(one => one instanceof Spread)) {
        if (name !== "max" && name !== "min") return this.refuse("a list of the state spread into a call");
        for (const one of args) if (one instanceof Spread) this.over(one.list, facts, list => this.listLike(list) && (list.schema.element === NEVER || NUMBERS.has(list.schema.element.kind)) ? list : this.refuse(`${name} of something else than numbers`));
        const bound = name === "max" ? "largest" : "smallest", others = args.filter(one => !(one instanceof Spread)), first = others.length > 0 ? this.ofMath(name, others, facts) : undefined;
        return (args.filter(one => one instanceof Spread) as Spread[]).reduce<unknown>((most, { list }) => most === undefined ? this.library(name === "max" ? "greatest" : "least", [list], facts) : this.over(most, facts, (most, known) => this.library(bound, [most, list], known)), first);
      }
      if (object === Math && args.some(holdsSymbol)) return this.ofMath(name, args, facts);
      if ((typeof object === "string" && args.some(holdsSymbol)) || symbolic(object) && textual(object)) return this.ofText(object, name, args, facts);
      if (object instanceof Set && args.some(holdsSymbol)) object = { [SET]: [...object] };
      if (object instanceof Map && args.some(holdsSymbol)) object = { [MAP]: [...object].map(([key, value]) => placedEach([key, value])) };
      if (collectionOf(object) !== undefined) return this.ofCollection(object, name, args, facts);
      if (kindIn(object) === "decimal" && (symbolic(object) || args.some(holdsSymbol))) return this.ofDecimal(object, name, args, facts);
      if (TEMPORAL.has(kindIn(object) ?? "") && (symbolic(object) || args.some(holdsSymbol))) return this.ofTemporal(object, kindIn(object)!, name, args, facts);
      if (kindIn(object) === "jsDate" && name === "getTime") return this.applied("getTime", [object], int(), facts);
      if (typeof object === "function" && name === "compare" && args.length === 2 && args.some(holdsSymbol) && !written.has((object as Any).compare)) return this.over(args[0], facts, (a, facts) => this.over(args[1], facts, (b, facts) => TEMPORAL.has(kindIn(a) ?? "") && kindIn(a) === kindIn(b) && (object as Any) === (globalThis as Any).Temporal?.[CLASSES[kindIn(a)!]!] ? this.ordered(a, b, facts) : this.refuse("compare of anything but two Temporal values of its own kind")));
      if (object === Number && args.length === 1 && symbolic(callback)) return this.over(callback, facts, (one, facts) => {
        const kind = kindIn(one);
        if (!holdsSymbol(one)) return native(() => (Number as Any)[name](one) as unknown);
        if (!NUMBERS.has(kind ?? "")) return this.refuse(`${name} of something else than a number`);
        if (name === "isInteger") return whole(one) ? true : this.applied("isInteger", [one], boolean(), facts);
        const finite = one instanceof Place && (parsedPlace(one) || whole(one)) || whole(one) && rangeOf(one).every(end => Math.abs(end) < SAFE);
        return finite && name === "isNaN" ? false : finite && name === "isFinite" ? true : name === "isSafeInteger" && one instanceof Place && whole(one) ? true : this.refuse(`${name}, whose source is not in sight, of what the state holds`);
      });
      if (NUMBERS.has(kindIn(object) ?? "") && name === "toString" && args.length === 0) return this.textOf(object, facts);
      if (NUMBERS.has(kindIn(object) ?? "") && name === "toFixed" && args.length === 1) return this.toFixed(object, callback, facts);
      if (object === Array && (name === "isArray" || name === "from") && args.some(holdsSymbol)) {
        if (name === "isArray") return this.over(callback, facts, one => Array.isArray(one) || this.listLike(one) || isTuple(one) || one instanceof Characters);
        const list = this.over(this.elementsOf(callback, facts), facts, (one, known) => textual(one) || isTuple(one) ? this.iterated(one, known) : one), length = plainObject(list) ? (list as Any).length as unknown : undefined, made = typeof length === "number" ? Object.keys(list as object).length > 1 ? this.refuse("Array.from of an object with more than a length") : Array.from({ length }, () => undefined) : list;
        return this.over(made, facts, (made, facts) => made instanceof Characters && args[1] === undefined ? made : !Array.isArray(made) && !this.listLike(made) ? this.refuse("Array.from of something else than a list") : args[1] === undefined ? made : this.method(made, "map", [args[1]], facts));
      }
      if ((Array.isArray(object) && (args.some(holdsSymbol) || holdsSymbol(object)) || this.listLike(object)) && !(this.listLike(object) && object.schema.element === NEVER)) { const answer = this.writtenOut(object, name, args, facts); if (answer !== undefined) return answer.answer; }
      if (rational(object) && (symbolic(object) || args.some(holdsSymbol))) return this.reckoned(object, name, callback, facts);
      // A list nothing is put into is the empty one.
      if (this.listLike(object) && object.schema.element === NEVER) object = [];
      if (Array.isArray(object) && name === "concat" && args.some(arg => this.listLike(arg) || arg instanceof Choice) || this.listLike(object) && name === "concat") return args.reduce((list, item) => this.together(list, item, facts), object as unknown);
      if (object instanceof Computed && this.listLike(object)) object = this.placed(object, facts);
      if (object instanceof Place && object.schema.kind === "array") {
        const { element } = object.schema;
        // A function whose source is not seen is handed the index and the list too, and may read them.
        if (WALKS.has(name) && callback === Boolean) return this.method(object, name, [this.libraryOf("truth"), ...args.slice(1)], facts);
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
        if (name === "includes" && args.length !== 1) return this.refuse("includes from a place on");
        if (name === "includes" && !PRIMITIVES.has(element.kind)) return this.refuse("includes, which tells objects apart by identity; write some(one => same(one, item))");
        if (name === "includes" && (element.kind === "rawString" || rawText(callback))) return this.library("includes", [object, callback], facts);
        if (name === "includes") return this.over(callback, facts, item => item === undefined || item === null || typeOf(item) !== typeOf(new Place(undefined, element)) ? false : new Bool(conditionOf({ kind: "relation", relation: "includes", subject: object.term, other: this.operand(item, facts) } as Rule)));
        if (name === "indexOf" && args.length === 1) return PRIMITIVES.has(element.kind) ? this.walkedWith(object, -1, (found, one, index, known) => this.branch(this.binary(">=", found, 0, known), known, () => found, open => this.branch(this.strictly(one, callback, open), open, () => index, () => found)), facts) : this.refuse("indexOf, which tells objects apart by identity; write findIndex(one => same(one, item))");
        if (name === "slice" && args.every(arg => arg === undefined || Number.isInteger(arg))) {
          const [from = 0, to] = args as (number | undefined)[], length = this.length(object);
          if (from === 0 && to === undefined) return object;
          const past = (index: unknown, end: number, known: Facts | undefined) => end < 0 ? this.binary(">=", index, this.binary("+", length, end, known), known) : this.binary(">=", index, end, known);
          return this.walkedWith(object, [], (kept, one, index, known) => this.branch(past(index, from, known), known, inside => to === undefined ? this.appended(kept, one, inside) : this.branch(past(index, to, inside), inside, () => kept, held => this.appended(kept, one, held)), () => kept), facts);
        }
        if (name === "at") return this.over(callback, facts, (index, known) => typeof index === "number" && Number.isInteger(index) && index < 0 ? this.either(this.compared(">=", this.length(object), -index, known), known, inside => this.picked(object.term, object.term.$length().$minus(-index), element, inside), () => undefined) : (typeof index === "number" && Number.isInteger(index) || (index instanceof Place || index instanceof Computed) && index.schema.kind === "integer") && rangeOf(index)[0] >= 0 ? this.read(object, index, known) : this.refuse("at of an index that may be negative"));
        return this.refuse(`${name} of a list the state holds`);
      }
      if (symbolic(object)) return this.refuse(`${name} of ${object instanceof Place ? `a ${object.schema.kind}` : "what is computed"}`);
      if (Array.isArray(object)) {
        if (WALKS.has(name) && typeof callback !== "function" && !(callback instanceof Closure)) return symbolic(callback) ? this.refuse(`${name} by a function that turns on the state`) : this.thrown();
        const items = object.map((item, index) => (known: Facts | undefined) => this.call(callback, [item, index, object], known));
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
      const fn = (object as Any)[name];
      if (ANEW.has(name) && plainObject(object) && Object.hasOwn(object, name)) return this.refuse(`${name} of an object of the source, which is named as a method of a list is`);
      // A function an object made here holds.
      if (plainObject(object) && Object.hasOwn(object, name) && holdsSymbol(fn)) return this.over(fn, facts, (fn, known) => this.call(fn, args, known));
      if (CHANGING.has(name) && !written.has(fn) && !isDecimal(object) && temporalKindOf(object) === undefined) return this.refuse(`${name}, which changes a value in place`);
      if (object === Math && name === "random" || object === Date && name === "now") return this.refuse(`${name}, which answers otherwise each time`);
      if (typeof fn !== "function") return this.refuse(`${name}, which is no method`);
      if (object === Object && ["keys", "entries", "values"].includes(name)) return this.cased(callback, facts, (held, known) => {
        if (recordLike(held)) return held.schema.value === NEVER ? [] : new Computed(this.written(() => builtin(name, [this.emit(held)])), array(name === "keys" ? rawString() : name === "values" ? settledLists(held.schema.value) : object_(placedEach([rawString(), settledLists(held.schema.value)]) as Any)));
        if (held === undefined || held === null) throw THROWN;
        this.inOrder(held);
        const entries = held instanceof Place ? this.entriesOf(held, known).filter(([, value]) => value !== undefined) : this.entriesOf(held, known);
        if (entries.some(([, value]) => value instanceof Choice && maybeUndefined(value))) return this.refuse("the keys of an object that turn on the state");
        return name === "entries" ? entries : entries.map(entry => entry[name === "keys" ? 0 : 1]);
      });
      if (object === Object && name === "fromEntries") return this.over(this.elementsOf(callback, facts), facts, (list, facts) => {
        if (this.listLike(list)) {
          const held = this.placed(list, facts), { element } = held.schema, value = element.kind === "array" ? element.element : element.shape?.[`${PLACE}1`];
          if (element === NEVER) return {};
          if (value === undefined || element.kind !== "array" && !isTuple(new Place(undefined, element))) return this.refuse("fromEntries of something else than a list of entries");
          this.library("keyedPlainly", [held], facts);
          return new Computed(this.written(() => builtin("fromEntries", [this.emit(held)])), { kind: "record", value: bare(value) });
        }
        if (!Array.isArray(list) || !list.every(entry => Array.isArray(entry) || isTuple(entry) || entry instanceof Place && entry.schema.kind === "array")) return this.refuse("fromEntries of something else than a list of entries");
        const entries = list.map((entry): [unknown, unknown] => [this.read(entry, 0, facts), this.read(entry, 1, facts)]);
        return entries.every(([key]) => typeof key === "string") ? Object.fromEntries(entries as [string, unknown][]) : entries.reduce<unknown>((made, [key, value]) => this.over(made, facts, (made, known) => this.put(made, key, value, known)), {});
      });
      if (object === Object && name === "groupBy" && args.some(holdsSymbol)) { this.grouping = true; return this.library("grouped", [this.elementsOf(callback, facts), args[1]], facts); }
      if (object === Object && name === "hasOwn") return this.over(args[1], facts, (key, known) => this.keyed(callback, key, known, false));
      if (written.has(fn) || fn[Symbol.for("chisel.lift")] !== undefined) return this.call(fn, args, facts);
      // Code whose source is not read is never run on a symbol, which it would take for a value of its own; these only move the elements about.
      if (holdsSymbol(object) && !(Array.isArray(object) && (["slice", "at", "toReversed"].includes(name) || (name === "concat" && args.every(Array.isArray))))) return this.refuse(`${name} of a list that holds values of the state`);
      const moved = (arg: unknown) => !(arg instanceof Choice || arg instanceof Unwritten || ((arg instanceof Place || arg instanceof Computed) && arg.schema.kind === "array"));
      if (args.some(holdsSymbol) && !(name === "concat" && Array.isArray(object) && args.every(moved))) return this.refuse(`${name}, whose source is not in sight, of what the state holds`);
      return native(() => fn.apply(object, args));
    });
  }

  // The methods of a list the library writes out: undefined where this one is read otherwise.
  private writtenOut(list: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): { readonly answer: unknown } | undefined {
    const [a, b] = args, many = args.length, element = this.listLike(list) ? list.schema.element as Any : undefined, run = (called: Library, ...given: unknown[]) => ({ answer: this.library(called, [list, ...given], facts) });
    if (element !== undefined && wrapped(element)) return undefined;
    const split = ["slice", "at", "with", "toSpliced"].includes(name) ? args.slice(0, name === "at" || name === "with" ? 1 : 2).findIndex(one => one instanceof Choice) : -1;
    if (split >= 0) return { answer: this.over(args[split], facts, (one, known) => this.method(list, name, args.with(split, one), known)) };
    const wholes = args.every(whole), fixed = Array.isArray(list);
    switch (name) {
      case "toSorted": {
        if (fixed && list.some(maybeUndefined)) return this.refuse("a list sorted that may hold undefined");
        if (a !== undefined) return run("sorted", a);
        if (fixed ? list.every(textual) : element.kind === "enum" || TYPES[element.kind] === "string" || element.kind === "literal" && typeof element.value === "string") return run("sorted", this.libraryOf("ordered"));
        return this.refuse("a list sorted with no comparison, which JavaScript orders as texts; write (a, b) => a - b");
      }
      case "indexOf": case "includes": if (many === 2 && whole(b) && (fixed ? !list.some(byIdentity) && !list.some(maybeUndefined) : PRIMITIVES.has(element.kind))) return run(name === "indexOf" ? "indexOfFrom" : "includesFrom", a, b); if (name === "includes") return undefined; return many !== 1 || !fixed || list.some(byIdentity) || list.some(maybeUndefined) ? undefined : run("indexOf", a);
      case "toReversed": return fixed ? { answer: list.toReversed() } : run("reversed");
      case "findLast": case "findLastIndex": return run(name, a);
      case "lastIndexOf": if (many !== 1 || (fixed ? list.some(byIdentity) : !PRIMITIVES.has(element.kind))) return undefined; return run(name, a);
      case "slice": {
        const from = a ?? 0;
        if (!whole(from) || b !== undefined && !whole(b) || [from, b].every(one => one === undefined || typeof one === "number")) return undefined;
        return run(name, from, b);
      }
      case "at": if (typeof a === "number" || !whole(a) || rangeOf(a)[0] >= 0 && !fixed) return undefined; return run(name, a);
      case "with": if (!whole(a) || many !== 2) return undefined; return run(name, a, b);
      case "toSpliced": if (!wholes && !args.slice(0, 2).every(whole) || many === 0) return undefined; return many === 1 ? run("cut", a) : run("spliced", a, b, args.slice(2));
      case "join": { const between = a === undefined ? "," : a; return textual(between) ? run("joined", between) : undefined; }
      case "reduceRight": return many === 2 ? run(name, a, b) : undefined;
      case "entries": case "keys": case "values": return many > 0 ? undefined : name === "values" ? { answer: list } : run(name === "entries" ? "counted" : "places");
      case "reduce": return many !== 1 || fixed ? undefined : run("reduced", a);
      case "flat": return many > 0 ? undefined : fixed ? { answer: list.reduce<unknown>((all, one) => this.together(all, one, facts), []) } : element.kind === "array" || isTuple(new Place(undefined, element)) ? { answer: this.ofList("flatMap", this.placed(list, facts), [this.libraryOf("itself")], facts) } : { answer: list };
      case FILLED: return many === 1 ? run("filled", a) : undefined;
      default: return undefined;
    }
  }
  private closureOver(fn: unknown): Closure {
    const node = ONE_BY_ONE.get(fn)!;
    return new Closure(node, { names: new Map([["asked", fn]]) }, { file: WRITTEN_OUT, line: 1, text: "one => asked(one)", root: node });
  }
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
        value = this.iterated(value, facts);
        if (value instanceof Computed && this.listLike(value)) value = this.placed(value, facts);
        if (value instanceof Characters) return this.refuse("the characters of a text, of which only how many there are is read");
        pattern.elements.forEach((element: Ast, index: number) => { if (element?.type === "RestElement") this.bindTo(element.argument, this.method(value, "slice", [index], facts), env, facts); else if (element !== null) this.bindTo(element, this.read(value, index, facts), env, facts); }); return;
      case "ObjectPattern": {
        const taken: unknown[] = [];
        // Of what is not there nothing is taken apart, whatever is asked of it.
        value = this.over(value, facts, held => { if (held === undefined || held === null) throw THROWN; return held; });
        for (const property of pattern.properties) {
          if (property.type === "RestElement" && taken.some(key => typeof key !== "string")) { this.bindTo(property.argument, this.over(value, facts, (held, known) => taken.reduce<unknown>((rest, key) => this.over(rest, known, (rest, known) => this.without(this.asRecord(rest, known), key, known)), held)), env, facts); continue; }
          if (property.type === "RestElement" && recordLike(value)) { this.bindTo(property.argument, taken.reduce<unknown>((rest, key) => this.over(rest, facts, (rest, known) => this.without(rest as Place, key, known)), value), env, facts); continue; }
          if (property.type === "RestElement") { this.bindTo(property.argument, this.cased(value, facts, (held, known) => keptOrder(Object.fromEntries(this.entriesOf(held, known).filter(([key, one]) => !taken.includes(key) && (one !== undefined || !(held instanceof Place)))), held)), env, facts); continue; }
          const key = property.computed ? this.eval(property.key, env, facts) : property.key.name ?? property.key.value;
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
        for (const item of node.declarations) { this.bindTo(item.id, item.init === null ? undefined : this.eval(item.init, inner, facts), inner, facts); }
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
      case "ForInStatement": case "ForOfStatement": {
        if (node.await || node.left.type !== "VariableDeclaration") return this.refuse("a loop that gives its elements to anything but a variable of its own");
        // `list.entries()` hands each element with its place.
        const { right } = node, counted = right.type === "CallExpression" && right.arguments.length === 0 && right.callee.type === "MemberExpression" && !right.callee.computed && right.callee.property.name === "entries" && right.callee.object.name !== "Object";
        if (node.type === "ForOfStatement") this.consumes(right);
        const given = this.eval(counted && node.type === "ForOfStatement" ? right.callee.object : right, env, facts);
        // The names `in` walks are those of the object itself: nothing a state or a source holds inherits one that is walked.
        const over = node.type === "ForOfStatement" ? given : this.over(given, facts, (one, known) => one === undefined || one === null ? [] : recordLike(one) || one instanceof Place && one.schema.kind === "object" || plainObject(one) && collectionOf(one) === undefined ? this.method(Object, "keys", [one], known) : this.refuse("a loop over the names of anything but an object")), mapped = counted && collectionOf(over) !== undefined;
        const list = mapped ? this.ofCollection(over, "entries", [], facts) : this.iterated(over, facts);
        const named = (one: unknown, index: unknown, known: Facts | undefined): Env => {
          const inside: Env = { names: new Map(), outer: env };
          this.bindTo(node.left.declarations[0].id, counted && !mapped ? [index, one] : one, inside, known);
          return inside;
        };
        this.at = node;
        return this.looped(list, counted && !mapped, node.body, named, facts, rest, out);
      }
      case "ForStatement": case "WhileStatement": case "DoWhileStatement": {
        const first: Env = { names: new Map(), outer: env };
        if (node.init?.type === "VariableDeclaration") { if (node.init.kind === "var") return this.refuse("a var in a loop; write let"); for (const item of node.init.declarations) this.bindTo(item.id, item.init === null ? undefined : this.eval(item.init, first, facts), first, facts); }
        else if (node.init) this.eval(node.init, first, facts);
        const leaves = leavesOf(node.body), onward = leaves.has("return") || leaves.has("break");
        // `open`: the turns so far whose end turned on the state.
        const turn = (names: Env, known: Facts | undefined, open = 0, sure = node.type === "DoWhileStatement"): unknown => {
          this.counted();
          this.at = node;
          const test = sure || !node.test ? true : this.settled(() => this.truth(this.eval(node.test, names, known), known));
          if (test === false) return rest(known);
          if (test !== true) {
            const over = names === first ? this.countedOver(node, first) : undefined;
            if (over === undefined) return open < UNROLLED ? this.branch(test, known, inside => turned(names, inside, open + 1), rest) : this.refuse(`a loop whose end turns on the state, which nothing says comes within ${UNROLLED} turns; write for … of, or hold what it counts to a smaller range`);
            const cell = this.cellOf(first, over.root), held = cell && this.store.get(cell);
            const named = (_: unknown, index: unknown): Env => cell !== undefined && this.store.get(cell) !== held ? this.refuse(`${over.root}, which the loop over it changes`) : { names: new Map([[over.name, index]]), outer: env };
            const list = this.eval(over.list, first, known);
            this.at = node;
            return this.looped(list, true, node.body, named, known, rest, out);
          }
          return turned(names, known, open);
        };
        const turned = (names: Env, known: Facts | undefined, open: number): unknown => {
          // Each turn has variables of its own, which a function made in it keeps.
          const next = (known: Facts | undefined): unknown => {
            const own: Env = { names: new Map(), outer: env };
            for (const [name, held] of names.names) { const cell = new Cell(); if (held instanceof Cell) { this.give(cell, this.store.get(held)); own.names.set(name, cell); } else own.names.set(name, held); }
            if (node.update) this.eval(node.update, own, known);
            return turn(own, known, open, false);
          };
          if (onward) return this.run([node.body], 0, names, known, next, { ...out, next, leave: known => rest(known) });
          this.run([node.body], 0, names, known, nothing, { ...out, next: nothing });
          return next(known);
        };
        return turn(first, facts);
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
  // The calls whose answer is read whole where it is given, so that an iterator is the list of what it hands out.
  private readonly consumed = new WeakSet<Ast>();
  private consumes(node: Ast | undefined): void { while (node !== undefined && AROUND.has(node.type)) node = node.expression as Ast; if (node !== undefined) this.consumed.add(node); }
  private evaluated(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const read = (child: Ast, known = facts) => this.eval(child, env, known);
    switch (node.type) {
      case "Literal": return typeof node.value === "string" && RESERVED.test(node.value) ? this.refuse(`the name ${node.value}, which the reader gives to what it makes`) : node.regex ? new RegExp(node.regex.pattern, node.regex.flags) : node.bigint ? BigInt(node.bigint) : node.value;
      case "Identifier": return this.lookup(env, node.name);
      case "TSNonNullExpression": case "ParenthesizedExpression": case "TSAsExpression": case "TSSatisfiesExpression": case "TSInstantiationExpression": return read(node.expression);
      case "ChainExpression": return this.over(read(node.expression), facts, value => value === SKIPPED ? undefined : value);
      case "ArrowFunctionExpression": case "FunctionExpression": return new Closure(node, env, this.where);
      case "TemplateLiteral": return node.quasis.reduce((text: unknown, quasi: Ast, index: number) => {
        const next = text === "" ? quasi.value.cooked : quasi.value.cooked === "" ? text : this.binary("+", text, quasi.value.cooked, facts);
        const held = node.expressions[index];
        return held === undefined ? next : this.binary("+", next, this.textOf(read(held), facts), facts);
      }, "");
      case "ArrayExpression": return this.list(node, env, facts);
      case "ObjectExpression": return this.object(node.properties, 0, {}, env, facts);
      case "UnaryExpression":
        if (node.operator === "!") return this.not(read(node.argument), facts);
        if (node.operator === "-") return this.over(read(node.argument), facts, (value, known) => typeof value === "number" || typeof value === "bigint" ? -value : this.binary("*", value, -1, known));
        if (node.operator === "typeof") return this.over(read(node.argument), facts, value => value instanceof Closure ? "function" : value instanceof Unwritten ? value.there ?? "string" : value instanceof Numerator ? "bigint"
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
        const made = read(node.callee);
        if (["Set", "Map"].includes(node.callee.name) && made !== (globalThis as Any)[node.callee.name]) return this.refuse(`a class of the program named ${node.callee.name as string}`);
        if (made === Set || made === Map) this.consumes(node.arguments[0]);
        const args = node.arguments.map((arg: Ast) => read(arg)) as unknown[];
        if ((made === Set || made === Map) && args.length <= 1) return this.collected(made, args[0], facts);
        if (typeof made === "function" && typeof (made as Any).isDecimal === "function" && args.length === 1 && whole(args[0]) && symbolic(args[0])) return new Computed(this.written(() => round(this.emit(args[0]) as Any, 0, "floor")), { kind: "decimal", scale: 0 });
        if (typeof made !== "function" || made === Date && args.length === 0) return this.refuse("a value made by new that is not the same each time");
        return [made, ...args].some(holdsSymbol) ? this.refuse("a value made by new of what the state holds") : native(() => Reflect.construct(made, args) as unknown);
      }
      case "AssignmentExpression": case "UpdateExpression": return this.assigned(node, env, facts);
      case "CallExpression": {
        const { callee } = node;
        if (callee.name === "structuredClone" && read(callee) !== structuredClone) return this.refuse("a function of the program named structuredClone");
        // The arguments whose owner changes them later, by their places.
        const lent = (node.arguments as Ast[]).flatMap((arg, index) => arg.type === "Identifier" && (this.changes().lends.has(arg) || this.lentTo(env, arg.name)) ? [index] : []);
        if (lent.length > 0 && node.arguments.some((arg: Ast) => arg.type === "SpreadElement")) return this.refuse("a list spread into a call beside what is changed in place later");
        const lending = (run: () => unknown): unknown => {
          this.lending = lent.length > 0 ? lent : undefined;
          const answer = run();
          return this.lending === undefined ? answer : this.refuse("what is changed in place later, handed to a function that may keep it");
        };
        // What these ask an iterator for they ask one element after another, as of a list; the iterator hands no list on to the function.
        if (callee.type === "MemberExpression" && !callee.computed && ["some", "every", "find", "forEach", "reduce"].includes(callee.property.name) && isFunction(node.arguments[0] ?? node) && node.arguments[0].params.length <= (callee.property.name === "reduce" ? 3 : 2) && node.arguments[0].params.every((param: Ast) => param.type !== "RestElement")) this.consumes(callee.object);
        const args = (known: Facts | undefined, spread = callee.type === "MemberExpression" && callee.object.name === "Math") => node.arguments.flatMap((arg: Ast) => {
          if (arg.type !== "SpreadElement") return [read(arg, known)];
          this.consumes(arg.argument);
          const held = this.iterated(read(arg.argument, known), known);
          return Array.isArray(held) ? held as unknown[] : spread && !(held instanceof Characters) ? [new Spread(held)] : this.refuse("a list of the state spread into a call");
        });
        if (callee.type === "MemberExpression" && !callee.computed && IN_PLACE.has(callee.property.name) && newly(callee.object)) {
          // A list made on the spot is no one else's, so what is changed is what is answered.
          const how = ({ sort: "toSorted", reverse: "toReversed", fill: FILLED } as Record<string, string>)[callee.property.name as string];
          if (how === undefined) return this.refuse(`${callee.property.name} of a list nothing names`);
          return this.method(read(callee.object), how, args(facts), facts);
        }
        if (KEPT.has(callee.property?.name) && !callee.computed && callee.object.type === "Identifier" && this.keepsIn(this.cellOf(env, callee.object.name))) return this.grown(callee.object.name, callee.property.name, this.standingStill(callee.object.name, env, () => args(facts)), env, facts);
        if (IN_PLACE.has(callee.property?.name) && !callee.computed && callee.object.type === "Identifier" && this.listIn(this.cellOf(env, callee.object.name))) {
          if (lent.length > 0) return this.refuse("what is changed in place later, put into a list that holds it");
          return this.grown(callee.object.name, callee.property.name, this.standingStill(callee.object.name, env, () => args(facts, ["push", "unshift"].includes(callee.property.name as string))), env, facts);
        }
        if (callee.type === "MemberExpression") return this.over(this.gathered(read(callee.object), facts), facts, (object, known) => {
          if (object === SKIPPED || ((object === undefined || object === null) && callee.optional)) return SKIPPED;
          if (node.optional) return this.refuse("a method that may not be there");
          const name = callee.computed ? this.eval(callee.property, env, known) : callee.property.name;
          if (typeof name !== "string") return this.refuse("a method whose name is computed from the state");
          // What a reduce begins from is handed on as what is carried, and is the answer where there is nothing to walk.
          if (name === "reduce" && lent.includes(1)) return this.refuse("what is changed in place later, handed to a reduce that may answer it");
          if (ITERATORS.has(name) && !this.consumed.has(node) && (Array.isArray(object) || this.listLike(object) || collectionOf(object) !== undefined || object instanceof Set || object instanceof Map)) return this.refuse(`what ${name} answers, read but once and as the list then is, anywhere but where it is spread, walked by a loop or made a list, a Set or a Map`);
          if (object === Array && name === "from" || object === Object && name === "fromEntries") this.consumes(node.arguments[0]);
          const given = args(known);
          // A function written in the call was held to this where it stands; one with a name is known only here.
          if (callee.object.type === "Identifier" && this.cellOf(env, callee.object.name) !== undefined && node.arguments[0] !== undefined && !isFunction(node.arguments[0])) {
            const params = this.closureOf(given[0])?.node.params as Ast[] | undefined;
            if (params !== undefined && (params.length > (name === "reduce" ? 3 : 2) || params.some(param => param.type === "RestElement"))) return this.refuse("what is changed in place, handed to a function that may keep it");
          }
          return lending(() => this.method(object, name, given, known));
        });
        return this.over(read(callee), facts, (fn, known) => fn === SKIPPED || ((fn === undefined || fn === null) && node.optional) ? SKIPPED : ((given: unknown[]) => lending(() => this.call(fn, given, known)))(args(known)));
      }
      default: return this.refuse(`a ${node.type}`);
    }
  }
  private object(properties: readonly Ast[], from: number, written: unknown, env: Env, facts: Facts | undefined, given?: unknown): unknown {
    const property = properties[from];
    if (property === undefined) return written;
    const built = written as Record<string, unknown>;
    if (property.type === "SpreadElement") return this.cased(this.eval(property.argument, env, facts), facts, (value, known) => {
      if (recordLike(value) || recordLike(written) && value !== undefined) return this.object(properties, from + 1, this.beside(written, value, known), env, known);
      if (recordLike(written)) return this.object(properties, from + 1, written, env, known);
      const next = keptOrder({ ...built }, built, value);
      if (value instanceof Closure) return this.refuse("a function spread into an object");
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
    const key = given ?? (property.computed ? this.eval(property.key, env, facts) : typeof property.key.value === "number" && this.where.file === WRITTEN_OUT ? `${PLACE}${property.key.value as number}` : property.key.name ?? String(property.key.value));
    if (key instanceof Choice) return this.over(key, facts, (key, known) => this.object(properties, from, written, env, known, key));
    if (!recordLike(written) && Object.keys(built).length > 0 && this.numeral(key) !== undefined) return this.spelled(key, facts, (key, known) => this.object(properties, from, written, env, known, key));
    if (key === "__proto__") return this.refuse("a key that gives an object its prototype");
    if (typeof key === "string" && RESERVED.test(key) && this.where.file !== WRITTEN_OUT) return this.refuse(`a field named ${key}, which the reader gives to what it makes`);
    const value = this.eval(property.value, env, facts);
    if (recordLike(written)) return this.over(this.put(written, key, value, facts), facts, (next, known) => this.object(properties, from + 1, next, env, known));
    if (key instanceof Place && key.schema.kind === "enum" && key.schema.values.length <= NAMED && Object.keys(built).length > 0) {
      const names = key.schema.values as string[];
      // Where each of them is a field already, each holds its own choice; otherwise the object is one for each.
      if (names.every(name => Object.hasOwn(built, name))) return this.object(properties, from + 1, keptOrder({ ...built, ...Object.fromEntries(names.map(name => [name, this.either(this.compared("==", key, name, facts), facts, () => value, () => built[name])])) }, built), env, facts);
      return this.eachOf(key, facts, (name, known) => this.object(properties, from + 1, keptOrder({ ...built, [name]: value }, built), env, known));
    }
    if (typeof key !== "string") return this.over(this.put(written, key, value, facts), facts, (next, known) => this.object(properties, from + 1, next, env, known));
    return this.object(properties, from + 1, keptOrder({ ...built, [key]: value }, built), env, facts);
  }
  private list(node: Ast, env: Env, facts: Facts | undefined): unknown {
    let built: unknown = [];
    for (const element of node.elements) {
      if (element === null) return this.refuse("a list with a place left empty, which its methods pass over; write undefined");
      if (element.type === "SpreadElement") this.consumes(element.argument);
      const value = this.eval(element.type === "SpreadElement" ? element.argument : element, env, facts);
      if (built instanceof Characters) return this.refuse("the characters of a text put into a list with others");
      built = element.type === "SpreadElement" ? this.spread(built, value, facts) : this.over(built, facts, (list, known) => this.appended(list, value, known));
    }
    return built;
  }
}
// The functions of JavaScript that read of what a list hands them no more than the element.
const ONE_BY_ONE = new Map<unknown, Ast>([String, Number, Number.isInteger, Number.isSafeInteger, Number.isFinite, Number.isNaN, Array.isArray, Math.abs, Math.sign, Math.floor, Math.ceil, Math.round, Math.trunc].map(fn => [fn, (parseSync("one.ts", "one => asked(one)").program as Any).body[0].expression as Ast]));
const ASKING = new Set([...WALKS, "findLast", "findLastIndex"]);
// Those read as methods of what holds them, whatever name the source calls them by, and those that answer by their arguments alone.
const HOMES = new Map<unknown, readonly [object, string]>([...["isInteger", "isSafeInteger", "isFinite", "isNaN"].map(name => [(Number as Any)[name], [Number, name]] as const), ...["abs", "sign", "floor", "ceil", "round", "trunc", "max", "min", "pow"].map(name => [(Math as Any)[name], [Math, name]] as const), [Array.isArray, [Array, "isArray"]]]);
const PURE = new Set<unknown>([parseInt, parseFloat, isNaN, isFinite, Math.sqrt, Math.cbrt, Math.hypot, Math.log2, Math.log10]);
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
interface Changes { readonly names: ReadonlySet<string>; readonly shared: ReadonlyMap<string, string>; readonly lends: ReadonlySet<Ast>; readonly uses: ReadonlyMap<string, readonly Standing[]>; readonly declared: ReadonlyMap<string, readonly Standing[]> }
interface Standing { readonly node: Ast; readonly above: readonly Ast[] }
const changed = new WeakMap<object, Changes>();
const NO_CHANGES: Changes = { names: new Set(), shared: new Map(), lends: new Set(), uses: new Map(), declared: new Map() };
// Methods that read a list and keep nothing of it but its elements.
const READING = new Set(["at", "every", "some", "filter", "find", "findIndex", "findLast", "findLastIndex", "map", "flatMap", "reduce", "includes", "indexOf", "lastIndexOf", "slice", "concat", "join", "forEach", "entries", "keys", "values", "has", "get", "flat", "toSorted", "toReversed", "toSpliced", "with"]);
function changesOf(root: Ast | undefined, namesOnly = false): Changes {
  if (root === undefined) return NO_CHANGES;
  const known = changed.get(root);
  if (known !== undefined) return known;
  const names = new Set<string>(), inPlace = new Map<string, Standing[]>(), uses = new Map<string, Standing[]>(), declared = new Map<string, Standing[]>(), lends = new Set<Ast>();
  const keeping: { readonly name: string; readonly at: Standing }[] = [], collections = new Set<string>();
  const note = (to: Map<string, Standing[]>, name: string, at: Standing) => { to.set(name, [...to.get(name) ?? [], at]); };
  const visit = (node: Ast, above: readonly Ast[]): void => {
    if (node.type.startsWith("TS") && !["TSAsExpression", "TSNonNullExpression", "TSSatisfiesExpression", "TSInstantiationExpression"].includes(node.type)) return;
    const at = { node, above }, parent = above.at(-1);
    const changedIn = (target: Ast): void => { if (target.type === "MemberExpression" && target.object.type === "Identifier") { names.add(target.object.name); note(inPlace, target.object.name, at); } else for (const name of namesIn(target)) names.add(name); };
    if (node.type === "AssignmentExpression") changedIn(node.left);
    if (node.type === "UpdateExpression" || node.type === "UnaryExpression" && node.operator === "delete") changedIn(node.argument);
    if (node.type === "CallExpression" && node.callee.type === "MemberExpression" && !node.callee.computed && IN_PLACE.has(node.callee.property.name)) changedIn(node.callee);
    if (node.type === "CallExpression" && node.callee.type === "MemberExpression" && !node.callee.computed && KEPT.has(node.callee.property.name) && node.callee.object.type === "Identifier") keeping.push({ name: node.callee.object.name, at });
    if (node.type === "VariableDeclarator" && node.id.type === "Identifier" && node.init?.type === "NewExpression" && ["Set", "Map"].includes(node.init.callee.name)) collections.add(node.id.name);
    if (node.type === "VariableDeclarator") for (const name of namesIn(node.id)) note(declared, name, at);
    if (isFunction(node)) { for (const param of node.params) for (const name of namesIn(param)) note(declared, name, at); if (node.id) note(declared, node.id.name, at); }
    if (node.type === "Identifier" && !(parent?.type === "MemberExpression" && parent.property === node && !parent.computed) && !(parent?.type === "Property" && parent.key === node && !parent.computed && !parent.shorthand)) note(uses, node.name, at);
    for (const child of childrenOf(node)) visit(child, [...above, node]);
  };
  visit(root, []);
  for (const { name, at } of keeping) if (collections.has(name)) { names.add(name); note(inPlace, name, at); }
  const shared = new Map<string, string>();
  if (!namesOnly) for (const [name, changes] of inPlace) { const why = sharedBy(name, changes, uses.get(name) ?? [], declared.get(name) ?? [], lends); if (why !== undefined) shared.set(name, why); }
  const made = { names, shared, lends, uses, declared };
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
    if (IN_PLACE.has(method!) || KEPT.has(method!)) return true;
    return method !== undefined && READING.has(method) && (over.arguments as Ast[]).every(arg => !isFunction(arg) || arg.params.length <= (method === "reduce" ? 3 : 2) && arg.params.every((param: Ast) => param.type !== "RestElement")) ? { method, call: over } : false;
  }
  return parent.type === "SpreadElement" || parent.type === "BinaryExpression" && parent.operator === "in" && parent.right === node || parent.type === "VariableDeclarator" && parent.init === node && parent.id.type !== "Identifier" || parent.type === "ForOfStatement" && parent.right === node;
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
// A list or an object made where it stands, which nothing else holds. What a method answers is a list of its own where it is a method of a list or a text, which is asked when it is called.
const newly = (value: Ast): boolean => ["ArrayExpression", "ObjectExpression"].includes(value.type) || ["TSAsExpression", "TSSatisfiesExpression", "TSNonNullExpression", "ParenthesizedExpression"].includes(value.type) && newly(value.expression)
  || value.type === "NewExpression" && ["Set", "Map"].includes(value.callee.name)
  || value.type === "CallExpression" && (value.callee.name === "structuredClone" || value.callee.type === "MemberExpression" && !value.callee.computed && ANEW.has(value.callee.property.name));
// The value a variable holds is its own while it was made for it (`[]`, `{ … }`) and nothing else was handed it before the last time it is changed.
function sharedBy(name: string, changes: readonly Standing[], uses: readonly Standing[], declared: readonly Standing[], lends: Set<Ast>): string | undefined {
  const fresh = (value: Ast | null): boolean => value !== null && newly(value);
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
  if (value instanceof Computed && value.schema.composed) return rawString();
  if (value instanceof Computed && value.schema.kind === "integer") return ranged(rangeOf(value));
  if (value instanceof Place || value instanceof Computed) return tight(value.schema);
  if (isBoolean(value)) return boolean();
  if (typeof value === "string") return value === value.normalize("NFC") ? literal(value) : rawString();
  if (typeof value === "number") return !Number.isFinite(value) ? refuse(`${value} carried in a walk`) : Number.isSafeInteger(value) ? ranged([value, value]) : number();
  if (typeof value === "bigint") return int64();
  if (isDecimal(value)) return decimal();
  const moment = temporalKindOf(value);
  if (moment !== undefined) return BARE[moment]!();
  if (isRational(value)) return rationals();
  if (Array.isArray(value)) return listOf(value.map(item => schemaOf(item, refuse)).reduce((a, b) => joined(a, b, refuse), NEVER), refuse);
  if (plainObject(value) && Object.getPrototypeOf(value) === Object.prototype) return mixed(object(Object.fromEntries(Object.entries(value).map(([key, held]) => { const schema = schemaOf(held, refuse); return [key, key.startsWith("$") ? refuse(`a field named ${key} in what is worked out from a list`) : schema === ABSENT ? refuse("a field written as undefined in what is worked out from a list") : schema]; })) as Any), UNORDERED.has(value));
  return refuse("a value computed from a list, of a kind that is not read");
}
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
// Without what bounds it: an accumulator may pass what the list it began from was held to.
function bare(schema: Any, whole: (schema: Any) => Any = () => int()): Any {
  switch (schema.kind) {
    case "integer": return whole(schema);
    case "number": return number();
    case "string": return string();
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
// What a schema takes, its bounds with it: a field two cases of a sum declare stands at one place, and what is read of it there is read under the schema of its case.
const boundKeys = new WeakMap<object, string>();
const boundKey = (schema: Any): string => {
  let key = boundKeys.get(schema);
  if (key === undefined) boundKeys.set(schema, key = JSON.stringify([shapeKey(schema), ...[...partsOf(schema)].map(part => ((part.invariants ?? []) as Rule[]).map(keyOf))]));
  return key;
};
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
    case "integer": return TIGHT.has(schema) ? `integer ${rangeOf(new Place(undefined, schema)).join("..")}` : "integer";
    case "number": case "string": case "boolean": return schema.kind;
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
  if ([a, b].every(one => one.kind === "string" || one.kind === "rawString" || texts(one) !== undefined)) return [a, b].some(one => one.kind === "rawString") ? rawString() : string();
  if (a.kind === "integer" && b.kind === "integer") { const [[low, high], [from, to]] = [a, b].map(one => rangeOf(new Place(undefined, one))) as [Range, Range]; return ranged([Math.min(low, from), Math.max(high, to)]); }
  if (NUMBERS.has(a.kind) && NUMBERS.has(b.kind)) return number();
  if (a.kind === "array" && b.kind === "array") return listOf(joined(a.element, b.element, refuse), refuse);
  if (a.kind === "object" && b.kind === "object") return mixed(object(Object.fromEntries([...new Set([...Object.keys(a.shape), ...Object.keys(b.shape)])].map(key => [key, a.shape[key] === undefined ? lacked(b.shape[key]) : b.shape[key] === undefined ? lacked(a.shape[key]) : joined(a.shape[key], b.shape[key], refuse)])) as Any), MIXED.has(a) || MIXED.has(b) || !ordered(a.shape, b.shape));
  if (a.kind === "decimal" && b.kind === "decimal") return decimal(a.scale === undefined || b.scale === undefined ? undefined : Math.max(a.scale, b.scale));
  // An object written to by a name of the state is a record with the entries it had.
  for (const [empty, other] of [[a, b], [b, a]]) if (empty.kind === "object" && other.kind === "record" && Object.values(empty.shape).every(held => !wrapped(held))) return record(Object.values(empty.shape as Record<string, Any>).reduce<Any>(
    (all: Any, held) => joined(all, bare(held), refuse), other.value));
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
const settledLists = (schema: Any): Any => !holdsNever(schema) && !holdsTight(schema) ? schema : TIGHT.has(schema) ? int() : schema === NEVER ? literal("never") : schema.kind === "array" ? array(settledLists(schema.element)) : schema.kind === "record" ? record(settledLists(schema.value)) : schema.kind === "optional" ? optional(settledLists(schema.schema), false)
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
  for (const { shape } of kinds) for (const key of Object.keys(shape ?? {})) if (RESERVED.test(key)) throw new Unread(`terms does not read a state or a command with a field named ${key}, which it gives to what it makes`);
  const sourced = (what: string, fn: unknown, by: Reader) => by.closureOf(fn) ?? (() => { throw new Unread(`The source of ${what} is not in sight: write it as a function (\`${what.split(" ").at(-1)}: state => …\`, not as a method \`${what.split(" ").at(-1)}(state) { … }\`), in a file the plugin of @toiroakr/chisel/source reads`); })();
  const answering = (by: Reader, fn: unknown, args: readonly unknown[], facts?: Facts, writes = false): unknown => { const answer = attempt(() => writes ? by.stepOf(by.call(fn, args, facts)) : by.call(fn, args, facts)); return answer === THROWN ? by.refuse("a function that answers nothing but an error") : answer; };
  const update = answering(updating, sourced("update", functions.update, updating), [updating.place(termOf("state"), machine.state), updating.place(termOf("command"), machine.command)], undefined, true);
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
