// Reads a machine written with values (`plain.ts`) as one written with terms: the source of each function is run on a state that stands for any state, both sides of a choice
// that turns on it are taken, and what comes out is the expression the analyses read. The value of every other name is the one the program holds, so constants, helpers and lists are what they are.
// What it does not read it refuses, saying where; it never guesses.
import { parseSync } from "vite";
import { deepEqual as deepSame } from "./equal.js";
import { rootTerm as termOf } from "./rule.js";
import { SpecificationError } from "./behavior.js";
import { registerAt } from "./at-term.js";
import { effect as writtenEffect, machine as writtenMachine, runMachineOutcomes } from "./machine.js";
import type { Machine } from "./machine.js";
import { reach, specifyMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { append, arithmetic, choose, concat } from "./model.js";
import { identityKey } from "./feasibility.js";
import { same as sameValues } from "./plain.js";
import { compare, conditionOf, describeRule, isTerm, termData } from "./rule.js";
import type { Rule, Term } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { enumOf } from "./schema.js";
import { isFunction, written } from "./source.js";
import type { Ast } from "./source.js";
import { checks, invariant, transition } from "./world.js";
import { simulateMachine } from "./simulate.js";

type Any = any; // eslint-disable-line @typescript-eslint/no-explicit-any
// A place of the state or the command, with the schema of what it holds (never an optional: that is a choice between the place and undefined).
class Place { constructor(readonly term: Any, readonly schema: Any) {} }
class Bool { constructor(readonly rule: Rule) {} }
// What an operation answers: `term` where a rule can read it.
class Computed { constructor(readonly expression: unknown, readonly schema: Any, readonly term?: Any) {} }
class Choice { constructor(readonly rule: Rule, readonly yes: unknown, readonly no: unknown) {} }
class Closure { constructor(readonly node: Ast, readonly env: Env, readonly file: string, readonly line: number) {} }
class Performed { constructor(readonly name: string, readonly state: unknown, readonly options: Record<string, unknown>) {} }
const THROWN = Symbol("thrown");
// A text no expression writes, refused only where the model answers it: the message of an error the model never throws is none.
class Unwritten { constructor(readonly refusal: Unread) {} }

export class Unread extends SpecificationError {}

interface Env { readonly names: Map<string, unknown>; readonly outer?: Env; readonly scope?: Readonly<Record<string, unknown>> }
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
const maybeUndefined = (value: unknown): boolean => value === undefined || (value instanceof Choice && [value.yes, value.no].some(maybeUndefined));
// Methods that change what they are called on: run once for both sides of a choice, they would answer for neither.
const CHANGING = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin", "set", "add", "delete", "clear", "assign", "defineProperty", "defineProperties", "setPrototypeOf", "next"]);

class Reader {
  // What the source would have thrown for: the model read here holds where these do.
  readonly assumed = new Map<string, Rule>();
  private at: Ast; private file = ""; private line = 1; private text = "";
  // The functions read, by their text; a mutant is read with one of them changed.
  constructor(readonly parsed = new Map<string, Ast>()) {}
  private assumes(facts: Facts | undefined, throws: Rule): void {
    const way: Rule[] = [throws];
    for (let fact = facts; fact !== undefined; fact = fact.next) way.unshift(fact.holds ? fact.rule : not(fact.rule));
    const rule = not(and(...way));
    this.assumed.set(keyOf(rule), rule);
  }
  private steps = 0;
  private readonly places = new Map<string, { file: string; line: number }>();
  standing(code: string): { file: string; line: number } { return this.places.get(code)!; }

  refuse(what: string): never { throw this.refusal(what); }
  private refusal(what: string): Unread {
    const line = this.line + this.text.slice(0, Math.max(0, (this.at?.start ?? 1) - 1)).split("\n").length - 1;
    return new Unread(`${this.file}:${line}: ${what}${this.at === undefined ? "" : ` (${this.text.slice(this.at.start - 1, this.at.end - 1).split("\n")[0]!.slice(0, 80)})`}`);
  }

  // Every operation is made on both sides of a choice, under what each side knows.
  over(value: unknown, facts: Facts | undefined, build: (value: unknown, facts: Facts | undefined) => unknown): unknown {
    if (value === THROWN) return THROWN;
    if (!(value instanceof Choice)) return build(value, facts);
    return this.either(value.rule, facts, known => this.over(value.yes, known, build), known => this.over(value.no, known, build));
  }
  private counted(): void { if (++this.steps > 200000) this.refuse("a function that takes more than 200000 steps to read"); }
  either(rule: Rule, facts: Facts | undefined, yes: (facts: Facts | undefined) => unknown, no: (facts: Facts | undefined) => unknown): unknown {
    const known = simplified(rule, facts);
    if (known === true) return yes(facts);
    if (known === false) return no(facts);
    this.counted();
    const a = yes(assume(facts, known, true)), b = no(assume(facts, known, false));
    if (a === THROWN && b !== THROWN) { this.assumes(facts, known); return b; }
    if (b === THROWN && a !== THROWN) { this.assumes(facts, not(known)); return a; }
    if (alike(a, b)) return a;
    if (isBoolean(a) && isBoolean(b)) return ruleIf(known, a, b);
    return new Choice(known, a, b);
  }
  truth(value: unknown, facts: Facts | undefined): unknown {
    return this.over(value, facts, value => {
      if (value instanceof Bool) return value;
      if (value instanceof Place || value instanceof Computed) {
        const { kind } = value.schema;
        if (NUMBERS.has(kind)) return new Bool(this.compared("!=", value, 0));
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
    if (truth === THROWN) return THROWN;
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
  private compared(operator: Any, a: unknown, b: unknown): Rule {
    const left = this.operand(a), right = this.operand(b);
    if (!isTerm(left)) return compare(({ "<": ">", "<=": ">=", ">": "<", ">=": "<=" } as Any)[operator] ?? operator, right, left);
    return compare(operator, left, right);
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
    const read = this.place(place.term[key], schema);
    return wrapped(schema) ? this.either(conditionOf({ kind: "relation", relation: "hasKey", subject: place.term, other: key } as Rule), facts, () => read, () => undefined) : read;
  }
  read(object: unknown, key: unknown, facts: Facts | undefined): unknown {
    return this.over(object, facts, (object, facts) => this.over(key, facts, (key, facts) => {
      if (object === undefined || object === null) return THROWN;
      if (object instanceof Place) {
        const { schema, term } = object;
        if (schema.kind === "array") {
          if (wrapped(schema.element)) return this.refuse("a list whose elements may be left out");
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
      if (symbolic(object)) return this.refuse(`a field of what is computed`);
      if (symbolic(key)) {
        // A list or object written in the source, read at a place of the state: a choice among what it holds.
        if (!Array.isArray(object) && (key as Place).schema?.kind !== "enum" && (key as Place).schema?.kind !== "string") return this.refuse("a field whose name is no text");
        const entries = Array.isArray(object) ? [...object.entries()] : Object.entries(object as object);
        return entries.reduceRight<unknown>((rest, [name, value]) => { const rule = this.compared("==", key, name); return this.either(rule, facts, () => value, () => rest); }, undefined);
      }
      return (object as Any)[key as string];
    }));
  }
  private length(place: Place): Computed { const term = place.term.$length(); return new Computed(term, { kind: "integer" }, term); }

  // The fields of an object, each with what it holds; a field that may be left out holds a choice with undefined.
  private entriesOf(object: unknown, facts: Facts | undefined): [string, unknown][] {
    if (object === undefined || object === null) return [];
    if (object instanceof Place) {
      const found = this.shapeOf(object, facts) ?? this.refuse(`the fields of a ${object.schema.kind} whose case is not settled`);
      return [...found.tag === undefined ? [] : [[object.schema.discriminant, found.tag] as [string, unknown]], ...Object.keys(found.shape).filter(key => key !== object.schema.discriminant).map((key): [string, unknown] => [key, this.read(object, key, facts)])];
    }
    if (symbolic(object)) return this.refuse("the fields of what is computed");
    return Object.entries(object as object);
  }

  same(a: unknown, b: unknown, facts: Facts | undefined): unknown {
    return this.over(a, facts, (a, facts) => this.over(b, facts, (b, facts) => {
      if (!holdsSymbol(a) && !holdsSymbol(b)) return sameValues(a, b);
      if (a === undefined || b === undefined || a === null || b === null) return a === b;
      if (isBoolean(a) || isBoolean(b)) return isBoolean(a) && isBoolean(b) ? this.sameBooleans(a, b) : false;
      if (a instanceof Place && b instanceof Place) return new Bool(compare("==", a.term, b.term));
      const list = (value: unknown) => Array.isArray(value) || (value instanceof Place && value.schema.kind === "array");
      if (list(a) || list(b)) return Array.isArray(a) && Array.isArray(b)
        ? a.length === b.length && this.every(a.map((item, index) => (known: Facts | undefined) => this.same(item, (b as unknown[])[index], known)), facts) : this.refuse("a list compared with one of the state");
      if (this.objectLike(a) && this.objectLike(b)) return this.cased(a, facts, (a, facts) => this.cased(b, facts, (b, facts) => {
        const [left, right] = [new Map(this.entriesOf(a, facts)), new Map(this.entriesOf(b, facts))];
        return this.every([...new Set([...left.keys(), ...right.keys()])].map(key => known => this.same(left.get(key), right.get(key), known)), facts);
      }));
      return new Bool(this.compared("==", a, b));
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
      if (byIdentity(a) || byIdentity(b)) {
        if (a === undefined || b === undefined || a === null || b === null) return false;
        if (!holdsSymbol(a) && !holdsSymbol(b)) return a === b;
        return this.refuse("=== compares two objects by identity; write same(a, b)");
      }
      return this.same(a, b, facts);
    }));
  }
  private binary(operator: string, a: unknown, b: unknown, facts: Facts | undefined): unknown {
    if (operator === "===" || operator === "!==") return this.over(this.strictly(a, b, facts), facts, equal => operator === "===" ? equal : equal instanceof Bool ? new Bool(not(equal.rule)) : !equal);
    if ((operator === "==" || operator === "!=") && b === null) return this.over(a, facts, value => (value === undefined || value === null) === (operator === "=="));
    if (operator === "in" && typeof a !== "string") return this.refuse("a key computed from the state");
    if (operator === "in") return this.cased(b, facts, (b, facts) => plainObject(b) || Array.isArray(b) ? maybeUndefined((b as Any)[a as string]) && Object.hasOwn(b, a as string) ? this.refuse("whether an object written with undefined has the key") : (a as string) in b : new Map(this.entriesOf(b, facts)).has(a as string) ? this.over(this.read(b, a, facts), facts, value => value !== undefined) : false);
    return this.over(a, facts, (a, facts) => this.over(b, facts, b => {
      if (a instanceof Unwritten || b instanceof Unwritten) return a instanceof Unwritten ? a : b;
      if (!holdsSymbol(a) && !holdsSymbol(b)) return calculate(operator, a as Any, b as Any);
      const number = (value: unknown) => typeof value === "number" || ((value instanceof Place || value instanceof Computed) && NUMBERS.has(value.schema.kind));
      if (operator === "+" && [a, b].some(value => typeof value === "string" || ((value instanceof Place || value instanceof Computed) && ["string", "enum"].includes(value.schema.kind)))) {
        const text = (value: unknown) => typeof value === "string" || ((value instanceof Place || value instanceof Computed) && ["string", "enum"].includes(value.schema.kind));
        if (!text(a) || !text(b)) return new Unwritten(this.refusal("something else than a text written into a text"));
        return new Computed(concat(this.emit(a) as Any, this.emit(b) as Any), { kind: "string" });
      }
      if (["<", "<=", ">", ">="].includes(operator)) return number(a) && number(b) ? new Bool(this.compared(operator, a, b)) : this.refuse(`${operator} of anything but numbers`);
      const named = ({ "+": "add", "-": "subtract", "*": "multiply" } as Record<string, Any>)[operator];
      if (named === undefined || !number(a) || !number(b)) return this.refuse(`${operator} of these`);
      const [left, right] = [a instanceof Computed ? a.term : a instanceof Place ? a.term : a, b instanceof Computed ? b.term : b instanceof Place ? b.term : b] as Any[];
      const linear = left === undefined || right === undefined || operator === "*" ? undefined
        : isTerm(left) ? typeof right === "number" && !Number.isInteger(right) ? undefined : operator === "+" ? (left as Any).$plus(right) : (left as Any).$minus(right)
        : operator === "+" && Number.isInteger(left) ? (right as Any).$plus(left) : undefined;
      const whole = [a, b].every(value => typeof value === "number" ? Number.isInteger(value) : (value as Place).schema.kind === "integer");
      return new Computed(arithmetic(named, this.emit(a) as Any, this.emit(b) as Any), { kind: whole ? "integer" : "number" }, whole ? linear : undefined);
    }));
  }

  // What is handed to the machine: every choice is written where its values differ, a field that may be absent as a choice between the object with it and the object without.
  emit(value: unknown, facts?: Facts): unknown {
    const inside = (held: unknown, known = facts) => this.emit(held, known);
    // A choice settled by the ones around it is not written again.
    const either = (rule: Rule, yes: unknown, no: unknown): unknown => {
      const open = simplified(rule, facts);
      return typeof open === "boolean" ? inside(open ? yes : no) : choose(open as Any, inside(yes, assume(facts, open, true)) as Any, inside(no, assume(facts, open, false)) as Any);
    };
    if (value === THROWN) return this.refuse("nothing but an error is answered");
    if (value instanceof Choice) return either(value.rule, value.yes, value.no);
    if (value instanceof Place) return value.term;
    if (value instanceof Bool) { const rule = simplified(value.rule, facts) as Any; return typeof rule === "boolean" ? rule : rule.kind === "compare" && rule.operator === "==" && rule.right === true ? rule.left : rule; }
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
    let node = this.parsed.get(source.code);
    this.places.set(source.code, { file: source.file, line: source.line });
    if (node === undefined) this.parsed.set(source.code, node = Object.assign((parseSync("written.ts", `(${source.code})`).program as Any).body[0].expression, { source: source.code }));
    while (node.type === "ParenthesizedExpression") node = Object.assign(node.expression, { source: source.code });
    return new Closure(node, { names: new Map(), scope: source.scope }, source.file, source.line);
  }

  // `each(names, build)` and the like take a function: the values it is called with stay what they are.
  private handed(value: unknown, facts: Facts | undefined): unknown {
    return value instanceof Closure ? (...args: unknown[]) => this.call(value, args, facts) : value;
  }
  call(fn: unknown, args: readonly unknown[], facts: Facts | undefined): unknown {
    if (args.includes(THROWN)) return THROWN;
    this.counted();
    const lifted = typeof fn === "function" ? (fn as Any)[Symbol.for("chisel.lift")] as { name: string; names?: readonly string[] } | undefined : undefined;
    if (lifted !== undefined) return this.known(lifted, args, facts, fn);
    const closure = this.closureOf(fn);
    if (closure === undefined) {
      if (typeof fn !== "function") return this.refuse("a call of what is no function");
      if (!args.some(holdsSymbol)) return (fn as Any)(...args);
      return this.refuse(`a call of ${fn.name || "a function"}, whose source is not in sight`);
    }
    const { node } = closure;
    const env: Env = { names: new Map(), outer: closure.env };
    const kept = [this.at, this.file, this.line, this.text] as const;
    if (node.source !== undefined || closure.file !== this.file) { this.file = closure.file; this.line = closure.line; if (node.source !== undefined) this.text = node.source; }
    try {
      node.params.forEach((param: Ast, index: number) => param.type === "RestElement" ? this.bindTo(param.argument, args.slice(index), env, facts) : this.bindTo(param, args[index], env, facts));
      if (node.body.type !== "BlockStatement") return this.eval(node.body, env, facts);
      return this.run(node.body.body, 0, env, facts, () => undefined);
    } finally { [this.at, this.file, this.line, this.text] = kept; }
  }
  private known({ name, names = [] }: { name: string; names?: readonly string[] }, args: readonly unknown[], facts: Facts | undefined, fn: unknown): unknown {
    const [a, b, c] = args;
    if (name !== "effect" && !args.some(holdsSymbol)) return (fn as Any)(...args);
    const has = (set: unknown, key: string, known: Facts | undefined) => this.read(set, key, known);
    const members = (build: (key: string) => unknown) => Object.fromEntries(names.map(key => [key, build(key)]));
    switch (name) {
      case "same": return this.same(a, b, facts);
      case "keep": return this.over(a, facts, (from, known) => Object.fromEntries((b as string[]).map(key => [key, this.read(from, key, known)]).filter(([, held]) => held !== undefined)));
      case "effect": return new Performed(a as string, b, (c ?? {}) as Record<string, unknown>);
      case "set.union": return members(key => this.some(args.map(set => known => has(set, key, known)), facts));
      case "set.intersection": return members(key => this.every(args.map(set => known => has(set, key, known)), facts));
      case "set.difference": return members(key => this.every([known => has(a, key, known), known => this.not(has(b, key, known), known)], facts));
      case "set.isEmpty": return this.every(names.map(key => known => this.not(has(a, key, known), known)), facts);
      case "set.isSubset": return this.every(names.map(key => known => this.some([inside => this.not(has(a, key, inside), inside), inside => has(b, key, inside)], known)), facts);
      case "set.of": return members(key => this.some(args.map(held => known => this.same(held, key, known)), facts));
      // They hand each name to the function and put what it answers under it, so an answer that stands for any value is only carried.
      case "each": case "set.where": if (args.slice(0, -1).some(holdsSymbol)) return this.refuse(`${name} of names computed from the state`); return (fn as Any)(...args.map(arg => this.handed(arg, facts)));
      default: return this.refuse(`${name} of what the state holds`);
    }
  }
  private not(value: unknown, facts: Facts | undefined): unknown { return this.over(this.truth(value, facts), facts, truth => truth instanceof Bool ? new Bool(not(truth.rule)) : !truth); }

  private method(object: unknown, name: string, args: readonly unknown[], facts: Facts | undefined): unknown {
    return this.over(object, facts, (object, facts) => {
      if (object === undefined || object === null) return THROWN;
      const callback = args[0];
      if (object instanceof Place && object.schema.kind === "array") {
        const { element } = object.schema;
        if (wrapped(element)) return this.refuse("a list whose elements may be left out");
        if (name === "every" || name === "some") {
          const build = (item: Any) => { const answer = this.truth(this.call(callback, [this.place(item, element)], facts), facts); return answer instanceof Bool ? answer.rule : answer === true ? and() : answer === false ? or() : this.refuse("a condition of each element that is not true or false"); };
          return new Bool(object.term[name === "every" ? "$all" : "$any"](build));
        }
        if (name === "includes") return this.over(callback, facts, item => new Bool(conditionOf({ kind: "relation", relation: "includes", subject: object.term, other: this.operand(item) } as Rule)));
        if (name === "at" && typeof callback === "number" && callback < 0) return this.refuse("at of a negative index");
        if (name === "at") return this.read(object, callback, facts);
        return this.refuse(`${name} of a list the state holds`);
      }
      if (symbolic(object)) return this.refuse(`${name} of ${object instanceof Place ? `a ${object.schema.kind}` : "what is computed"}`);
      if (Array.isArray(object)) {
        const items = object.map((item, index) => (known: Facts | undefined) => this.call(callback, [item, index, object], known));
        if (name === "every") return this.every(items, facts);
        if (name === "some") return this.some(items, facts);
        if (name === "map") return items.map(item => item(facts));
        if (name === "flatMap") return items.flatMap(item => { const list = item(facts); return Array.isArray(list) ? list : this.refuse("a list whose length turns on the state"); });
        if (name === "find") return object.reduceRight<(known: Facts | undefined) => unknown>((rest, item, index) => known => this.branch(items[index]!(known), known, () => item, rest), () => undefined)(facts);
        if (name === "filter") return object.filter((_, index) => { const kept = this.truth(items[index]!(facts), facts); return typeof kept === "boolean" ? kept : this.refuse("a list whose length turns on the state"); });
        if (name === "reduce") return object.slice(args.length > 1 ? 0 : 1).reduce((sum, item, index) => this.call(callback, [sum, item, args.length > 1 ? index : index + 1], facts), args.length > 1 ? args[1] : object[0]);
        if (name === "includes") return this.some(object.map(item => known => this.strictly(item, callback, known)), facts);
      }
      const fn = (object as Any)[name];
      if (CHANGING.has(name) && !written.has(fn)) return this.refuse(`${name}, which changes a value in place`);
      if (object === Math && name === "random" || object === Date && name === "now") return this.refuse(`${name}, which answers otherwise each time`);
      if (typeof fn !== "function") return this.refuse(`${name}, which is no method`);
      if (object === Object && ["keys", "entries", "values"].includes(name)) return this.cased(callback, facts, (held, known) => {
        const entries = held instanceof Place ? this.entriesOf(held, known).filter(([, value]) => value !== undefined) : this.entriesOf(held, known);
        if (entries.some(([, value]) => value instanceof Choice && maybeUndefined(value))) return this.refuse("the keys of an object that turn on the state");
        return name === "entries" ? entries : entries.map(entry => entry[name === "keys" ? 0 : 1]);
      });
      if (object === Object && name === "fromEntries") return Array.isArray(callback) && callback.every(entry => Array.isArray(entry) && typeof entry[0] === "string") ? Object.fromEntries(callback) : this.refuse("fromEntries of keys computed from the state");
      if (object === Object && name === "hasOwn") return this.binary("in", args[1], callback, facts);
      if (object === Math && (name === "max" || name === "min") && args.some(holdsSymbol)) return args.reduce((left, right) => this.branch(this.binary(name === "max" ? ">=" : "<=", left, right, facts), facts, () => left, () => right));
      if (written.has(fn) || fn[Symbol.for("chisel.lift")] !== undefined) return this.call(fn, args, facts);
      // Code whose source is not read is never run on a symbol, which it would take for a value of its own; these only move the elements about.
      if (holdsSymbol(object) && !(Array.isArray(object) && (["slice", "at", "toReversed"].includes(name) || (name === "concat" && args.every(Array.isArray))))) return this.refuse(`${name} of a list that holds values of the state`);
      if (args.some(holdsSymbol) && name !== "concat") return this.refuse(`${name}, whose source is not in sight, of what the state holds`);
      return fn.apply(object, args);
    });
  }

  private bindTo(pattern: Ast, value: unknown, env: Env, facts: Facts | undefined): void {
    switch (pattern.type) {
      case "Identifier": env.names.set(pattern.name, value); return;
      case "AssignmentPattern": this.bindTo(pattern.left, this.over(value, facts, (held, known) => held === undefined ? this.eval(pattern.right, env, known) : held), env, facts); return;
      case "ArrayPattern": pattern.elements.forEach((element: Ast, index: number) => { if (element !== null) this.bindTo(element, this.read(value, index, facts), env, facts); }); return;
      case "ObjectPattern": {
        const taken: string[] = [];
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
  private run(statements: readonly Ast[], from: number, env: Env, facts: Facts | undefined, after: (facts: Facts | undefined) => unknown, leave?: (facts: Facts | undefined) => unknown): unknown {
    const node = statements[from];
    if (node === undefined) return after(facts);
    const rest = (known: Facts | undefined) => this.run(statements, from + 1, env, known, after, leave);
    this.at = node;
    switch (node.type) {
      case "ReturnStatement": return node.argument === null ? undefined : this.eval(node.argument, env, facts);
      case "ThrowStatement": return THROWN;
      case "BreakStatement": return leave === undefined || node.label !== null ? this.refuse("a break out of anything but a switch") : leave(facts);
      case "EmptyStatement": case "TSTypeAliasDeclaration": case "TSInterfaceDeclaration": return rest(facts);
      case "BlockStatement": return this.run(node.body, 0, { names: new Map(), outer: env }, facts, rest, leave);
      case "FunctionDeclaration": env.names.set(node.id.name, new Closure(node, env, this.file, this.line)); return rest(facts);
      case "VariableDeclaration": {
        if (node.kind !== "const" && node.declarations.some((item: Ast) => item.init === null)) return this.refuse("a variable given its value later");
        for (const item of node.declarations) { const value = this.eval(item.init, env, facts); if (value === THROWN) return THROWN; this.bindTo(item.id, value, env, facts); }
        return rest(facts);
      }
      case "IfStatement": return this.branch(this.eval(node.test, env, facts), facts, known => this.run([node.consequent], 0, env, known, rest, leave),
        known => node.alternate === null ? rest(known) : this.run([node.alternate], 0, env, known, rest, leave));
      case "SwitchStatement": {
        const on = this.eval(node.discriminant, env, facts), inside: Env = { names: new Map(), outer: env };
        const body = (index: number, known: Facts | undefined): unknown => this.run(node.cases.slice(index).flatMap((item: Ast) => item.consequent), 0, inside, known, rest, rest);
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
        return this.eval(node.expression, env, facts) === THROWN ? THROWN : rest(facts);
      default: return this.refuse(`a ${node.type}`);
    }
  }

  eval(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const outer = this.at;
    this.at = node;
    try { return this.evaluated(node, env, facts); } finally { this.at = outer; }
  }
  private evaluated(node: Ast, env: Env, facts: Facts | undefined): unknown {
    const read = (child: Ast, known = facts) => this.eval(child, env, known);
    switch (node.type) {
      case "Literal": return node.regex ? this.refuse("a regular expression") : node.bigint ? BigInt(node.bigint) : node.value;
      case "Identifier": return this.lookup(env, node.name);
      case "ParenthesizedExpression": case "TSAsExpression": case "TSNonNullExpression": case "TSSatisfiesExpression": case "TSInstantiationExpression": return read(node.expression);
      case "ChainExpression": return read(node.expression);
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
        if (node.operator === "void") return undefined;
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
        const object = read(node.object);
        const key = (known: Facts | undefined) => node.computed ? read(node.property, known) : node.property.name;
        return this.over(object, facts, (value, known) => (value === undefined || value === null) && (node.optional || skipped(node.object)) ? undefined : this.read(value, key(known), known));
      }
      case "CallExpression": {
        const { callee } = node;
        const args = (known: Facts | undefined) => node.arguments.flatMap((arg: Ast) => {
          if (arg.type !== "SpreadElement") return [read(arg, known)];
          const list = read(arg.argument, known);
          return Array.isArray(list) ? list : this.refuse("a list of the state spread into a call");
        });
        if (callee.type === "MemberExpression") return this.over(read(callee.object), facts, (object, known) => {
          if ((object === undefined || object === null) && (callee.optional || skipped(callee.object))) return undefined;
          const name = callee.computed ? this.eval(callee.property, env, known) : callee.property.name;
          if (typeof name !== "string") return this.refuse("a method whose name is computed from the state");
          return this.method(object, name, args(known), known);
        });
        return this.call(read(callee), args(facts), facts);
      }
      default: return this.refuse(`a ${node.type}`);
    }
  }
  private object(properties: readonly Ast[], from: number, built: Record<string, unknown>, env: Env, facts: Facts | undefined): unknown {
    const property = properties[from];
    if (property === undefined) return built;
    if (property.type === "SpreadElement") return this.cased(this.eval(property.argument, env, facts), facts, (value, known) => {
      const next = { ...built };
      for (const [key, held] of isBoolean(value) ? [] : this.entriesOf(value, known)) {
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
    const value = this.eval(property.value, env, facts);
    return value === THROWN ? THROWN : this.object(properties, from + 1, { ...built, [key]: value }, env, facts);
  }
  private list(node: Ast, env: Env, facts: Facts | undefined): unknown {
    let built: unknown = [];
    for (const element of node.elements) {
      const value = this.eval(element.type === "SpreadElement" ? element.argument : element, env, facts);
      if (value === THROWN) return THROWN;
      if (element.type !== "SpreadElement") { built = Array.isArray(built) ? [...built, value] : new Computed(append((built as Computed).expression as Any, this.emit(value) as Any), (built as Computed).schema); continue; }
      if (Array.isArray(value)) { if (!Array.isArray(built)) return this.refuse("a list spread after one of the state"); built = [...built, ...value]; continue; }
      if (value instanceof Place && value.schema.kind === "array" && Array.isArray(built) && built.length === 0) { built = new Computed(value.term, value.schema); continue; }
      return this.refuse("a list of the state spread after something else");
    }
    return built;
  }
}
// Whether the object of `a?.b.c` was skipped by the `?.` before it.
const skipped = (node: Ast): boolean => (node.type === "MemberExpression" && (node.optional || skipped(node.object))) || (node.type === "CallExpression" && (node.optional || skipped(node.callee)));
const calculate = (operator: string, a: Any, b: Any): unknown => {
  switch (operator) {
    case "+": return a + b; case "-": return a - b; case "*": return a * b; case "/": return a / b; case "%": return a % b; case "**": return a ** b;
    case "<": return a < b; case "<=": return a <= b; case ">": return a > b; case ">=": return a >= b;
    default: throw new Unread(`${operator} is not read`);
  }
};

// A condition under which a function of the model throws none of its errors.
export interface Assumption { readonly in: string; readonly holds: Rule; readonly condition: string }
export interface Lifted<State, Command> {
  readonly specification: MachineSpecification<State, Command>;
  // Where one of these fails the model as written stops with an error, and the one read here does not say so.
  readonly assumes: readonly Assumption[];
}
const WRITTEN = Symbol.for("chisel.written");
type Laws = Readonly<Record<string, (...values: Any[]) => unknown>>;

// The same specification, written with terms: what proves, translates and mutates a model reads this one.
export function terms<State, Command>(specification: MachineSpecification<State, Command>): Lifted<State, Command> {
  const read = lifted(specification, new Reader());
  // The two are run beside each other before the reading is used: a difference is a mistake of the reader, and no reading at all is better than a wrong one.
  const { traces = [] } = simulateMachine(specifyMachine(specification.machine), { runs: 200, steps: 10, seed: "terms", traces: 200 }) as { traces?: readonly { steps: readonly { before: Any; after: Any; command: Any }[] }[] };
  const discriminant = (specification.machine.command as Any).discriminant as string | undefined;
  for (const { steps } of traces) for (const { before, after, command } of steps) {
    const answers = (one: MachineSpecification<State, Command>): [string, () => unknown][] => [
      ["the update", () => runMachineOutcomes(one.machine, before, command)],
      ...one.invariants.map((item): [string, () => unknown] => [item.name, () => checks(item.holds, before)]),
      ...one.reaches.map((item): [string, () => unknown] => [item.name, () => checks(item.holds, before)]),
      ...one.transitions.map((item): [string, () => unknown] => [item.name, () => checks(item.holds, { before, after })]),
      ...one.terminal === undefined ? [] : [["terminal", () => checks(one.terminal, before)] as [string, () => unknown]],
      ...discriminant === undefined || !Object.hasOwn(one.requires, command[discriminant]) ? [] : [[`the precondition of ${command[discriminant]}`, () => checks((one.requires as Any)[command[discriminant]], { state: before, command })] as [string, () => unknown]],
    ];
    const ours = answers(read.specification);
    answers(specification).forEach(([what, run], index) => {
      let theirs: unknown;
      // Where the function throws there is no answer to hold the reading to: `assumes` says so.
      try { theirs = run(); } catch { return; }
      let mine: unknown;
      try { mine = ours[index]![1](); } catch (error) { mine = error; }
      if (!deepSame(mine, theirs)) throw new SpecificationError(`terms read ${what} of ${specification.machine.name} as something else than its function answers, from ${JSON.stringify(before)} by ${JSON.stringify(command)}: this is a mistake of the reader`);
    });
  }
  return read;
}
function lifted<State, Command>(specification: MachineSpecification<State, Command>, updating: Reader): Lifted<State, Command> {
  registerAt();
  const laws = (specification as Any)[WRITTEN], machine = specification.machine as Any, functions = machine[WRITTEN];
  if (laws === undefined || functions === undefined) throw new SpecificationError("terms takes a specification written with @toiroakr/chisel/plain");
  const readers: [string, Reader][] = [["update", updating]];
  const sourced = (what: string, fn: unknown, by: Reader) => by.closureOf(fn) ?? (() => { throw new Unread(`The source of ${what} is not in sight: run it with the plugin of @toiroakr/chisel/source`); })();
  const update = updating.call(sourced("update", functions.update, updating), [updating.place(termOf("state"), machine.state), updating.place(termOf("command"), machine.command)], undefined);
  const read = writtenMachine(machine.name, { state: machine.state, command: machine.command, initialFrom: { schema: machine.state }, update: () => updating.emit(update) } as Any) as Any;
  const { initialFrom: _starts, ...body } = read;
  const model = { ...body, initial: machine.initial, ...machine.initialFrom === undefined ? {} : { initialFrom: machine.initialFrom }, ...machine.description === undefined ? {} : { description: machine.description } };
  const law = (name: string, fn: unknown, tag?: string) => (...given: Any[]) => {
    const reader = new Reader();
    readers.push([name, reader]);
    // A precondition is asked of a command of its own case.
    const known = tag === undefined ? undefined : { key: identityKey(compare("==", given[1][machine.command.discriminant], tag)), holds: true, rule: compare("==", given[1][machine.command.discriminant], tag) };
    const answer = reader.truthful(name, reader.call(sourced(name, fn, reader), given.map((term, index) => reader.place(term, tag !== undefined && index === 1 ? machine.command : machine.state)), known));
    return typeof answer === "boolean" ? answer ? and() : or() : answer.rule;
  };
  const { invariants = {}, transitions = {}, reaches = {}, requires = {}, terminal, ...rest } = laws as { invariants?: Laws; transitions?: Laws; reaches?: Laws; requires?: Laws; terminal?: unknown };
  const asTerms = specifyMachine(model, {
    ...rest,
    invariants: Object.entries(invariants).map(([name, fn]) => invariant(name, law(name, fn) as Any)),
    transitions: Object.entries(transitions).map(([name, fn]) => transition(name, law(name, fn) as Any)),
    reaches: Object.entries(reaches).map(([name, fn]) => reach(name, law(name, fn) as Any)),
    requires: Object.fromEntries(Object.entries(requires).map(([tag, fn]) => [tag, law(`the precondition of ${tag}`, fn, tag)])),
    ...terminal === undefined ? {} : { terminal: law("terminal", terminal) },
  } as Any) as MachineSpecification<State, Command>;
  return { specification: asTerms, assumes: readers.flatMap(([name, reader]) => [...reader.assumed.values()].map(holds => ({ in: name, holds, condition: describeRule(holds) }))) };
}

export interface Mutant<State, Command> { readonly description: string; readonly specification: MachineSpecification<State, Command> }
const SWAPPED: Readonly<Record<string, string>> = { "===": "!==", "!==": "===", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "+": "-", "-": "+", "&&": "||", "||": "&&" };
// The mistakes made in the source of the update and of the functions it calls, one at a time, each worded by the line it stands on; the laws are the ones of the model.
export function* mutants<State, Command>(specification: MachineSpecification<State, Command>): Generator<Mutant<State, Command>> {
  const first = new Reader();
  lifted(specification, first);
  const places = new Map<string, { file: string; line: number }>();
  for (const [code] of first.parsed) places.set(code, first.standing(code));
  for (const [code, root] of first.parsed) {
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
    const { file, line } = places.get(code)!;
    for (const { node, what, change } of changes) {
      const reader = new Reader(new Map([...first.parsed, [code, copied(root, node, change)]]));
      const description = `${file}:${line + code.slice(0, node.start - 1).split("\n").length - 1}: ${what}`;
      let changed: Lifted<State, Command>;
      try { changed = lifted(specification, reader); } catch (error) { if (error instanceof SpecificationError) continue; throw error; }
      yield { description, specification: changed.specification };
    }
  }
}
