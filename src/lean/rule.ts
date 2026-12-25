import { compareText } from "../text.js";
import type { Operator, Rule } from "../rule.js";
import type { Built as Expression } from "../model.js";
import { join, negate } from "../truth.js";

export const TERM = Symbol.for("chisel.term");
const REGISTRY = Symbol.for("chisel.lean.1");
const INPUT = Symbol.for("chisel.input");

export interface Ref<T> {
  readonly [TERM]: unknown;
  readonly "~value"?: { bivariant(value: T): void }["bivariant"];
}
export type KeysOfEvery<T> = T extends unknown ? keyof T : never;
type ValueAt<T, K> = T extends unknown ? (K extends keyof T ? T[K] : never) : never;
export type CheckFields<T, Whole = T> = T & { readonly [K in keyof T]-?: CheckFields<ValueAt<Whole, K>> }
  & ([KeysOfEvery<T>] extends [keyof T] ? unknown : { readonly [K in KeysOfEvery<T>]-?: CheckFields<ValueAt<T, K>> });
export type Terms<T> = [T] extends [Date | bigint | string | number | boolean | null | undefined | readonly unknown[]]
  ? Ref<T>
  : [T] extends [object]
    ? { readonly [K in KeysOfEvery<T>]-?: Terms<Exclude<ValueAt<T, K>, undefined>> } & Ref<T>
    : Ref<T>;
export type Operand<T> = Ref<T> | T;

interface Position {
  readonly kind: "position";
  readonly path: readonly string[];
  readonly measure: string;
}
type Compile = (rule: Rule) => (scope: unknown) => boolean;
export interface Kind {
  readonly name: string;
  is(value: unknown): boolean;
  order(left: unknown, right: unknown): number;
  same(left: unknown, right: unknown): boolean;
}
interface Registry {
  readonly kinds: Record<string, Kind>;
  readonly rules: Record<string, (rule: never, compile: Compile) => (scope: unknown) => boolean>;
  readonly measures: Record<string, (value: unknown) => unknown>;
  readonly operations: Record<string, (node: never, left: never, right: never) => unknown>;
  readonly describers: Record<string, (rule: never, label: string) => string>;
  readonly operators: Partial<Record<Operator, (left: unknown, right: unknown) => boolean>>;
  readonly nodes: Record<string, (node: never, compile: (template: unknown) => (scope: unknown) => unknown) => (scope: unknown) => unknown>;
}
export const registry: Registry = ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= { kinds: {}, rules: {}, measures: {}, operators: {}, describers: {}, operations: {}, nodes: {} }) as Registry;

export function term(path: readonly string[] = [], measure = "value"): Ref<never> {
  const data: Position = { kind: "position", path, measure };
  return new Proxy({} as Ref<never>, {
    get: (_target, key) => key === TERM ? data : typeof key === "string" ? term([...path, key]) : undefined,
    has: (_target, key) => key === TERM,
  });
}

export const isTerm = (value: unknown): value is Ref<unknown> => typeof value === "object" && value !== null && TERM in value;

export function reader(operand: unknown): (scope: unknown) => unknown {
  if (!isTerm(operand)) return () => operand;
  const { path, measure } = operand[TERM] as Position;
  const measured = measure === "value" ? undefined : registry.measures[measure];
  return scope => {
    const value = path.length === 0 ? (scope as Record<symbol, unknown> | undefined)?.[INPUT] ?? scope : path.reduce<unknown>((at, key) => (at as Record<string, unknown> | undefined)?.[key], scope);
    return measured === undefined || value === undefined ? value : measured(value);
  };
}

export const registerKind = (kind: Kind): void => { registry.kinds[kind.name] = kind; };

const nameOf = (value: unknown): string => value === null ? "null" : typeof value === "object" ? value.constructor?.name ?? "object" : typeof value;
const kindOf = (left: unknown, right: unknown): Kind | undefined => Object.values(registry.kinds).find(kind => kind.is(left) || kind.is(right));
const unknownType = (verb: string, left: unknown, right: unknown): never => {
  throw new Error(`Cannot ${verb} ${nameOf(left)} against ${nameOf(right)}: register their type with registerKind, or import @toiroakr/chisel/decimal or @toiroakr/chisel/temporal`);
};

export function order(left: unknown, right: unknown): number {
  if (typeof left === "string" && typeof right === "string") return compareText(left, right);
  const [a, b] = [left, right].map(value => value instanceof Date ? value.getTime() : value) as [number, number];
  const plain = (value: unknown) => typeof value === "number" || typeof value === "bigint";
  if (plain(a) && plain(b) && (left instanceof Date) === (right instanceof Date)) return a < b ? -1 : a > b ? 1 : 0;
  return (kindOf(left, right) ?? unknownType("order", left, right)).order(left, right);
}

export function same(left: unknown, right: unknown): boolean {
  if (Object.is(left, right)) return true;
  if (typeof left !== "object" || typeof right !== "object" || left === null || right === null) return false;
  if (left instanceof Date || right instanceof Date) return left instanceof Date && right instanceof Date && left.getTime() === right.getTime();
  const kind = kindOf(left, right);
  if (kind !== undefined) return kind.same(left, right);
  const a = left as Record<string, unknown>, b = right as Record<string, unknown>;
  for (const value of [left, right]) if (!Array.isArray(value) && Object.getPrototypeOf(value) !== Object.prototype && Object.getPrototypeOf(value) !== null) unknownType("compare", left, right);
  if (Array.isArray(a) !== Array.isArray(b) || Object.keys(a).length !== Object.keys(b).length) return false;
  return Object.keys(a).every(key => Object.hasOwn(b, key) && same(a[key], b[key]));
}

type Test = (left: unknown, right: unknown) => boolean;

function compare(operator: Operator, test: Test, left: unknown, right: unknown): Rule {
  registry.operators[operator] = test;
  registry.rules.compare = (rule: Extract<Rule, { kind: "compare" }>) => {
    const [read, other, held] = [reader(rule.left), reader(rule.right), registry.operators[rule.operator]!];
    return scope => {
      const [a, b] = [read(scope), other(scope)];
      return a === undefined || b === undefined || held(a, b);
    };
  };
  const own = (operand: unknown) => operand instanceof Date ? new Date(operand) : operand;
  return Object.freeze({ kind: "compare", operator, left: own(left), right: own(right) }) as Rule;
}

export const lt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<", (a, b) => order(a, b) < 0, left, right);
export const lte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<=", (a, b) => order(a, b) <= 0, left, right);
export const gt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">", (a, b) => order(a, b) > 0, left, right);
export const gte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">=", (a, b) => order(a, b) >= 0, left, right);
export const eq = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("==", same, left, right);
export const ne = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("!=", (a, b) => !same(a, b), left, right);

const andOf = (rules: readonly Rule[]): Rule => {
  registry.describers.and = (rule: { rules: readonly Rule[] }, label) => `and(${rule.rules.map(part => describe(part, label)).join(", ")})`;
  registry.rules.and = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.every(part => part(scope));
  };
  return Object.freeze({ kind: "and", rules }) as Rule;
};
const orOf = (rules: readonly Rule[]): Rule => {
  registry.describers.or = (rule: { rules: readonly Rule[] }, label) => `or(${rule.rules.map(part => describe(part, label)).join(", ")})`;
  registry.rules.or = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.some(part => part(scope));
  };
  return Object.freeze({ kind: "or", rules }) as Rule;
};
const notOf = (rule: Rule): Rule => {
  registry.describers.not = (inner: { rule: Rule }, label) => `not(${describe(inner.rule, label)})`;
  registry.rules.not = (inner: { rule: Rule }, build) => {
    const part = build(inner.rule);
    return scope => !part(scope);
  };
  return Object.freeze({ kind: "not", rule }) as Rule;
};
const isConstant = (value: unknown): value is boolean => typeof value === "boolean";

// A choose between conditions is the condition `(c and p) or (not c and q)`; left as a node, no rule holds of it and a run takes the `no` branch without a word.
// The premise stands in both halves, so a chain of n holds 2^n comparisons: refused past 256, as is a branch that is no condition (a place included).
declare const CONDITION_CHOICE: unique symbol;
export type Choice<T extends Rule | boolean = Rule | boolean> = Expression<T> & { readonly [CONDITION_CHOICE]: true };
const sizes = new WeakMap<object, number>();
const nodeIn = (value: unknown) => typeof value === "object" && value !== null ? (value as Record<symbol, { kind: string; condition: Rule; yes: unknown; no: unknown } | undefined>)[Symbol.for("chisel.expression")] : undefined;
// Counted from the shape, once for each node: a rule made by not, and or or, or written by hand, holds as many comparisons as its parts do.
function sizeOf(value: unknown): number {
  if (typeof value === "boolean") return 0;
  if (typeof value !== "object" || value === null || TERM in value) return 1;
  const known = sizes.get(value);
  if (known !== undefined) return known;
  const node = nodeIn(value);
  const { kind } = value as { kind?: unknown };
  const size = node?.kind === "choose" ? 2 * sizeOf(node.condition) + sizeOf(node.yes) + sizeOf(node.no) + 1
    : node !== undefined ? 1
    : kind === "and" || kind === "or" ? (value as { rules: readonly unknown[] }).rules.reduce<number>((sum, part) => sum + sizeOf(part), 0)
    : kind === "not" ? sizeOf((value as { rule: unknown }).rule)
    : 1;
  sizes.set(value, size);
  return size;
}
export function ruleOf(value: unknown, inner?: boolean): boolean | Rule {
  const node = nodeIn(value);
  if (node?.kind === "choose") {
    const size = sizeOf(value);
    if (size > 256) throw new Error(`A choose as a condition is nested too deep (${size} comparisons, at most 256): write it with and and or`);
    const [premise, yes, no] = [node.condition, ruleOf(node.yes, true), ruleOf(node.no, true)];
    return or(and(premise, yes), and(not(premise), no));
  }
  if (inner && !isConstant(value) && (value === null || typeof value !== "object" || TERM in value || typeof (value as { kind?: unknown }).kind !== "string")) throw new Error("A choose as a condition must choose between conditions or booleans (write .$eq(true) for a place)");
  return value as boolean | Rule;
}

export function and(...rules: readonly Rule[]): Rule;
export function and(...values: readonly (boolean | Rule)[]): boolean | Rule;
export function and(...values: readonly (boolean | Rule | Choice)[]): boolean | Rule;
export function and(...given: readonly (boolean | Rule | Choice)[]): boolean | Rule {
  const values = given.map(value => ruleOf(value));
  return values.some(isConstant) ? join(false, values, andOf) : andOf(values as readonly Rule[]);
}
export function or(...rules: readonly Rule[]): Rule;
export function or(...values: readonly (boolean | Rule)[]): boolean | Rule;
export function or(...values: readonly (boolean | Rule | Choice)[]): boolean | Rule;
export function or(...given: readonly (boolean | Rule | Choice)[]): boolean | Rule {
  const values = given.map(value => ruleOf(value));
  return values.some(isConstant) ? join(true, values, orOf) : orOf(values as readonly Rule[]);
}
export function not(rule: Rule): Rule;
export function not(value: boolean | Rule): boolean | Rule;
export function not(value: boolean | Rule | Choice): boolean | Rule;
export function not(value: boolean | Rule | Choice): boolean | Rule {
  return negate(ruleOf(value), notOf);
}
export function implies(premise: Rule, conclusion: Rule): Rule;
export function implies(premise: boolean | Rule, conclusion: boolean | Rule): boolean | Rule;
export function implies(premise: boolean | Rule | Choice, conclusion: boolean | Rule | Choice): boolean | Rule;
export function implies(premise: boolean | Rule | Choice, conclusion: boolean | Rule | Choice): boolean | Rule {
  return or(not(premise), conclusion);
}
export function iff(left: Rule, right: Rule): Rule;
export function iff(left: boolean | Rule, right: boolean | Rule): boolean | Rule;
export function iff(left: boolean | Rule | Choice, right: boolean | Rule | Choice): boolean | Rule;
export function iff(left: boolean | Rule | Choice, right: boolean | Rule | Choice): boolean | Rule {
  return and(implies(left, right), implies(right, left));
}
export const ite = (condition: boolean | Rule | Choice, yes: boolean | Rule | Choice, no: boolean | Rule | Choice): boolean | Rule => or(and(condition, yes), and(not(condition), no));

export function length(of: Ref<unknown>): Ref<number> {
  registry.measures.length = value => typeof value === "string" ? [...value].length : Array.isArray(value) ? value.length : Object.keys(value as object).length;
  return term((of[TERM] as Position).path, "length") as Ref<number>;
}

const compiled = new WeakMap<object, (scope: unknown) => boolean>();
export function compileRule(rule: Rule): (scope: unknown) => boolean {
  let found = compiled.get(rule);
  if (found === undefined) {
    if (isTerm(rule)) throw new Error(`${describeOperand(rule, "$")} is a place, not a condition: write eq(place, true)`);
    const build = registry.rules[rule.kind];
    if (build === undefined) throw new Error(`No way to hold ${rule.kind}`);
    found = build(rule as never, compileRule);
    compiled.set(rule, found);
  }
  return found;
}

export function describeOperand(operand: unknown, label: string): string {
  if (!isTerm(operand)) return operand instanceof Date ? operand.toISOString() : typeof operand === "string" ? JSON.stringify(operand) : String(operand);
  const { path, measure } = operand[TERM] as Position;
  const place = [label, ...path].filter(part => part !== "").join(".");
  return measure === "length" ? `length(${place})` : place;
}

export function describe(rule: Rule, label = "$"): string {
  const own = registry.describers[rule.kind];
  return own !== undefined ? own(rule as never, label) : rule.kind === "compare" ? `${describeOperand(rule.left, label)} ${rule.operator} ${describeOperand(rule.right, label)}` : rule.kind;
}

export function withLocal(scope: unknown, name: string, value: unknown): unknown {
  const input = (scope as Record<symbol, unknown>)[INPUT] ?? scope;
  return { ...(scope as object), [name]: value, [INPUT]: input };
}

let depth = 0;
function quantified(kind: "all" | "any", of: Ref<readonly unknown[]>, each: (element: Ref<unknown>) => Rule): Rule {
  registry.rules[kind] = (rule: { kind: "all" | "any"; of: Ref<unknown>; element: string; each: Rule }, build) => {
    const [read, test] = [reader(rule.of), build(rule.each)];
    return scope => {
      const items = read(scope);
      return !Array.isArray(items) ? rule.kind === "all" : items[rule.kind === "all" ? "every" : "some"](item => test(withLocal(scope, rule.element, item)));
    };
  };
  const element = `#each${depth++}`;
  try {
    return Object.freeze({ kind, of, element, each: each(term([element])) }) as unknown as Rule;
  } finally {
    depth--;
  }
}
export const all = <E>(of: Ref<readonly E[]>, each: (element: Terms<E>) => Rule): Rule => quantified("all", of, each as never);
export const any = <E>(of: Ref<readonly E[]>, each: (element: Terms<E>) => Rule): Rule => quantified("any", of, each as never);
