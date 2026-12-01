import { compareText } from "../text.js";
import type { Operator, Rule } from "../rule.js";

export const TERM = Symbol.for("chisel.term");
const REGISTRY = Symbol.for("chisel.lean.1");
const INPUT = Symbol.for("chisel.input");

export interface Ref<T> {
  readonly [TERM]: unknown;
  readonly "~value"?: { bivariant(value: T): void }["bivariant"];
}
export type Terms<T> = [T] extends [Date | bigint | string | number | boolean | null | undefined | readonly unknown[]]
  ? Ref<T>
  : [T] extends [object]
    ? { readonly [K in keyof T]-?: Terms<Exclude<T[K], undefined>> } & Ref<T>
    : Ref<T>;
export type Operand<T> = Ref<T> | T;

interface Position {
  readonly kind: "position";
  readonly path: readonly string[];
  readonly measure: string;
}
type Compile = (rule: Rule) => (scope: unknown) => boolean;
interface Registry {
  readonly rules: Record<string, (rule: never, compile: Compile) => (scope: unknown) => boolean>;
  readonly measures: Record<string, (value: unknown) => unknown>;
  readonly operations: Record<string, (node: never, left: never, right: never) => unknown>;
  readonly describers: Record<string, (rule: never, label: string) => string>;
  readonly operators: Partial<Record<Operator, (left: unknown, right: unknown) => boolean>>;
  readonly nodes: Record<string, (node: never, compile: (template: unknown) => (scope: unknown) => unknown) => (scope: unknown) => unknown>;
}
export const registry: Registry = ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= { rules: {}, measures: {}, operators: {}, describers: {}, operations: {}, nodes: {} }) as Registry;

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

export function order(left: unknown, right: unknown): number {
  if (typeof left === "string" && typeof right === "string") return compareText(left, right);
  const a = left as { comparedTo?(other: unknown): number; constructor?: { compare?(a: unknown, b: unknown): number } };
  if (typeof a.comparedTo === "function") return a.comparedTo(right);
  if (typeof a.constructor?.compare === "function") return a.constructor.compare(left, right);
  return (left as number) < (right as number) ? -1 : (left as number) > (right as number) ? 1 : 0;
}

export function same(left: unknown, right: unknown): boolean {
  if (Object.is(left, right)) return true;
  if (typeof left !== "object" || typeof right !== "object" || left === null || right === null) return false;
  if (left instanceof Date || right instanceof Date) return left instanceof Date && right instanceof Date && left.getTime() === right.getTime();
  const a = left as Record<string, unknown>, b = right as Record<string, unknown>;
  if (typeof a.comparedTo === "function") return a.comparedTo(right) === 0;
  if (typeof a.equals === "function") return (a.equals as (other: unknown) => boolean)(right);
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
  return Object.freeze({ kind: "compare", operator, left, right }) as Rule;
}

export const lt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<", (a, b) => order(a, b) < 0, left, right);
export const lte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<=", (a, b) => order(a, b) <= 0, left, right);
export const gt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">", (a, b) => order(a, b) > 0, left, right);
export const gte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">=", (a, b) => order(a, b) >= 0, left, right);
export const eq = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("==", same, left, right);
export const ne = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("!=", (a, b) => !same(a, b), left, right);

export const and = (...rules: readonly Rule[]): Rule => {
  registry.describers.and = (rule: { rules: readonly Rule[] }, label) => `and(${rule.rules.map(part => describe(part, label)).join(", ")})`;
  registry.rules.and = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.every(part => part(scope));
  };
  return Object.freeze({ kind: "and", rules }) as Rule;
};
export const or = (...rules: readonly Rule[]): Rule => {
  registry.describers.or = (rule: { rules: readonly Rule[] }, label) => `or(${rule.rules.map(part => describe(part, label)).join(", ")})`;
  registry.rules.or = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.some(part => part(scope));
  };
  return Object.freeze({ kind: "or", rules }) as Rule;
};
export const not = (rule: Rule): Rule => {
  registry.describers.not = (inner: { rule: Rule }, label) => `not(${describe(inner.rule, label)})`;
  registry.rules.not = (inner: { rule: Rule }, build) => {
    const part = build(inner.rule);
    return scope => !part(scope);
  };
  return Object.freeze({ kind: "not", rule }) as Rule;
};

export function length(of: Ref<unknown>): Ref<number> {
  registry.measures.length = value => typeof value === "string" ? [...value].length : Array.isArray(value) ? value.length : Object.keys(value as object).length;
  return term((of[TERM] as Position).path, "length") as Ref<number>;
}

const compiled = new WeakMap<object, (scope: unknown) => boolean>();
export function compileRule(rule: Rule): (scope: unknown) => boolean {
  let found = compiled.get(rule);
  if (found === undefined) {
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
      return !Array.isArray(items) ? rule.kind === "all" : items[rule.kind === "all" ? "every" : "some"](item => test({ ...(scope as object), [rule.element]: item }));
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
