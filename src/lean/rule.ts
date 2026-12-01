import { compareText } from "../text.js";
import type { Operator, Rule } from "../rule.js";

export const TERM = Symbol.for("chisel.term");
const REGISTRY = Symbol.for("chisel.lean");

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
  readonly nodes: Record<string, (node: never, compile: (template: unknown) => (scope: unknown) => unknown) => (scope: unknown) => unknown>;
  readonly children: Record<string, readonly string[]>;
}
export const registry: Registry = ((globalThis as Record<symbol, unknown>)[REGISTRY] ??= { rules: {}, measures: {}, nodes: {}, children: {} }) as Registry;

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
    const value = path.reduce<unknown>((at, key) => (at as Record<string, unknown> | undefined)?.[key], scope);
    return measured === undefined || value === undefined ? value : measured(value);
  };
}

export function order(left: unknown, right: unknown): number {
  if (typeof left === "string" && typeof right === "string") return compareText(left, right);
  const a = left as { comparedTo?(other: unknown): number; constructor?: { compare?(a: unknown, b: unknown): number } };
  if (typeof a.comparedTo === "function") return a.comparedTo(right);
  if (typeof a.constructor?.compare === "function") return a.constructor.compare(left, right);
  const [x, y] = left instanceof Date ? [left.getTime(), (right as Date).getTime()] : [left as number, right as number];
  return x < y ? -1 : x > y ? 1 : 0;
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

const held: Record<Operator, (left: unknown, right: unknown) => boolean> = {
  "<": (left, right) => order(left, right) < 0,
  "<=": (left, right) => order(left, right) <= 0,
  ">": (left, right) => order(left, right) > 0,
  ">=": (left, right) => order(left, right) >= 0,
  "==": same,
  "!=": (left, right) => !same(left, right),
};

function compare(operator: Operator, left: unknown, right: unknown): Rule {
  registry.rules.compare = (rule: Extract<Rule, { kind: "compare" }>) => {
    const [read, other, test] = [reader(rule.left), reader(rule.right), held[rule.operator]];
    return scope => {
      const [a, b] = [read(scope), other(scope)];
      return a === undefined || b === undefined || test(a, b);
    };
  };
  return Object.freeze({ kind: "compare", operator, left, right }) as Rule;
}

export const lt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<", left, right);
export const lte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("<=", left, right);
export const gt = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">", left, right);
export const gte = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare(">=", left, right);
export const eq = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("==", left, right);
export const ne = <T>(left: Operand<T>, right: Operand<NoInfer<T>>): Rule => compare("!=", left, right);

export const and = (...rules: readonly Rule[]): Rule => {
  registry.rules.and = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.every(part => part(scope));
  };
  return Object.freeze({ kind: "and", rules }) as Rule;
};
export const or = (...rules: readonly Rule[]): Rule => {
  registry.rules.or = (rule: { rules: readonly Rule[] }, build) => {
    const parts = rule.rules.map(build);
    return scope => parts.some(part => part(scope));
  };
  return Object.freeze({ kind: "or", rules }) as Rule;
};
export const not = (rule: Rule): Rule => {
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
  switch (rule.kind) {
    case "and":
    case "or":
      return `${rule.kind}(${rule.rules.map(part => describe(part, label)).join(", ")})`;
    case "not":
      return `not(${describe(rule.rule, label)})`;
    case "compare":
      return `${describeOperand(rule.left, label)} ${rule.operator} ${describeOperand(rule.right, label)}`;
    default:
      return rule.kind;
  }
}
