import { conditionOf } from "./rule.js";
import type { Condition, Rule } from "./rule.js";
import { choose } from "./model.js";
import type { Template } from "./model.js";
import { join, negate } from "./truth.js";

export type Truth = boolean | Rule;

// A rule made without the methods of a condition (a copy, or one a schema holds) gets them on a copy of its own, since the rule given may be shared or frozen.
const conditioned = (rule: Rule): Rule & Condition => typeof (rule as Partial<Condition>).$and === "function" ? rule as Rule & Condition : conditionOf({ ...rule });
const settled = (value: Truth): boolean | (Rule & Condition) => typeof value === "boolean" ? value : conditioned(value);

export function and(first: Rule, ...rest: readonly Rule[]): Rule & Condition;
export function and(...values: readonly Truth[]): boolean | (Rule & Condition);
export function and(...values: readonly Truth[]): boolean | (Rule & Condition) {
  return settled(join(false, values, rules => conditionOf({ kind: "and", rules })));
}
export function or(first: Rule, ...rest: readonly Rule[]): Rule & Condition;
export function or(...values: readonly Truth[]): boolean | (Rule & Condition);
export function or(...values: readonly Truth[]): boolean | (Rule & Condition) {
  return settled(join(true, values, rules => conditionOf({ kind: "or", rules })));
}
export function not(value: Rule): Rule & Condition;
export function not(value: Truth): boolean | (Rule & Condition);
export function not(value: Truth): boolean | (Rule & Condition) {
  return settled(negate(value, rule => conditionOf({ kind: "not", rule })));
}
export const implies = (premise: Truth, conclusion: Truth): boolean | (Rule & Condition) => or(not(premise), conclusion);
export const iff = (left: Truth, right: Truth): boolean | (Rule & Condition) => and(implies(left, right), implies(right, left));
// A rule always names its kind with a string; a record holds booleans and rules under its keys, so none of them is a string.
const isRecord = (value: Truth | Readonly<Record<string, Truth>>): value is Readonly<Record<string, Truth>> =>
  typeof value === "object" && typeof (value as { kind?: unknown }).kind !== "string";

export function ite(condition: Truth, yes: Truth, no: Truth): boolean | (Rule & Condition);
export function ite<Key extends string>(condition: Truth, yes: Readonly<Record<Key, Truth>>, no: Readonly<Record<Key, Truth>>): Record<Key, Truth>;
export function ite(condition: Truth, yes: Truth | Readonly<Record<string, Truth>>, no: Truth | Readonly<Record<string, Truth>>): Truth | Record<string, Truth> {
  if (isRecord(yes) !== isRecord(no)) throw new Error("ite: both branches must be records, or neither");
  if (isRecord(yes) && isRecord(no)) {
    const keys = Object.keys(yes);
    if (keys.length !== Object.keys(no).length || keys.some(key => !Object.hasOwn(no, key))) throw new Error("ite: the two records name different fields");
    return Object.fromEntries(keys.map(key => [key, ite(condition, yes[key]!, no[key]!)]));
  }
  return or(and(condition, yes as Truth), and(not(condition), no as Truth));
}

export function cond<Result>(branches: readonly (readonly [Truth, Template<Result>])[], otherwise: Template<Result>): Template<Result> {
  return branches.reduceRight<Template<Result>>((rest, [when, then]) => choose(when, then, rest), otherwise);
}
