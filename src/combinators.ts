import { conditionOf } from "./rule.js";
import type { Condition, Rule } from "./rule.js";
import { choose } from "./model.js";
import type { Template } from "./model.js";
import { join, negate } from "./truth.js";

export type Truth = boolean | (Rule & Condition);

export const and = (...values: readonly Truth[]): Truth => join(false, values, rules => conditionOf({ kind: "and", rules }));
export const or = (...values: readonly Truth[]): Truth => join(true, values, rules => conditionOf({ kind: "or", rules }));
export const not = (value: Truth): Truth => negate(value, rule => conditionOf({ kind: "not", rule }));
export const implies = (premise: Truth, conclusion: Truth): Truth => or(not(premise), conclusion);
export const iff = (left: Truth, right: Truth): Truth => and(implies(left, right), implies(right, left));
const isRecord = (value: Truth | Readonly<Record<string, Truth>>): value is Readonly<Record<string, Truth>> =>
  typeof value === "object" && typeof (value as { $and?: unknown }).$and !== "function";

export function ite(condition: Truth, yes: Truth, no: Truth): Truth;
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
