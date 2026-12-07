import { conditionOf } from "./rule.js";
import type { Condition, Rule } from "./rule.js";
import { join, negate } from "./truth.js";

export type Truth = boolean | (Rule & Condition);

export const and = (...values: readonly Truth[]): Truth => join(false, values, rules => conditionOf({ kind: "and", rules }));
export const or = (...values: readonly Truth[]): Truth => join(true, values, rules => conditionOf({ kind: "or", rules }));
export const not = (value: Truth): Truth => negate(value, rule => conditionOf({ kind: "not", rule }));
export const implies = (premise: Truth, conclusion: Truth): Truth => or(not(premise), conclusion);
export const iff = (left: Truth, right: Truth): Truth => and(implies(left, right), implies(right, left));
export const ite = (condition: Truth, yes: Truth, no: Truth): Truth => or(and(condition, yes), and(not(condition), no));
