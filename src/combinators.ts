import { conditionGiven, conditionOf, isTerm } from "./rule.js";
import type { Condition, Rule, Term } from "./rule.js";
import { choose, choiceAsCondition, nodeOf } from "./model.js";
import type { Chosen, Expression, Template, WrittenFor } from "./model.js";
import { join, negate } from "./truth.js";
import { negated } from "./is-key.js";
import type { Is, Not } from "./is.js";

export type Truth = boolean | Rule;
// A `choose` between conditions is read as the condition it chooses (`choiceAsCondition`); Truth itself is not widened to it, which breaks the types that name Truth.
export type Choice = Expression<Rule | boolean>;
// A boolean field as it stands is the condition that it is true. It is no `Truth` of its own, so the types of code that takes a `Truth` stay as they were.
type Held = Rule | Term<boolean>;
const truthOf = (name: string, value: Truth | Held | Choice): Truth =>
  typeof value === "boolean" ? value : nodeOf(value) !== undefined ? choiceAsCondition(value as Choice) : conditionGiven(name, value);

// A rule made without the methods of a condition (a copy, or one a schema holds) gets them on a copy of its own, since the rule given may be shared or frozen.
const conditioned = (rule: Rule): Rule & Condition => typeof (rule as Partial<Condition>).$and === "function" ? rule as Rule & Condition : conditionOf({ ...rule });
const settled = (value: Truth): boolean | (Rule & Condition) => typeof value === "boolean" ? value : conditioned(value);

export function and(first: Held, ...rest: readonly Held[]): Rule & Condition;
export function and(...values: readonly (Truth | Term<boolean>)[]): boolean | (Rule & Condition);
export function and(...values: readonly (Truth | Held | Choice)[]): boolean | (Rule & Condition);
export function and(...values: readonly (Truth | Held | Choice)[]): boolean | (Rule & Condition) {
  return settled(join(false, values.map(value => truthOf("and", value)), rules => conditionOf({ kind: "and", rules })));
}
export function or(first: Held, ...rest: readonly Held[]): Rule & Condition;
export function or(...values: readonly (Truth | Term<boolean>)[]): boolean | (Rule & Condition);
export function or(...values: readonly (Truth | Held | Choice)[]): boolean | (Rule & Condition);
export function or(...values: readonly (Truth | Held | Choice)[]): boolean | (Rule & Condition) {
  return settled(join(true, values.map(value => truthOf("or", value)), rules => conditionOf({ kind: "or", rules })));
}
export function not(value: Held): Rule & Condition;
export function not<Value extends string | number | bigint>(value: Value): Not<Value>;
export function not(value: Truth | Term<boolean>): boolean | (Rule & Condition);
export function not(value: Truth | Held | Choice): boolean | (Rule & Condition);
export function not(value: unknown): unknown {
  // A value, not a condition: `c.is({ appId: c.not("absent") })` means any other value than "absent".
  if (typeof value !== "boolean" && nodeOf(value) === undefined && !isTerm(value) && !(typeof value === "object" && value !== null && typeof (value as { kind?: unknown }).kind === "string")) return negated(value);
  return settled(negate(truthOf("not", value as Truth | Held | Choice), rule => conditionOf({ kind: "not", rule })));
}
export function implies(premise: Held, conclusion: Held): Rule & Condition;
export function implies(premise: Truth | Term<boolean>, conclusion: Truth | Term<boolean>): boolean | (Rule & Condition);
export function implies(premise: Truth | Held | Choice, conclusion: Truth | Held | Choice): boolean | (Rule & Condition);
export function implies(premise: Truth | Held | Choice, conclusion: Truth | Held | Choice): boolean | (Rule & Condition) {
  return or(not(premise), conclusion);
}
export function iff(left: Held, right: Held): Rule & Condition;
export function iff(left: Truth | Term<boolean>, right: Truth | Term<boolean>): boolean | (Rule & Condition);
export function iff(left: Truth | Held | Choice, right: Truth | Held | Choice): boolean | (Rule & Condition);
export function iff(left: Truth | Held | Choice, right: Truth | Held | Choice): boolean | (Rule & Condition) {
  return and(implies(left, right), implies(right, left));
}
// A rule always names its kind with a string; a record holds booleans and rules under its keys, so none of them is a string.
const isRecord = (value: Truth | Readonly<Record<string, Truth>>): value is Readonly<Record<string, Truth>> =>
  typeof value === "object" && !isTerm(value) && typeof (value as { kind?: unknown }).kind !== "string" && nodeOf(value) === undefined;

type TruthTree = Truth | Choice | { readonly [key: string]: TruthTree };

// One walk for ite and select: both name themselves in what they refuse.
const chosenTree = (label: string, condition: Truth | Choice, yes: TruthTree, no: TruthTree): TruthTree => {
  const [yesRecord, noRecord] = [isRecord(yes as Truth), isRecord(no as Truth)];
  if (yesRecord !== noRecord) throw new Error(`${label}: both branches must be records, or neither`);
  if (!yesRecord) return or(and(condition, yes as Truth), and(not(condition), no as Truth));
  const [yesFields, noFields] = [yes as Readonly<Record<string, TruthTree>>, no as Readonly<Record<string, TruthTree>>];
  const keys = Object.keys(yesFields);
  if (keys.length !== Object.keys(noFields).length || keys.some(key => !Object.hasOwn(noFields, key))) throw new Error(`${label}: the two records name different fields`);
  return Object.fromEntries(keys.map(key => [key, chosenTree(label, condition, yesFields[key]!, noFields[key]!)]));
};

export function ite(condition: Truth, yes: Truth, no: Truth): boolean | (Rule & Condition);
export function ite<Key extends string>(condition: Truth | Choice, yes: Readonly<Record<Key, Truth>>, no: Readonly<Record<Key, Truth>>): Record<Key, Truth>;
export function ite(condition: Truth | Choice, yes: Truth | Choice, no: Truth | Choice): boolean | (Rule & Condition);
export function ite(condition: Truth | Choice, yes: TruthTree, no: TruthTree): TruthTree {
  return chosenTree("ite", condition, yes, no);
}

// A value is a boolean, a rule, or a plain object of them nested to any depth, declared as a type alias or an interface. An array, a Date, a function and a record with a symbol or number key are no such object: the walk reads own string keys, so each would be changed silently. An optional field is none either: a branch may leave it out, and the walk then finds two records naming different fields. They leave the leaf `never`, which no value matches.
type Widened<Value> = Value extends Truth
  ? Truth
  : Value extends readonly unknown[] | Date | ((...args: never[]) => unknown)
    ? never
    : Value extends object
      ? [keyof Value] extends [string]
        ? [Value] extends [Required<Value>]
          ? { [Key in keyof Value]: Widened<Value[Key]> }
          : never
        : never
      : never;

// Like `cond`, but over booleans, rules and records of them, which `cond` would read as a model expression.
export function select<Value>(branches: readonly (readonly [Truth | Choice, NoInfer<Widened<Value>>])[], otherwise: Value & Widened<Value>): Widened<Value> {
  return branches.reduceRight<TruthTree>((rest, [when, then]) => chosenTree("select", when, then as TruthTree, rest), otherwise as TruthTree) as Widened<Value>;
}

// With a first branch, each chosen on a condition and none on a boolean or a `c.is`, it answers a choice, which is compared as a place is.
type Branches<When, Result> = readonly [readonly [When, Template<Result>], ...(readonly [When, Template<Result>])[]];
export function cond<Result>(branches: NoInfer<Branches<Held | Choice, Result>>, otherwise: NoInfer<Template<Result>>, ...written: WrittenFor<Result>): Chosen<Result>;
export function cond<Result>(branches: NoInfer<readonly (readonly [Truth | Choice | Is, Template<Result>])[]>, otherwise: NoInfer<Template<Result>>, ...written: WrittenFor<Result>): Template<Result>;
export function cond<Result>(branches: Branches<Held | Choice, Result>, otherwise: Template<Result>): 0 extends 1 & Result ? any : Chosen<Result>;
export function cond<Result>(branches: readonly (readonly [Truth | Choice | Is, Template<Result>])[], otherwise: Template<Result>): Template<Result>;
export function cond(branches: readonly (readonly [Truth | Held | Choice | Is, unknown])[], otherwise: unknown): unknown {
  return branches.reduceRight<unknown>((rest, [when, then]) => choose(when as Truth, then, rest), otherwise);
}
