import { conditionOf, isTerm } from "./rule.js";
import type { Condition, Rule } from "./rule.js";
import { join } from "./truth.js";

// Symbol.for, not Symbol(): the CLI loads spec files in a separate module graph.
const IS = Symbol.for("chisel.is");
const NOT = Symbol.for("chisel.not");
const ONE_OF = Symbol.for("chisel.oneOf");

export interface Not<Value> {
  readonly [NOT]: Value;
}
export interface OneOf<Value> {
  readonly [ONE_OF]: readonly Value[];
}
export type Pattern<Value> = Value | Not<Value> | OneOf<Value>;

// The fields a condition names, each with the value it expects. A nested object names the field inside it.
export type Facts<Input> = {
  readonly [Key in keyof Input]?: Input[Key] extends object | undefined
    ? Input[Key] extends readonly unknown[] | Date ? Pattern<Input[Key]> : Facts<NonNullable<Input[Key]>> | Pattern<Input[Key]>
    : Pattern<Input[Key]>;
};

// A condition that has no input yet: the term it reads is the one the place it is written in has (the model's input, or the input of an ensures clause).
export interface Is {
  readonly [IS]: Readonly<Record<string, unknown>>;
}

export function is<Input = Record<string, unknown>>(facts: Facts<Input>): Is {
  if (Object.keys(facts).length === 0) throw new Error("c.is names no field, so it would hold of every input");
  return Object.freeze({ [IS]: facts as Readonly<Record<string, unknown>> });
}
export function oneOf<Value>(values: readonly Value[]): OneOf<Value> {
  if (values.length === 0) throw new Error("c.oneOf names no value, so nothing would match it");
  return Object.freeze({ [ONE_OF]: values });
}
export const negated = <Value>(value: Value): Not<Value> => Object.freeze({ [NOT]: value });

const hasSymbol = (value: unknown, symbol: symbol): boolean => typeof value === "object" && value !== null && symbol in value;
export const isCondition = (value: unknown): value is Is => hasSymbol(value, IS);
const isNegated = (value: unknown): value is Not<unknown> => hasSymbol(value, NOT);
const isOneOf = (value: unknown): value is OneOf<unknown> => hasSymbol(value, ONE_OF);
const isPlainObject = (value: unknown): value is Record<string, unknown> => {
  if (typeof value !== "object" || value === null || Array.isArray(value)) return false;
  const prototype = Object.getPrototypeOf(value) as unknown;
  return prototype === Object.prototype || prototype === null;
};

type Equal = { $eq(other: unknown): Rule & Condition; $ne(other: unknown): Rule & Condition } & Record<string, unknown>;

const readings = (facts: Readonly<Record<string, unknown>>, at: Equal): readonly (boolean | (Rule & Condition))[] =>
  Object.entries(facts).map(([key, expected]) => {
    const term = at[key] as Equal;
    if (isNegated(expected)) return term.$ne(expected[NOT]);
    if (isOneOf(expected)) return join(true, expected[ONE_OF].map(value => term.$eq(value)), rules => conditionOf({ kind: "or", rules }));
    if (!isTerm(expected) && isPlainObject(expected)) return join(false, readings(expected, term), rules => conditionOf({ kind: "and", rules }));
    return term.$eq(expected);
  });

// The rule a condition is where its input is `root`: every field it names holds the value it expects, and the fields it leaves out hold anything.
export function resolved(condition: Is, root: object): boolean | (Rule & Condition) {
  return join(false, readings(condition[IS], root as Equal), rules => conditionOf({ kind: "and", rules }));
}

// Whenever the condition holds of the input, `differs` holds: the answer is not the one the clause names.
export function neverRule(condition: Is, input: object, differs: Rule & Condition): Rule {
  const when = resolved(condition, input);
  return typeof when === "boolean" ? differs : conditionOf({ kind: "or", rules: [conditionOf({ kind: "not", rule: when }), differs] });
}
