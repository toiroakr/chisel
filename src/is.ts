import { conditionOf, isTerm } from "./rule.js";
import type { Condition, Rule } from "./rule.js";
import { join } from "./truth.js";
import { IS, NOT, ONE_OF } from "./is-key.js";

export interface Not<Value> {
  readonly [NOT]: Value;
}
export interface OneOf<Value> {
  readonly [ONE_OF]: readonly Value[];
}
export type Pattern<Value> = Value | Not<Value> | OneOf<Value>;

// The fields a condition names, each with the value it expects. A nested object names the field inside it.
export type Facts<Input> = {
  readonly [Key in keyof Input]?: NonNullable<Input[Key]> extends object
    ? NonNullable<Input[Key]> extends readonly unknown[] | Date ? Pattern<Input[Key]> : Facts<NonNullable<Input[Key]>> | Pattern<Input[Key]>
    : Pattern<Input[Key]>;
};

// A condition that has no input yet: it is read against the term the place it is written in has (the model's input, or the input of an ensures clause).
// It carries its own reader so that the places which accept it (choose, clause.never) need not import this file, and a bundle that never calls c.is does not carry it.
export interface Is {
  readonly [IS]: (root: object) => boolean | (Rule & Condition);
}

// A list names several conditions, any of which holds.
export function is<Input = Record<string, unknown>>(facts: Facts<Input> | readonly Facts<Input>[]): Is {
  const alternatives = (Array.isArray(facts) ? facts : [facts]) as readonly Readonly<Record<string, unknown>>[];
  if (alternatives.length === 0) throw new Error("c.is names no field, so it would hold of every input");
  alternatives.forEach(emptyRefused);
  const each = (named: Readonly<Record<string, unknown>>, root: Equal) => join(false, readings(named, root), rules => conditionOf({ kind: "and", rules }));
  return Object.freeze({ [IS]: (root: object) => join(true, alternatives.map(named => each(named, root as Equal)), rules => conditionOf({ kind: "or", rules })) });
}
export function oneOf<Value>(values: readonly Value[]): OneOf<Value> {
  if (values.length === 0) throw new Error("c.oneOf names no value, so nothing would match it");
  return Object.freeze({ [ONE_OF]: values });
}

const hasSymbol = (value: unknown, symbol: symbol): boolean => typeof value === "object" && value !== null && symbol in value;
const isNegated = (value: unknown): value is Not<unknown> => hasSymbol(value, NOT);
const isOneOf = (value: unknown): value is OneOf<unknown> => hasSymbol(value, ONE_OF);
const isPlainObject = (value: unknown): value is Record<string, unknown> => {
  if (typeof value !== "object" || value === null || Array.isArray(value)) return false;
  const prototype = Object.getPrototypeOf(value) as unknown;
  return prototype === Object.prototype || prototype === null;
};

type Equal = { $eq(other: unknown): Rule & Condition; $ne(other: unknown): Rule & Condition } & Record<string, unknown>;

// An empty object at any depth holds of everything, so `c.is({ account: {} })` would take every input as the top-level `c.is({})` does.
const emptyRefused = (facts: Readonly<Record<string, unknown>>): void => {
  if (Object.keys(facts).length === 0) throw new Error("c.is names no field, so it would hold of every input");
  for (const expected of Object.values(facts)) if (!isNegated(expected) && !isOneOf(expected) && !isTerm(expected) && isPlainObject(expected)) emptyRefused(expected);
};

const readings = (facts: Readonly<Record<string, unknown>>, at: Equal): readonly (boolean | (Rule & Condition))[] =>
  Object.entries(facts).map(([key, expected]) => {
    const term = at[key] as Equal;
    if (isNegated(expected)) return term.$ne(expected[NOT]);
    if (isOneOf(expected)) return join(true, expected[ONE_OF].map(value => term.$eq(value)), rules => conditionOf({ kind: "or", rules }));
    if (!isTerm(expected) && isPlainObject(expected)) return join(false, readings(expected, term), rules => conditionOf({ kind: "and", rules }));
    return term.$eq(expected);
  });
