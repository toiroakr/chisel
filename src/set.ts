import { and, iff, implies, not, or } from "./combinators.js";
import { sharedShape } from "./fields.js";
import { nodeOf } from "./model.js";
import { conditionOf, isTerm } from "./rule.js";
import type { Condition, Rule, Term } from "./rule.js";
import { boolean, object } from "./schema.js";
import type { BooleanSchema, Chain } from "./schema.js";

export type SetValue<Name extends string> = Readonly<Record<Name, boolean>>;
type Member = boolean | Rule | Term<boolean>;
// A set read from a place, one of `of`, `union` and the like, or an object with a condition for each name.
export type SetOperand<Name extends string> = Term<SetValue<Name>> | { readonly [Key in Name]: Member };
export type SetTemplate<Name extends string> = { readonly [Key in Name]: boolean | Rule };

export interface SetOperations<Name extends string> {
  readonly names: readonly Name[];
  of(...names: readonly Name[]): SetValue<Name>;
  union(first: SetOperand<Name>, ...rest: readonly SetOperand<Name>[]): SetTemplate<Name>;
  intersection(first: SetOperand<Name>, ...rest: readonly SetOperand<Name>[]): SetTemplate<Name>;
  difference(from: SetOperand<Name>, taken: SetOperand<Name>): SetTemplate<Name>;
  // The members a condition holds for, `where(name => …)`.
  where(holds: (name: Name) => Member): SetTemplate<Name>;
  has(set: SetOperand<Name>, name: Name): Rule & Condition;
  isEmpty(set: SetOperand<Name>): Rule & Condition;
  isSubset(part: SetOperand<Name>, whole: SetOperand<Name>): Rule & Condition;
  isSame(left: SetOperand<Name>, right: SetOperand<Name>): Rule & Condition;
  every(set: SetOperand<Name>, holds: (name: Name) => Member): Rule & Condition;
  some(set: SetOperand<Name>, holds: (name: Name) => Member): Rule & Condition;
}
export interface SetSchema<Name extends string> extends Chain<SetValue<Name>>, SetOperations<Name> {
  readonly kind: "object";
  readonly shape: Readonly<Record<Name, BooleanSchema>>;
}

// A set of a few names, `set(["X", "Y"])`: an object with a boolean for each, so every analysis, backend and codec reads it as one already.
// The names are known to the schema, so what is asked of the whole set is asked of it: `Roles.isSubset(a, b)`.
export function set<const Name extends string>(names: readonly [Name, ...Name[]]): SetSchema<Name> {
  if (!Array.isArray(names) || names.length === 0) throw new Error("set takes the names its values may hold, such as set([\"X\", \"Y\"])");
  const known = Object.freeze([...names]) as readonly Name[];
  const named = (operation: string, name: Name): Name => {
    if (!known.includes(name)) throw new Error(`${operation}: ${String(name)} is no name of the set, which holds ${known.join(", ")}`);
    return name;
  };
  const each = <Value>(build: (name: Name) => Value) => Object.fromEntries(known.map(name => [name, build(name)])) as { readonly [Key in Name]: Value };
  // What the set `operand` says of one name. A value the model computes has no field to read until it is bound.
  const member = (operation: string, operand: SetOperand<Name>, name: Name): Member => {
    if (nodeOf(operand) !== undefined) throw new Error(`${operation} takes a set read from a place or written as one, not a value the model computes: bind it with c.bind and use what is bound`);
    if (isTerm(operand)) return (operand as unknown as Record<Name, Member>)[name];
    if (typeof operand !== "object" || operand === null || !known.every(key => Object.hasOwn(operand, key)) || Object.keys(operand).length !== known.length) {
      throw new Error(`${operation} takes a set of ${known.join(", ")}: a place holding one, or what of, union, intersection, difference or where answers`);
    }
    return operand[name];
  };
  const truth = (value: Member): boolean | Rule => and(true, value);
  // A question whose answer is settled as it is written is still a condition, so what takes one need not tell them apart.
  const asked = (value: boolean | Rule): Rule & Condition => typeof value === "boolean" ? conditionOf({ kind: "compare", operator: "==", left: value, right: true }) : value as Rule & Condition;
  const operations: SetOperations<Name> = {
    names: known,
    of: (...held) => {
      for (const name of held) named("of", name);
      return each(name => held.includes(name));
    },
    union: (...sets) => each(name => or(false, ...sets.map(set => member("union", set, name)))),
    intersection: (...sets) => each(name => and(true, ...sets.map(set => member("intersection", set, name)))),
    difference: (from, taken) => each(name => and(true, member("difference", from, name), not(truth(member("difference", taken, name))))),
    where: holds => each(name => truth(holds(name))),
    has: (set, name) => asked(truth(member("has", set, named("has", name)))),
    isEmpty: set => asked(not(or(false, ...known.map(name => member("isEmpty", set, name))))),
    isSubset: (part, whole) => asked(and(true, ...known.map(name => implies(truth(member("isSubset", part, name)), truth(member("isSubset", whole, name)))))),
    isSame: (left, right) => asked(and(true, ...known.map(name => iff(truth(member("isSame", left, name)), truth(member("isSame", right, name)))))),
    every: (set, holds) => asked(and(true, ...known.map(name => implies(truth(member("every", set, name)), truth(holds(name)))))),
    some: (set, holds) => asked(or(false, ...known.map(name => and(true, member("some", set, name), holds(name))))),
  };
  // `refine` and `describe` answer a schema of their own, which keeps the operations.
  const withOperations = (schema: Chain<SetValue<Name>>): SetSchema<Name> => {
    const { refine, describe } = schema as unknown as Record<string, (...args: unknown[]) => Chain<SetValue<Name>>>;
    return Object.assign(schema, operations, {
      refine: (...args: unknown[]) => withOperations(refine!(...args)),
      describe: (...args: unknown[]) => withOperations(describe!(...args)),
    }) as unknown as SetSchema<Name>;
  };
  return withOperations(object(sharedShape("set", known, boolean())) as unknown as Chain<SetValue<Name>>);
}
