import { object } from "./schema.js";
import type { ObjectShape, Schema } from "./schema.js";
import { positionTerm } from "./rule.js";
import type { LooseTerm, Term } from "./rule.js";

export type { LooseTerm } from "./rule.js";

// An object whose field names are decided at run time. Given the names and one schema they all share, `fields(["A", "B"], table)` is typed by name (`Record<"A" | "B", T>`), so
// `state.tables.A.here` is a typed term and `Infer` gives the state of a trace. Given a shape of different schemas the names are not known to the type, and the state is read by `at`.
// Only a list written out (a tuple) says which names are there: a list typed as an array of the names (`("A" | "B")[]`) may hold some of them, so its entries are optional.
export function fields<const Keys extends readonly string[], T>(keys: Keys, schema: Schema<T>): Schema<number extends Keys["length"] ? Partial<Record<Keys[number], T>> : Record<Keys[number], T>>;
export function fields(shape: Readonly<Record<string, Schema<unknown>>>): Schema<Record<string, unknown>>;
export function fields(shapeOrKeys: Readonly<Record<string, Schema<unknown>>> | readonly string[], schema?: Schema<unknown>): Schema<Record<string, unknown>> {
  const shape = Array.isArray(shapeOrKeys) ? sharedShape("fields", shapeOrKeys as readonly string[], schema!) : shapeOrKeys as Record<string, Schema<unknown>>;
  if (Object.hasOwn(shape, "__proto__")) throw new Error("fields: __proto__ cannot be the name of a field");
  return object(shape as ObjectShape) as unknown as Schema<Record<string, unknown>>;
}

// A name that is an operator of a term (`$length`) is refused here: the typed form promises `state.tables.$length.here` reads, and the term reads that key as the operator.
export function sharedShape(to: string, keys: readonly string[], schema: Schema<unknown>): Record<string, Schema<unknown>> {
  const shape: Record<string, Schema<unknown>> = {};
  for (const key of keys) {
    if (key === "__proto__") throw new Error(`${to}: __proto__ cannot be the name of a field`);
    if (typeof (positionTerm([], "value") as unknown as Record<string, unknown>)[key] === "function") throw new Error(`${to}: ${key} is an operator of a term, not a field name`);
    if (Object.hasOwn(shape, key)) throw new Error(`${to}: ${key} is named twice`);
    shape[key] = schema;
  }
  return shape;
}

// Follows field names, chosen at run time, down from a term. A name the shape does not declare reads as absent, as any read of a field that is not there does.
export function at(term: Term<unknown>, ...keys: readonly string[]): LooseTerm {
  const operator = keys.find(key => key.startsWith("$"));
  if (operator !== undefined) throw new Error(`at: ${operator} is an operator of a term, not a field name`);
  return keys.reduce<Term<unknown>>((here, key) => (here as unknown as Record<string, Term<unknown>>)[key]!, term) as LooseTerm;
}
