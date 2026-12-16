import { object } from "./schema.js";
import type { ObjectShape, Schema } from "./schema.js";
import type { LooseTerm, Term } from "./rule.js";

export type { LooseTerm } from "./rule.js";

// An object whose field names are decided at run time. Given the names and one schema they all share, `fields(["A", "B"], table)` is typed by name (`Record<"A" | "B", T>`), so
// `state.tables.A.here` is a typed term and `Infer` gives the state of a trace. Given a shape of different schemas the names are not known to the type, and the state is read by `at`.
export function fields<const K extends string, T>(keys: readonly K[], schema: Schema<T>): Schema<Record<K, T>>;
export function fields(shape: Readonly<Record<string, Schema<unknown>>>): Schema<Record<string, unknown>>;
export function fields(shapeOrKeys: Readonly<Record<string, Schema<unknown>>> | readonly string[], schema?: Schema<unknown>): Schema<Record<string, unknown>> {
  const shape: Record<string, Schema<unknown>> = Array.isArray(shapeOrKeys) ? Object.fromEntries((shapeOrKeys as readonly string[]).map(key => {
    if (key === "__proto__") throw new Error("fields: __proto__ cannot be the name of a field");
    return [key, schema!] as const;
  })) : shapeOrKeys as Record<string, Schema<unknown>>;
  if (Array.isArray(shapeOrKeys) && Object.keys(shape).length !== shapeOrKeys.length) throw new Error(`fields: ${(shapeOrKeys as readonly string[]).find((key, index, all) => all.indexOf(key) !== index)} is named twice`);
  if (Object.hasOwn(shape, "__proto__")) throw new Error("fields: __proto__ cannot be the name of a field");
  return object(shape as ObjectShape) as unknown as Schema<Record<string, unknown>>;
}

// Follows field names, chosen at run time, down from a term. A name the shape does not declare reads as absent, as any read of a field that is not there does.
export function at(term: Term<unknown>, ...keys: readonly string[]): LooseTerm {
  const operator = keys.find(key => key.startsWith("$"));
  if (operator !== undefined) throw new Error(`at: ${operator} is an operator of a term, not a field name`);
  return keys.reduce<Term<unknown>>((here, key) => (here as unknown as Record<string, Term<unknown>>)[key]!, term) as LooseTerm;
}
