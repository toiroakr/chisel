import { object } from "./schema.js";
import type { ObjectShape, Schema } from "./schema.js";
import type { LooseTerm, Term } from "./rule.js";

export type { LooseTerm } from "./rule.js";

// An object whose field names are decided at run time: the state it describes is read by `at`, so no field has a type of its own.
export function fields(shape: Readonly<Record<string, Schema<unknown>>>): Schema<Record<string, unknown>> {
  if (Object.hasOwn(shape, "__proto__")) throw new Error("fields: __proto__ cannot be the name of a field");
  return object(shape as ObjectShape) as unknown as Schema<Record<string, unknown>>;
}

// Follows field names, chosen at run time, down from a term. A name the shape does not declare reads as absent, as any read of a field that is not there does.
export function at(term: Term<unknown>, ...keys: readonly string[]): LooseTerm {
  const operator = keys.find(key => key.startsWith("$"));
  if (operator !== undefined) throw new Error(`at: ${operator} is an operator of a term, not a field name`);
  return keys.reduce<Term<unknown>>((here, key) => (here as unknown as Record<string, Term<unknown>>)[key]!, term) as LooseTerm;
}
