import { object } from "./schema.js";
import type { ObjectShape, Schema } from "./schema.js";
import type { Condition, Rule, Term } from "./rule.js";

// An object whose field names are decided at run time: the state it describes is read by `at`, so no field has a type of its own.
export const fields = (shape: Readonly<Record<string, Schema<unknown>>>): Schema<Record<string, unknown>> =>
  object(shape as ObjectShape) as unknown as Schema<Record<string, unknown>>;

type Compared = Rule & Condition;

// What is read of a field whose type the machine does not know: it is compared with a value or with another field.
export interface LooseTerm extends Term<unknown> {
  $eq(other: unknown): Compared;
  $ne(other: unknown): Compared;
  $lt(other: number | string | LooseTerm): Compared;
  $lte(other: number | string | LooseTerm): Compared;
  $gt(other: number | string | LooseTerm): Compared;
  $gte(other: number | string | LooseTerm): Compared;
}

// Follows field names, chosen at run time, down from a term.
export const at = (term: Term<unknown>, ...keys: readonly string[]): LooseTerm =>
  keys.reduce<Term<unknown>>((here, key) => (here as unknown as Record<string, Term<unknown>>)[key]!, term) as LooseTerm;
