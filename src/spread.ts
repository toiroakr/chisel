import { SpecificationError } from "./errors.js";
import type { Schema } from "./schema.js";

// What `{ ...state }`, `{ ...state.inner }` and `{ ...line }` (a value bound, matched or walked) bring into a template: the fields the object there declares, so every analysis reads the template as if each were written out.
// Anything else has no fixed fields to bring, and a spread of it is refused where it is written: a term holds no value, so it would bring nothing without a word.
type Shape = { readonly kind?: string; readonly shape?: Readonly<Record<string, Shape>>; readonly element?: Shape; readonly discriminant?: string; readonly variants?: Readonly<Record<string, Shape>> };
export type Spread = (below: readonly string[]) => readonly string[];
const UNSPREAD: Readonly<Record<string, string>> = {
  variants: "a sum, whose fields depend on the case", record: "a record, whose keys are not fixed", optional: "a value that may be left out", array: "a list",
};
const INDEX = /^\d+$/;
// The key a term picking an element by a value of the state stands at under its list.
export const PICKED = "[]";

// `written` ends the refusals: a term read after its template is written (printed, compared) names no field instead of throwing.
export function spreading(who: string): { readonly of: (root: string, itself: string, schema: Schema<unknown>, tag?: string) => Spread; readonly written: () => void } {
  let written = false;
  const of = (root: string, itself: string, schema: Schema<unknown>, tag?: string): Spread => below => {
    try { return declaredAt(root, itself, schema, tag, below); }
    catch (error) {
      if (written) return [];
      throw error;
    }
  };
  const declaredAt = (root: string, itself: string, schema: Schema<unknown>, tag: string | undefined, below: readonly string[]): readonly string[] => {
    const declared = schema as Shape;
    const whole = below.length === 0;
    const place = (depth: number) => below.slice(0, depth).reduce((text, key) => key === PICKED ? `${text}[]` : INDEX.test(key) ? `${text}[${key}]` : `${text}.${key}`, root);
    const refuse = (why: string): never => {
      throw new SpecificationError(`${who} spreads ${place(below.length)}, but ${why}: a spread brings only the fields an object declares, so write out what it should hold`);
    };
    // The case a match settled reads its discriminant as a field of its own.
    let at = tag === undefined ? declared : declared.variants![tag]!;
    for (const [depth, key] of below.entries()) {
      if (depth === 0 && tag !== undefined && key === declared.discriminant) return refuse("it is not an object");
      if (at.kind === "array" && at.element !== undefined && (key === PICKED || INDEX.test(key))) { at = at.element; continue; }
      if (at.kind !== "object" || at.shape === undefined) return refuse(`${place(depth)} is ${UNSPREAD[at.kind ?? ""] ?? "not an object"}`);
      if (!Object.hasOwn(at.shape, key)) return refuse(`${place(depth)} declares no field ${key}`);
      at = at.shape[key]!;
    }
    if (at.kind !== "object" || at.shape === undefined) {
      if (whole) throw new SpecificationError(`${who} spreads ${itself}, which is a sum or not an object: the fields of a sum depend on the case, so write each field out`);
      return refuse(`it is ${UNSPREAD[at.kind ?? ""] ?? "not an object"}`);
    }
    const keys = Object.keys(at.shape);
    if (whole && tag !== undefined && !keys.includes(declared.discriminant!)) keys.unshift(declared.discriminant!);
    const operator = keys.find(key => key.startsWith("$"));
    if (operator !== undefined) {
      throw new SpecificationError(`${who} spreads ${whole ? itself : place(below.length)}, which has a field named ${operator}: a key starting with $ reads the term operator of that name, so spreading cannot copy the field; write each field out`);
    }
    return keys;
  };
  return { of, written: () => { written = true; } };
}
