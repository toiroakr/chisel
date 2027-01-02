import { constantsOf } from "./rule.js";
import type { Rule } from "./rule.js";
import { atom, childrenOf, isRuleCopy, nodeOf } from "./model.js";
import type { AnySchema, AnyVariantsSchema, ArraySchema, EnumSchema, LiteralSchema, ObjectSchema, ObjectShape, OptionalSchema, RecordSchema } from "./schema.js";

const RULE_KINDS = new Set(["compare", "relation", "all", "any", "and", "or", "not"]);
type Numeric = number | bigint;
const numeric = (value: unknown): value is Numeric => typeof value === "bigint" || (typeof value === "number" && Number.isFinite(value));

function inLaw(law: unknown, found: Set<Numeric>, seen: Set<unknown>): void {
  if (numeric(law)) { found.add(law); return; }
  if (typeof law !== "object" || law === null || seen.has(law)) return;
  seen.add(law);
  if (nodeOf(law) === undefined && RULE_KINDS.has((law as { kind?: string }).kind ?? "")) {
    for (const value of constantsOf([law as Rule])) inLaw(value, found, seen);
    return;
  }
  const node = nodeOf(law);
  if (node !== undefined && "condition" in node) inLaw((node as { condition: unknown }).condition, found, seen);
  if (atom(law)) return;
  for (const child of childrenOf(law)) inLaw(child, found, seen);
}

// A start is data, whatever keys it holds: a field named `kind` is no rule.
function inData(value: unknown, found: Set<Numeric>, seen: Set<unknown>): void {
  if (numeric(value)) { found.add(value); return; }
  if (typeof value !== "object" || value === null || seen.has(value)) return;
  seen.add(value);
  for (const inner of Object.values(value)) inData(inner, found, seen);
}

const plus = (left: Numeric, right: Numeric): Numeric | undefined => {
  if (typeof left === "bigint" && typeof right === "bigint") return left + right;
  const sum = Number(left) + Number(right);
  return typeof left === "number" && typeof right === "number" && Number.isFinite(sum) ? sum : undefined;
};
const minus = (left: Numeric, right: Numeric): Numeric | undefined => typeof right === "bigint" ? plus(left, -right) : plus(left, -right);

// A command field cannot name a value the laws speak of unless it is drawn: the values the laws compare with, then how far each lies from a number a start state holds (either way round), so one command can carry a state there. At most `limit` values, those the laws name first, so a cut keeps the values a law names over their distances.
export function commandConstants(laws: readonly unknown[], starts: readonly unknown[], limit: number): Numeric[] {
  const named = new Set<Numeric>(), began = new Set<Numeric>(), seen = new Set<unknown>();
  for (const law of laws) inLaw(law, named, seen);
  for (const start of starts) inData(start, began, new Set());
  began.add(0).add(0n);
  const candidates = new Set<Numeric>(named);
  for (const value of named) for (const origin of began) {
    for (const candidate of [minus(value, origin), plus(value, origin), minus(origin, value)]) if (candidate !== undefined) candidates.add(candidate);
  }
  return [...candidates].slice(0, limit);
}

interface Written {
  readonly machine: { readonly state: unknown; readonly command: unknown; readonly update: unknown; readonly recording?: unknown };
  readonly invariants: readonly { readonly holds: unknown }[];
  readonly transitions: readonly { readonly holds: unknown }[];
  readonly reaches: readonly { readonly holds: unknown }[];
  readonly requires: object;
  readonly events?: readonly { readonly holds: unknown }[];
}

// The words a schema names itself (an enum's values, a sum's cases, a literal), which an open text field has no reason to hold.
function wordsOf(schema: AnySchema, found: Set<unknown>, seen: Set<unknown>): void {
  if (seen.has(schema)) return;
  seen.add(schema);
  switch (schema.kind) {
    case "enum": (schema as EnumSchema<string>).values.forEach(value => found.add(value)); return;
    case "literal": found.add((schema as LiteralSchema<never>).value); return;
    case "optional": wordsOf((schema as OptionalSchema<unknown>).schema, found, seen); return;
    case "array": wordsOf((schema as ArraySchema<unknown>).element, found, seen); return;
    case "record": wordsOf((schema as RecordSchema<unknown>).value, found, seen); return;
    case "object": Object.values((schema as ObjectSchema<ObjectShape>).shape).forEach(field => wordsOf(field, found, seen)); return;
    case "variants": for (const tag of (schema as AnyVariantsSchema).variantTags) { found.add(tag); wordsOf((schema as AnyVariantsSchema).variants[tag]!, found, seen); } return;
  }
}

// Every value the conditions and the arithmetic of a machine and its laws write, for a value of a command to be drawn at and beside: a rule that turns at 1,000,000 is met only by a value near it.
export function valuesWritten(specification: Written): unknown[] {
  const words = new Set<unknown>(), found = new Set<unknown>(), seen = new Set<unknown>();
  wordsOf(specification.machine.state as AnySchema, words, new Set());
  wordsOf(specification.machine.command as AnySchema, words, new Set());
  const put = (value: unknown) => { if (typeof value !== "boolean" && value !== undefined && value !== null && !(typeof value === "string" && words.has(value))) found.add(value); };
  const walk = (value: unknown): void => {
    if (typeof value !== "object" || value === null || seen.has(value)) return;
    seen.add(value);
    const node = nodeOf(value);
    // A state the update writes is data, whatever keys it holds: a field named `kind` makes it no rule.
    if (typeof (value as { $and?: unknown }).$and === "function" || (node === undefined && isRuleCopy(value))) { constantsOf([value as Rule]).forEach(put); return; }
    if (node !== undefined && "condition" in node) walk((node as { condition: unknown }).condition);
    if (node?.kind === "operation") for (const side of [node.left, node.right]) if (numeric(side)) put(side);
    if (atom(value)) return;
    childrenOf(value).forEach(walk);
  };
  walk(specification.machine.recording ?? specification.machine.update);
  for (const law of [...specification.invariants, ...specification.transitions, ...specification.reaches, ...specification.events ?? []]) walk(law.holds);
  Object.values(specification.requires).forEach(walk);
  return [...found];
}
