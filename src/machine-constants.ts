import { constantsOf } from "./rule.js";
import type { Rule } from "./rule.js";
import { atom, childrenOf, nodeOf } from "./model.js";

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
