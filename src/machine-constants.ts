import { constantsOf } from "./rule.js";
import type { Rule } from "./rule.js";
import { atom, childrenOf, nodeOf } from "./model.js";

const RULE_KINDS = new Set(["compare", "relation", "all", "any", "and", "or", "not"]);
const CAP = 4096;

function numbersIn(condition: unknown, found: Set<number>, seen: Set<unknown>): void {
  if (typeof condition === "number") { if (Number.isFinite(condition)) found.add(condition); return; }
  if (typeof condition !== "object" || condition === null || seen.has(condition)) return;
  seen.add(condition);
  if (nodeOf(condition) === undefined && RULE_KINDS.has((condition as { kind?: string }).kind ?? "")) {
    for (const value of constantsOf([condition as Rule])) numbersIn(value, found, seen);
    return;
  }
  const node = nodeOf(condition);
  if (node !== undefined && "condition" in node) numbersIn((node as { condition: unknown }).condition, found, seen);
  if (atom(condition)) return;
  for (const child of childrenOf(condition)) numbersIn(child, found, seen);
}

// A command field cannot name a value the laws speak of unless it is drawn: the values the laws compare with, and how far each lies from a number the machine starts at, so one command can carry a state there.
export function commandConstants(laws: readonly unknown[], starts: readonly unknown[]): number[] {
  const named = new Set<number>(), began = new Set<number>([0]);
  const seen = new Set<unknown>();
  for (const law of laws) numbersIn(law, named, seen);
  for (const start of starts) numbersIn(start, began, new Set());
  const candidates = new Set<number>();
  for (const value of named) {
    for (const origin of began) for (const candidate of [value, value - origin, value + origin]) {
      if (Number.isSafeInteger(candidate)) candidates.add(candidate);
      if (candidates.size >= CAP) return [...candidates];
    }
  }
  return [...candidates];
}
