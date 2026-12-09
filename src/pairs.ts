import { placeholderForOf, placeholderOf } from "./placeholders.js";
import { deepEqual } from "./equal.js";
import type { AnyBehavior, AnyImplementation } from "./behavior.js";
import { isTodo } from "./behavior.js";
import type { Example, CoverageStatus } from "./specification.js";
import type { GuardPartition } from "./guard-borders.js";
import { feasibilityScope } from "./guard-borders.js";
import { keepingInvariants, keepingOrderings, refusedTogether } from "./feasibility.js";
import { finiteCoordinateOf } from "./specification.js";
import type { Position } from "./partition.js";
import { constantsOf, domainOf } from "./domain.js";
import { fieldsTurnedOn, nodeOf } from "./model.js";
import { isTerm } from "./rule.js";

export interface PairObligation {
  readonly positions: readonly [string, string];
  readonly classes: readonly [string, string];
  readonly status: CoverageStatus;
  readonly reason?: string;
}

export interface PairMeasure {
  readonly status: "complete" | "partial";
  readonly obligations: readonly PairObligation[];
  readonly notRead: readonly string[];
  // Per input case, which fields' decisions meet in the body (a group is combined with itself only)
  // and which cases could not be read (every position of them is combined with every other).
  readonly groups?: readonly { readonly case: string; readonly status: "read" | "not read"; readonly fields: readonly (readonly string[])[] }[];
}

interface Axis {
  readonly position: Position;
  readonly classes: readonly string[];
  classify(given: unknown): readonly string[];
  instances(given: unknown): readonly { readonly segments: readonly string[]; readonly classes: readonly string[] }[];
  place(given: unknown, name: string): unknown;
}

export const PAIR_LIMIT = 20000;

export function pairCoverage(
  definition: AnyBehavior,
  implementation: AnyImplementation | undefined,
  positions: readonly Position[],
  partitions: readonly GuardPartition[],
  rows: readonly Example<AnyBehavior>[],
  limits: { readonly obligations: number; readonly candidates: number },
): { readonly measure: PairMeasure; readonly witnesses: readonly { readonly obligation: PairObligation; readonly given: unknown }[] } {
  const axes = axesOf(positions, partitions);
  if (axes.length < 2) return { measure: { status: "complete", obligations: [], notRead: [] }, witnesses: [] };
  const obligations: PairObligation[] = [];
  const witnesses: { obligation: PairObligation; given: unknown }[] = [];
  const notRead: string[] = [];
  const rules = Object.values(implementation?.cases ?? {}).flatMap(decision => decision.kind === "rules" ? decision.guards.map(guard => guard.condition) : []);
  let searched: ReturnType<typeof domainOf> | undefined;
  const validRows = rows.filter(row => definition.input.parse(row.given).success);
  let attempted = 0;
  const interactions = interactionsOf(implementation, axes.map(axis => axis.position.segments));
  for (let leftIndex = 0; leftIndex < axes.length; leftIndex++) {
    const left = axes[leftIndex]!;
    for (const right of axes.slice(leftIndex + 1)) {
      if (!coexist(left.position.segments, right.position.segments)) continue;
      if (!interactions.together(left.position.segments, right.position.segments)) continue;
      for (const first of left.classes) for (const second of right.classes) {
        if (obligations.length >= limits.obligations) {
          notRead.push(`more combinations than the limit of ${limits.obligations}`);
          return result();
        }
        let sharedCollection = -1;
        for (let index = 0; index < Math.min(left.position.segments.length, right.position.segments.length); index++) {
          if (left.position.segments[index] !== right.position.segments[index]) break;
          if (["[]", "{}"].includes(left.position.segments[index]!)) sharedCollection = index;
        }
        const matches = (given: unknown) => sharedCollection < 0
          ? left.classify(given).includes(first) && right.classify(given).includes(second)
          : left.instances(given).some(a => a.classes.includes(first) && right.instances(given).some(b => b.classes.includes(second) && deepEqual(a.segments.slice(0, sharedCollection + 1), b.segments.slice(0, sharedCollection + 1))));
        const matching = validRows.filter(row => matches(row.given));
        const base = { positions: [left.position.path, right.position.path] as const, classes: [first, second] as const };
        if (matching.some(row => !isTodo(row.expect))) {
          obligations.push({ ...base, status: "met" });
          continue;
        }
        if (matching.length > 0) {
          obligations.push({ ...base, status: "answer owed" });
          continue;
        }
        const leftAt = finiteCoordinateOf(definition, left.position, first);
        const rightAt = finiteCoordinateOf(definition, right.position, second);
        if (leftAt !== undefined && rightAt !== undefined && leftAt.tag === rightAt.tag &&
          refusedTogether(leftAt.scope, [leftAt, rightAt], limits.candidates)) {
          obligations.push({ ...base, status: "no row owed", reason: "no combination of values that keeps the invariants holds this combination" });
          continue;
        }
        const domain = searched ??= domainOf(definition.input, limits.candidates, constantsOf(rules));
        let given = domain.values.find(matches);
        if (given === undefined && !domain.exhaustive) {
          const tag = left.position.segments[0]!.slice(1);
          const scope = feasibilityScope(definition, tag);
          const seeds = [...validRows.map(row => row.given), ...domain.values, placeholderForOf(definition.input, tag)];
          for (const seed of seeds) {
            if (attempted++ >= limits.candidates) break;
            const placed = right.place(left.place(seed, first), second);
            const kept = definition.input.parse(placed).success ? placed : keepingInvariants(scope, seed, placed, limits.candidates);
            const candidate = kept === undefined ? keepingOrderings(scope, seed, placed) : keepingOrderings(scope, seed, kept);
            if (definition.input.parse(candidate).success && matches(candidate)) { given = candidate; break; }
          }
        }
        const obligation: PairObligation = given !== undefined ? { ...base, status: "gap" }
          : domain.exhaustive ? { ...base, status: "no row owed", reason: "every value of the input was examined and none holds this combination" }
          : { ...base, status: "undecided", reason: attempted >= limits.candidates ? `the search for candidates reached its limit of ${limits.candidates}` : "no evidence of the combination could be built, and it cannot be proved impossible" };
        obligations.push(obligation);
        if (given !== undefined) witnesses.push({ obligation, given });
      }
    }
  }
  return result();

  function result() {
    return { measure: { status: notRead.length > 0 || obligations.some(pair => pair.status === "undecided") ? "partial" as const : "complete" as const, obligations, notRead, groups: interactions.groups }, witnesses };
  }
}

function axesOf(positions: readonly Position[], partitions: readonly GuardPartition[]): Axis[] {
  return positions.flatMap((position): Axis[] => {
    if (position.kind === "divided") return [{ position, classes: position.classes.filter(name => !position.excluded.includes(name)), classify: given => position.classify(given), instances: given => position.instancesIn(given).map(instance => ({ segments: instance.segments, classes: instance.classify(given) })), place: (given, name) => position.place(given, name) }];
    const drawn = partitions.find(partition => deepEqual(partition.segments, position.segments));
    if (drawn === undefined) return [];
    return [{
      position, classes: drawn.classes.map(item => item.name),
      instances: given => position.instancesIn(given).map(instance => ({ segments: instance.segments, classes: instance.valuesIn(given).flatMap(value => value === undefined ? [] : drawn.classes.filter(item => item.contains(value)).map(item => item.name)) })),
      classify: given => position.valuesIn(given).flatMap(value => value === undefined ? [] : drawn.classes.filter(item => item.contains(value)).map(item => item.name)),
      place: (given, name) => {
        const item = drawn.classes.find(item => item.name === name);
        return item?.witness === undefined ? given : position.write(given, "value", item.witness);
      },
    }];
  });
}

function coexist(left: readonly string[], right: readonly string[]): boolean {
  const length = Math.min(left.length, right.length);
  for (let index = 0; index < length; index++) {
    if (left[index] !== right[index]) return !(left[index]!.startsWith("@") && right[index]!.startsWith("@"));
  }
  return false;
}

// The top-level input fields whose decisions meet in a model's answer: each field of the answer
// (through plain objects and lists, and the bodies of binds) is read on its own, and the input
// fields it reads are one group; groups sharing a field are one. Two fields in different groups
// never merge into one value, so a row varying them together adds nothing the rows varying each
// alone do not. Anything not a plain object, list or bind (a construct, a choice at the top, a
// whole-input read) is one unit that reads what it reads, so the grouping only coarsens.
// Undefined where the case is not a model whose body can be read, which keeps every combination.
function groupsOfModel(runs: unknown): readonly ReadonlySet<string>[] | undefined {
  const groups: Set<string>[] = [];
  let unreadable = false;
  // A bind's fields are read by whatever below it reads the bound value, so they join every group below it.
  const collect = (value: unknown, inherited: ReadonlySet<string> = new Set()): void => {
    if (unreadable) return;
    const node = nodeOf(value);
    if (node === undefined && !isTerm(value) && value !== null && typeof value === "object") {
      if (Array.isArray(value)) value.forEach(child => collect(child, inherited));
      else Object.values(value).forEach(child => collect(child, inherited));
      return;
    }
    if (node?.kind === "bind") {
      const fields = fieldsTurnedOn(node.value);
      if (fields === undefined) { unreadable = true; return; }
      collect(node.body, new Set([...inherited, ...fields]));
      return;
    }
    const fields = fieldsTurnedOn(value);
    if (fields === undefined) { unreadable = true; return; }
    if (fields.size > 0 || inherited.size > 0) groups.push(new Set([...inherited, ...fields]));
  };
  collect(runs);
  if (unreadable) return undefined;
  const merged: Set<string>[] = [];
  for (const group of groups) {
    const meeting = merged.filter(other => [...group].some(field => other.has(field)));
    const joined = new Set(group);
    for (const other of meeting) { other.forEach(field => joined.add(field)); merged.splice(merged.indexOf(other), 1); }
    merged.push(joined);
  }
  return merged;
}

function interactionsOf(implementation: AnyImplementation | undefined, all: readonly (readonly string[])[]) {
  const byCase = new Map<string, readonly ReadonlySet<string>[] | undefined>();
  const tags = new Set(all.map(segments => segments[0]).filter((tag): tag is string => tag?.startsWith("@") === true).map(tag => tag.slice(1)));
  for (const tag of tags) {
    const decision = implementation?.cases[tag];
    byCase.set(tag, decision?.kind === "rules" && decision.runs !== undefined ? groupsOfModel(decision.runs) : undefined);
  }
  const fieldOf = (segments: readonly string[]) => segments[1]?.startsWith(".") === true ? segments[1].slice(1) : undefined;
  return {
    groups: [...byCase].map(([tag, groups]) => ({ case: tag, status: groups === undefined ? "not read" as const : "read" as const, fields: (groups ?? []).map(group => [...group]) })),
    together(left: readonly string[], right: readonly string[]): boolean {
      const groups = byCase.get(left[0]?.slice(1) ?? "");
      const [a, b] = [fieldOf(left), fieldOf(right)];
      if (groups === undefined || a === undefined || b === undefined || a === b || left[0] !== right[0]) return true;
      return groups.some(group => group.has(a) && group.has(b));
    },
  };
}
