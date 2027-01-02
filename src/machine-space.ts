// Where the states of a search come from: how many values each field took, how many times it multiplies the states, and which fields nothing reads.
// A field is `unread` only when every place that could read it was seen to read something else; a callback, an opaque value or a law that takes the whole state
// leaves every field `unknown`, and no advice is given for it.
import { atom, childrenOf, nodeOf } from "./model.js";
import type { Machine } from "./machine.js";
import { isEffectRecord } from "./machine.js";
import { pathsOf, pathsRead, isTerm, termData } from "./rule.js";
import type { Rule } from "./rule.js";
import { stateKeys } from "./state-key.js";
import { constantFields } from "./machine-groups.js";

export interface StateSpaceField {
  readonly name: string;
  // The distinct values the field took in the states the search reached.
  readonly values: number;
  // How many times the field multiplies the states: the states reached over the distinct states left when the field is dropped.
  readonly growth: number;
  // No command writes it other than back as it was (the fields start groups hold apart).
  readonly constant: boolean;
  // `read`: a law, a guard or the update of another field reads it (`readBy` names them); `unread`: every place that could was seen not to;
  // `unknown`: a place that could was not readable (a callback, or something that takes the whole state), so nothing is said.
  readonly read: "read" | "unread" | "unknown";
  readonly readBy?: readonly string[];
}

export interface StateSpaceReport {
  // The states counted: every state the search reached, which is the whole space only where the search finished (`exhaustive`).
  readonly states: number;
  readonly exhaustive: boolean;
  readonly fields: readonly StateSpaceField[];
  // One line per field the code can read to be dead weight: no rule reads it, so leaving it out keeps what the rules see.
  readonly advice: readonly string[];
}

export interface Law { readonly label: string; readonly value: unknown; readonly roots: "self" | "before-after" | "state-command" }

const RULE_KINDS = new Set(["compare", "relation", "all", "any", "and", "or", "not"]);
const isRule = (value: unknown): value is Rule => typeof value === "object" && value !== null && nodeOf(value) === undefined && RULE_KINDS.has((value as { kind?: string }).kind ?? "");

export class Unreadable extends Error {}

// Every path the value reads, or a throw where it holds something that cannot be read (a function, a node of a kind this does not know).
export function pathsIn(value: unknown, into: (readonly string[])[]): void {
  if (typeof value === "function") throw new Unreadable();
  if (isTerm(value)) { into.push(...pathsOf(termData(value))); return; }
  if (isRule(value)) { into.push(...pathsRead(value)); return; }
  const node = nodeOf(value);
  if (node !== undefined) {
    if (node.kind === "choose") into.push(...pathsRead(node.condition));
    else if (node.kind === "call") throw new Unreadable();
  } else if (atom(value)) return;
  childrenOf(value).forEach(child => pathsIn(child, into));
}

export const isPlain = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value) && !isTerm(value) && nodeOf(value) === undefined && !isRule(value);

export const WHOLE = Symbol("whole state");

// The state field a path read from a state rooted at `root` names; WHOLE where it takes the state as a whole, undefined where it reads something else.
export function fieldOf(path: readonly string[], roots: Law["roots"]): string | typeof WHOLE | undefined {
  const skip = roots === "self" ? 0 : 1;
  if (roots === "before-after" && path[0] !== "before" && path[0] !== "after") return undefined;
  if (roots === "state-command" && path[0] !== "state") return undefined;
  if (path.length === skip) return WHOLE;
  const field = path[skip]!;
  return /^(#local:|#each\d+$|#deps$)/.test(field) ? undefined : field;
}

export function readsOf(laws: readonly Law[]): { readonly by: Map<string, string[]>; readonly whole: boolean } | undefined {
  const by = new Map<string, string[]>();
  let whole = false;
  for (const law of laws) {
    const paths: (readonly string[])[] = [];
    try { pathsIn(law.value, paths); } catch (error) { if (error instanceof Unreadable) return undefined; throw error; }
    for (const path of paths) {
      const field = fieldOf(path, law.roots);
      if (field === WHOLE) whole = true;
      else if (field !== undefined && !by.get(field)?.includes(law.label)) by.set(field, [...by.get(field) ?? [], law.label]);
    }
  }
  return { by, whole };
}

// What the update reads of each field, apart from a field reading itself to compute its own next value (`retries: state.retries + 1`, and a guard on that
// value), which no other field, law or guard sees. Undefined where the update has a shape this does not read, or takes the whole state.
// `fields` is every field read; `control` the ones read outside the expression of a field (a guard or choice over the whole update, `commands`, a bind);
// `written` maps a field to the other fields its own expression reads.
export function updateReads(update: unknown): { readonly fields: Set<string>; readonly control: Set<string>; readonly written: Map<string, Set<string>> } | undefined {
  const fields = new Set<string>();
  const control = new Set<string>();
  const written = new Map<string, Set<string>>();
  let readable = true;
  const take = (value: unknown, own?: string, writtenKey?: string): void => {
    const paths: (readonly string[])[] = [];
    try { pathsIn(value, paths); } catch (error) { if (error instanceof Unreadable) { readable = false; return; } throw error; }
    for (const path of paths) {
      const field = fieldOf(path, "state-command");
      if (field === WHOLE) readable = false;
      else if (field !== undefined && field !== own) {
        fields.add(field);
        if (writtenKey === undefined) control.add(field);
        else written.set(writtenKey, (written.get(writtenKey) ?? new Set<string>()).add(field));
      }
    }
  };
  const state = (value: unknown): void => {
    if (isTerm(value)) {
      const data = termData(value);
      if (!(data.kind === "position" && data.measure === "value" && data.path.length === 1 && data.path[0] === "state")) readable = false;
      return;
    }
    const node = nodeOf(value);
    if (node?.kind === "choose") { take(node.condition); state(node.yes); state(node.no); return; }
    if (node?.kind === "bind") { take(node.value); state(node.body); return; }
    if (!isPlain(value)) { readable = false; return; }
    for (const [key, item] of Object.entries(value)) take(item, key, key);
  };
  const transition = (value: unknown): void => {
    const node = nodeOf(value);
    if (node?.kind === "choose") { take(node.condition); transition(node.yes); transition(node.no); return; }
    if (node?.kind === "bind") { take(node.value); transition(node.body); return; }
    if (!isPlain(value)) { readable = false; return; }
    for (const [key, item] of Object.entries(value)) {
      if (key === "state") state(item);
      else if (key === "commands") take(item);
      else if (key === "effects" && Array.isArray(item)) {
        for (const each of item) {
          if (!isEffectRecord(each)) { readable = false; continue; }
          const record = each as { state: unknown; failure?: unknown; ifUnchanged?: boolean };
          if (record.ifUnchanged) readable = false;
          state(record.state);
          if (Object.hasOwn(record, "failure")) state(record.failure);
        }
      } else readable = false;
    }
  };
  transition(update);
  return readable ? { fields, control, written } : undefined;
}

export interface SpaceInput<State, Command> {
  readonly machine: Machine<State, Command>;
  readonly invariants: readonly { readonly name: string; readonly holds: unknown }[];
  readonly transitions: readonly { readonly name: string; readonly holds: unknown; readonly each?: { readonly path: readonly string[] } }[];
  readonly reaches: readonly { readonly name: string; readonly holds: unknown }[];
  readonly terminal?: unknown;
  readonly liveness: readonly { readonly kind: string; readonly name: string; readonly holds?: unknown; readonly premise?: unknown; readonly conclusion?: unknown }[];
  readonly requires: Readonly<Record<string, unknown>>;
  readonly events?: readonly unknown[];
  readonly columns: readonly string[];
  readonly symmetry?: unknown;
  readonly interleavings?: unknown;
}

export function lawsOf<State, Command>(specification: SpaceInput<State, Command>): Law[] {
  return [
      ...specification.invariants.map(item => ({ label: `invariant ${item.name}`, value: item.holds, roots: "self" as const })),
      ...specification.reaches.map(item => ({ label: `reach ${item.name}`, value: item.holds, roots: "self" as const })),
      ...specification.terminal === undefined ? [] : [{ label: "terminal", value: specification.terminal, roots: "self" as const }],
      ...specification.liveness.flatMap(item => [item.holds, item.premise, item.conclusion].filter(part => part !== undefined).map(value => ({ label: `${item.kind} ${item.name}`, value, roots: "self" as const }))),
      ...specification.transitions.map(item => ({ label: `transition ${item.name}`, value: item.holds, roots: "before-after" as const })),
      ...((specification.machine.state as { invariants?: readonly Rule[] }).invariants ?? []).map(rule => ({ label: "the state's schema", value: rule, roots: "self" as const })),
      ...Object.entries(specification.requires).map(([tag, value]) => ({ label: `requires ${tag}`, value, roots: "state-command" as const })),
  ];
}

// Counts what the search sees as it goes: undefined where the states are not records (a sum or a scalar) or a symmetry makes them orbits.
export function spaceTracker<State, Command>(specification: SpaceInput<State, Command>): { readonly add: (state: State) => void; readonly report: (exhaustive: boolean) => StateSpaceReport | undefined } | undefined {
  if (specification.symmetry !== undefined) return undefined;
  const keys = stateKeys();
  const names: string[] = [];
  const known = new Set<string>();
  const rows: string[][] = [];
  let usable = true;
  const add = (state: State) => {
    if (!usable) return;
    if (typeof state !== "object" || state === null || Array.isArray(state)) { usable = false; return; }
    const record = state as Record<string, unknown>;
    // A field left out of the first states (an optional one) joins when it first appears, absent from the rows before it.
    for (const name of Object.keys(record)) if (!known.has(name)) { known.add(name); names.push(name); for (const row of rows) row.push("\0absent"); }
    rows.push(names.map(name => record[name] === undefined ? "\0absent" : keys.of(record[name]).key));
  };
  const report = (exhaustive: boolean): StateSpaceReport | undefined => {
    if (!usable || names.length === 0) return undefined;
    const laws = lawsOf(specification);
    const laid = readsOf(laws);
    // What an event holds may be read from any field, and is not followed here.
    const updated = specification.interleavings === undefined && specification.machine.recording === undefined && (specification.events?.length ?? 0) === 0 ? updateReads(specification.machine.update) : undefined;
    const initial = specification.machine.initialFrom;
    const derived = initial === undefined ? [] : [initial.where, initial.build, ...Object.values(initial.derive ?? {})].filter(value => value !== undefined);
    const started = readsOf(derived.map(value => ({ label: "the starts", value, roots: "state-command" as const })));
    const eachRead = specification.transitions.flatMap(item => item.each === undefined ? [] : [item.each.path[0]!]);
    const constants = new Set(constantFields(specification.machine as Machine<unknown, unknown>, names));
    const total = rows.length;
    const fields = names.map((name, at): StateSpaceField => {
      const values = new Set(rows.map(row => row[at]!)).size;
      const without = new Set(rows.map(row => row.filter((_, other) => other !== at).join("\u0001"))).size;
      const lawBy = laid?.by.get(name) ?? [];
      const by = [...lawBy, ...updated?.fields.has(name) ? ["the update of another field"] : [], ...started?.by.has(name) ? ["the starts"] : [],
        ...specification.columns.includes(name) ? ["columns"] : [], ...eachRead.includes(name) ? ["a transition pairing its records"] : []];
      // Anything that could read it and was not readable leaves it unknown; so does a law that takes the whole state.
      const seen = laid !== undefined && !laid.whole && updated !== undefined && started !== undefined && !started.whole;
      const read = by.length > 0 ? "read" as const : seen ? "unread" as const : "unknown" as const;
      return { name, values, growth: total / without, constant: constants.has(name), read, ...by.length === 0 ? {} : { readBy: by } };
    });
    const shown = (growth: number) => Number.isInteger(growth) ? String(growth) : growth.toFixed(2);
    const advice = fields.filter(field => field.read === "unread" && field.values > 1).sort((a, b) => b.growth - a.growth).map(field =>
      `${field.name} takes ${field.values} values${exhaustive ? "" : " in the states reached"} and no rule reads it${field.growth > 1 ? `, so it multiplies the states by ${shown(field.growth)}` : ""}: leave it out of the state or give it fewer values`);
    return { states: total, exhaustive, fields, advice };
  };
  return { add, report };
}
