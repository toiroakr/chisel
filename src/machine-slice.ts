// Slicing: the fields no checked law can come to depend on are left out of the key a state is known by, so states that differ only there are one state.
// A field is dropped only when the code was read to the end and proved it cannot matter (never from what the explored states happened to agree on).
import { nodeOf } from "./model.js";
import { isEffectRecord } from "./machine.js";
import { isTerm, termData } from "./rule.js";
import type { AnySchema } from "./schema.js";
import type { MachineSpecification } from "./machine-check.js";
import { fieldOf, isPlain, lawsOf, pathsIn, readsOf, Unreadable, updateReads, WHOLE } from "./machine-space.js";

export interface SliceReport {
  readonly kept: readonly string[];
  readonly dropped: readonly string[];
  // Only where slicing was off (every field kept): why.
  readonly reason?: string;
}

export interface Slice extends SliceReport { readonly project: (state: unknown) => unknown }

// The expressions each top-level field is written with, or undefined where the update has a shape this does not read.
function writesOf(update: unknown): Map<string, unknown[]> | undefined {
  const writes = new Map<string, unknown[]>();
  let readable = true;
  const state = (value: unknown): void => {
    if (isTerm(value)) return;
    const node = nodeOf(value);
    if (node?.kind === "choose") { state(node.yes); state(node.no); return; }
    if (node?.kind === "bind") { state(node.body); return; }
    if (!isPlain(value)) { readable = false; return; }
    for (const [key, item] of Object.entries(value)) writes.set(key, [...writes.get(key) ?? [], item]);
  };
  const transition = (value: unknown): void => {
    const node = nodeOf(value);
    if (node?.kind === "choose") { transition(node.yes); transition(node.no); return; }
    if (node?.kind === "bind") { transition(node.body); return; }
    if (!isPlain(value)) { readable = false; return; }
    if (Object.hasOwn(value, "state")) state(value.state);
    for (const each of Array.isArray(value.effects) ? value.effects : []) {
      if (!isEffectRecord(each)) { readable = false; continue; }
      const record = each as { state: unknown; failure?: unknown };
      state(record.state);
      if (Object.hasOwn(record, "failure")) state(record.failure);
    }
  };
  transition(update);
  return readable ? writes : undefined;
}

// What a dropped field's value may be built from: another value read as it stands, a constant, or a choice between such. A field that is bounded, or computed
// in any other way (a sum can pass the safe integers, which `int()` refuses), can fail to parse or to compute at a value one representative of its states never takes, so it stays.
function plainWrite(value: unknown): boolean {
  if (isTerm(value)) return termData(value).kind === "position";
  const node = nodeOf(value);
  if (node === undefined) return typeof value !== "function" && (value === null || typeof value !== "object" || Object.getPrototypeOf(value) !== Object.prototype && !Array.isArray(value));
  if (node.kind === "choose") return plainWrite(node.yes) && plainWrite(node.no);
  return false;
}

const FREE_KINDS = new Set(["string", "boolean", "number", "integer", "enum", "literal"]);

export function sliceOf<State, Command>(specification: MachineSpecification<State, Command>): Slice | { readonly off: string } {
  const off = (reason: string) => ({ off: reason });
  if (specification.symmetry !== undefined) return off("the machine declares symmetry, whose states are orbits");
  if (specification.liveness.length > 0) return off("the machine declares liveness, whose graph needs every state");
  if (specification.columns.length > 0) return off("the machine declares columns, which tabulate every state");
  if (specification.interleavings !== undefined) return off("the machine declares interleavings, whose copies share one state");
  if (specification.terminal !== undefined) return off("the machine declares terminal states, whose stuck check reads whether any field changes");
  if (Object.keys(specification.requires).length > 0) return off("the machine declares requires, whose check reads whether any field changes");
  if (specification.machine.event !== undefined || (specification.events?.length ?? 0) > 0) return off("the machine writes events, which may read any field");
  const shape = (specification.machine.state as { shape?: Record<string, AnySchema> }).shape;
  if (shape === undefined) return off("the state is not a record of named fields");
  const names = Object.keys(shape);
  const laws = lawsOf(specification);
  const laid = readsOf(laws);
  if (laid === undefined) return off("a law cannot be read (a callback or an opaque value)");
  if (laid.whole) return off("a law takes the state as a whole");
  const update = updateReads(specification.machine.update);
  if (update === undefined) return off("the update cannot be read to the end (a callback, an opaque value, effects it cannot see through, or the whole state)");
  const writes = writesOf(specification.machine.update);
  if (writes === undefined) return off("the update has a shape this does not read");
  const kept = new Set<string>([...laid.by.keys(), ...update.control, ...specification.transitions.flatMap(item => item.each === undefined ? [] : [item.each.path[0]!])]);
  // The path a guard or law reads may name a field the state does not have: only the fields of the state count.
  for (const name of [...kept]) if (!names.includes(name)) kept.delete(name);
  for (const name of names) {
    const schema = shape[name] as { kind?: string; invariants?: readonly unknown[] };
    const free = FREE_KINDS.has(schema.kind ?? "") && (schema.invariants?.length ?? 0) === 0 && (writes.get(name) ?? []).every(plainWrite);
    if (!free) kept.add(name);
  }
  // A field that a kept field's update reads is read, whatever else is dropped.
  for (let grew = true; grew;) {
    grew = false;
    for (const name of [...kept]) for (const field of update.written.get(name) ?? []) if (names.includes(field) && !kept.has(field)) { kept.add(field); grew = true; }
  }
  const order = names.filter(name => kept.has(name));
  const dropped = names.filter(name => !kept.has(name));
  if (dropped.length === 0) return off("every field is read by a law or by the update of a field that is, or is bounded or computed");
  return { kept: order, dropped, project: state => {
    const record = state as Record<string, unknown>;
    return Object.fromEntries(order.filter(name => Object.hasOwn(record, name)).map(name => [name, record[name]]));
  } };
}
