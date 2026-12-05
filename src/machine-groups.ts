// Starts whose constant fields differ can never reach one another's states, so a machine is searched one group of starts at a time.
// A field is constant only when the machine's update provably writes back the field it read, never because the explored states happened to agree.
import { nodeOf } from "./model.js";
import { isEffectRecord } from "./machine.js";
import type { Machine } from "./machine.js";
import { isTerm, termData } from "./rule.js";
import { stateKeys } from "./state-key.js";

const isPlainRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value) && !isTerm(value) && nodeOf(value) === undefined;

// `state.<key>` read as it stands, or a choice whose every branch is that.
function writesBack(value: unknown, key: string): boolean {
  if (isTerm(value)) {
    const data = termData(value);
    return data.kind === "position" && data.measure === "value" && data.path.length === 2 && data.path[0] === "state" && data.path[1] === key;
  }
  const node = nodeOf(value);
  return node?.kind === "choose" && writesBack(node.yes, key) && writesBack(node.no, key);
}

// Every expression a transition may answer as the state after it (the state itself, or each effect's state and failure state), or undefined
// where the update has a shape this does not read, which leaves every field variable.
function statesOf(update: unknown): unknown[] | undefined {
  const node = nodeOf(update);
  if (node?.kind === "choose") {
    const yes = statesOf(node.yes);
    const no = statesOf(node.no);
    return yes === undefined || no === undefined ? undefined : [...yes, ...no];
  }
  if (node?.kind === "bind") return statesOf(node.body);
  if (!isPlainRecord(update)) return undefined;
  if (Object.hasOwn(update, "effects")) {
    const effects = update.effects;
    if (!Array.isArray(effects)) return undefined;
    const states: unknown[] = [];
    for (const item of effects) {
      if (!isEffectRecord(item)) return undefined;
      const record = item as { state: unknown; failure?: unknown };
      states.push(record.state);
      if (Object.hasOwn(record, "failure")) states.push(record.failure);
    }
    return states;
  }
  return Object.hasOwn(update, "state") ? [update.state] : undefined;
}

function constantIn(state: unknown, keys: readonly string[]): readonly string[] {
  if (isTerm(state)) {
    const data = termData(state);
    return data.kind === "position" && data.measure === "value" && data.path.length === 1 && data.path[0] === "state" ? keys : [];
  }
  const node = nodeOf(state);
  if (node?.kind === "choose") {
    const no = new Set(constantIn(node.no, keys));
    return constantIn(node.yes, keys).filter(key => no.has(key));
  }
  if (!isPlainRecord(state)) return [];
  return keys.filter(key => Object.hasOwn(state, key) && writesBack(state[key], key));
}

// The top-level fields of the state that every transition leaves equal.
export function constantFields(machine: Machine<unknown, unknown>, keys: readonly string[]): readonly string[] {
  const states = statesOf(machine.update);
  if (states === undefined) return [];
  return keys.filter(key => states.every(state => constantIn(state, [key]).length === 1));
}

export interface StartGroups<State> {
  readonly constants: readonly string[];
  readonly groups: readonly (readonly State[])[];
}

// The starts grouped by the values of the constant fields, in the order a group's first start comes; undefined where there is one group or the
// constants cannot be told apart exactly (a value `deepEqual` and the key text may part on).
export function groupStarts<State>(machine: Machine<State, unknown>): StartGroups<State> | undefined {
  const starts = machine.initial;
  if (starts.length < 2) return undefined;
  const first = starts[0];
  if (typeof first !== "object" || first === null || Array.isArray(first)) return undefined;
  const constants = constantFields(machine as Machine<unknown, unknown>, Object.keys(first));
  if (constants.length === 0) return undefined;
  const keys = stateKeys();
  const groups = new Map<string, State[]>();
  for (const start of starts) {
    if (typeof start !== "object" || start === null) return undefined;
    const projected = keys.of(Object.fromEntries(constants.map(key => [key, (start as Record<string, unknown>)[key]])));
    if (!projected.plain) return undefined;
    const group = groups.get(projected.key);
    if (group === undefined) groups.set(projected.key, [start]);
    else group.push(start);
  }
  return groups.size < 2 ? undefined : { constants, groups: [...groups.values()] };
}
