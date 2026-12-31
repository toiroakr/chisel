// The commands a simulation runs where the command schema holds more than can be listed: any id, any amount. A machine production runs is declared over those, and what its
// rules turn on is seldom among a few fixed values, so each value is drawn from the constants the machine and its laws write and their neighbours, from a wide range at random,
// from the state it is run in (its values, their sums and differences), or found by halving the range between two numbers the machine answers differently.
import { domainOf } from "./domain.js";
import type { Domain } from "./domain.js";
import { valuesWritten } from "./machine-constants.js";
import { isEvaluationLimit } from "./exact.js";
import { deepEqual } from "./equal.js";
import { MachineFailure, MachineLimitError, runMachine } from "./machine.js";
import type { MachineSpecification } from "./machine-check.js";
import { copyOf, decimalOfUnits, decimalUnits, isDecimal } from "./rule.js";
import { tagOf } from "./schema.js";
import type { AnySchema, AnyVariantsSchema, ArraySchema, DecimalSchema, ObjectSchema, ObjectShape, OptionalSchema, RecordSchema } from "./schema.js";
import { sampler } from "./world.js";

// What a simulation tried of a command schema it could not list, so that finding nothing reads as what it is.
export interface TriedCommands {
  // For each command (by its case, or `command` where it has none): how many times the machine took it (a state or an effect came of it) and how many it changed nothing.
  readonly commands: Readonly<Record<string, { readonly accepted: number; readonly refused: number }>>;
  // For each value of a command drawn from more than can be listed, by its path: how many different ones, and the least and the greatest where they are numbers.
  readonly values: Readonly<Record<string, { readonly distinct: number; readonly least?: string; readonly greatest?: string }>>;
  // The most elements each list or record of the state held in a run.
  readonly longest: Readonly<Record<string, number>>;
}

const BORDER_LIMIT = 256;
const WIDEST = 9;
const ATTEMPTS = 20;
const DISTINCT_LIMIT = 10_000;
const FAR = 10n ** 9n;

type Path = readonly (string | number)[];
interface Grid { readonly units: (value: unknown) => bigint; readonly at: (units: bigint, like: unknown) => unknown }

// A schema whose values are the whole multiples of one step, read and written as how many steps they are.
function gridOf(schema: AnySchema): Grid | undefined {
  if (schema.kind === "integer") return { units: value => BigInt(value as number), at: units => Number(units) };
  if (schema.kind === "number") return { units: value => BigInt(Math.floor(value as number)), at: units => Number(units) };
  if (schema.kind === "int64") return { units: value => value as bigint, at: units => units };
  const scale = schema.kind === "decimal" ? (schema as DecimalSchema).scale : undefined;
  return scale === undefined ? undefined : { units: value => decimalUnits(value as never, scale, "floor"), at: (units, like) => decimalOfUnits(like as never, units, scale) };
}

const numeric = (value: unknown): boolean => typeof value === "bigint" || (typeof value === "number" && Number.isFinite(value)) || isDecimal(value);
const isPlain = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && [Object.prototype, null].includes(Object.getPrototypeOf(value));

function combined(left: unknown, right: unknown): readonly unknown[] {
  if (typeof left === "number" && typeof right === "number") return [left + right, left - right];
  if (typeof left === "bigint" && typeof right === "bigint") return [left + right, left - right];
  if (isDecimal(left) && isDecimal(right)) return [left.plus(right), left.minus(right)];
  return [];
}

// Every leaf of a value beside its schema, by its path.
function eachLeaf(schema: AnySchema, value: unknown, path: Path, visit: (schema: AnySchema, value: unknown, path: Path) => void): void {
  if (value === undefined) return;
  switch (schema.kind) {
    case "optional": return eachLeaf((schema as OptionalSchema<unknown>).schema, value, path, visit);
    case "object":
      for (const [key, field] of Object.entries((schema as ObjectSchema<ObjectShape>).shape)) eachLeaf(field, (value as Record<string, unknown>)[key], [...path, key], visit);
      return;
    case "variants": {
      const tag = tagOf(schema as never, value);
      if (tag !== undefined) eachLeaf((schema as AnyVariantsSchema).variants[tag]!, value, path, visit);
      return;
    }
    case "array": return (value as unknown[]).forEach((item, index) => eachLeaf((schema as ArraySchema<unknown>).element, item, [...path, index], visit));
    case "record": return Object.entries(value as object).forEach(([key, item]) => eachLeaf((schema as RecordSchema<unknown>).value, item, [...path, key], visit));
    case "boolean": case "enum": case "literal": return;
    default: visit(schema, value, path);
  }
}

function withAt(value: unknown, [key, ...rest]: Path, next: unknown): unknown {
  if (key === undefined) return next;
  const copy: any = Array.isArray(value) ? [...value] : { ...value as object };
  copy[key] = withAt(copy[key], rest, next);
  return copy;
}

const shown = (path: Path): string => path.reduce<string>((text, key) => typeof key === "number" ? `${text}[]` : text === "" ? key : `${text}.${key}`, "") || "command";

// What the machine did, less the numbers in it: two amounts on one side of every comparison read alike.
function shapeOf(value: unknown): unknown {
  if (numeric(value)) return "#";
  if (Array.isArray(value)) return value.map(shapeOf);
  return isPlain(value) ? Object.fromEntries(Object.entries(value).map(([key, item]) => [key, shapeOf(item)])) : value;
}

export function commandDraw<State, Command>(specification: MachineSpecification<State, Command>, random: () => number, maxCommands: number) {
  const { machine } = specification;
  const schema = machine.command as AnySchema;
  const constants = valuesWritten(specification);
  const pick = <T>(items: readonly T[]) => items[Math.floor(random() * items.length)] as T;
  const tags = schema.kind === "variants" ? (schema as AnyVariantsSchema).variantTags as readonly string[] : [];
  const drawers = new Map<AnySchema, () => unknown>();
  const listed = new Map<AnySchema, Domain>();
  const drawerOf = (current: AnySchema) => {
    const known = drawers.get(current);
    if (known !== undefined) return known;
    const made = sampler(current, constants, random);
    drawers.set(current, made);
    return made;
  };
  const domainIn = (current: AnySchema) => {
    const known = listed.get(current);
    if (known !== undefined) return known;
    const made = domainOf(current, BORDER_LIMIT, constants);
    listed.set(current, made);
    return made;
  };
  const taken = (current: AnySchema, value: unknown): boolean => { try { return current.parse(value).success; } catch { return false; } };

  // The values and the objects a state holds, for a command to name again.
  const heldIn = (state: State) => {
    const values: unknown[] = [], objects: unknown[] = [];
    const walk = (value: unknown) => {
      if (Array.isArray(value)) { value.forEach(walk); return; }
      if (isPlain(value)) { objects.push(value); Object.values(value).forEach(walk); return; }
      if (value !== undefined && value !== null && typeof value !== "boolean") values.push(value);
    };
    walk(state);
    return { values, objects };
  };
  type Held = ReturnType<typeof heldIn>;

  function wide(current: AnySchema, like: unknown): unknown {
    if (current.kind === "string") return `${String.fromCharCode(97 + Math.floor(random() * 26))}${Math.floor(random() * 1e9).toString(36)}`;
    const grid = gridOf(current);
    if (grid === undefined) return like;
    const size = BigInt(Math.floor(10 ** (random() * WIDEST)));
    return grid.at(random() < 0.25 ? -size : size, like);
  }

  // A value the state gives: one it holds, or a sum or a difference of two, or of one and a constant, and a step either side.
  function related(current: AnySchema, like: unknown, held: Held): unknown {
    if (held.values.length === 0) return like;
    const one = pick(held.values);
    if (!numeric(one)) return one;
    const others = [...held.values, ...constants].filter(numeric);
    const moved = random() < 0.4 ? [one] : combined(one, pick(others));
    if (moved.length === 0) return like;
    const value = pick(moved);
    const grid = gridOf(current);
    if (grid === undefined || random() < 0.5) return value;
    try { return grid.at(grid.units(value) + (random() < 0.5 ? 1n : -1n), like); } catch { return like; }
  }

  // The leaves a list of values is not known for, each drawn one of the ways.
  function filled(command: unknown, held: Held): unknown {
    let made = command;
    eachLeaf(schema, command, [], (leaf, value, path) => {
      if (domainIn(leaf).exhaustive) return;
      const way = random();
      if (way < 0.4) return;
      const next = way < 0.7 ? wide(leaf, value) : related(leaf, value, held);
      if (taken(leaf, next)) made = withAt(made, path, next);
    });
    return taken(schema, made) ? made : command;
  }

  // An object of the command replaced by one the state holds, as a command that takes back what an earlier one added names it whole.
  function repeated(current: AnySchema, value: unknown, held: Held): unknown {
    if (value === undefined) return value;
    if (current.kind === "optional") return repeated((current as OptionalSchema<unknown>).schema, value, held);
    if (current.kind === "variants") {
      const tag = tagOf(current as never, value);
      return tag === undefined ? value : { ...repeated((current as AnyVariantsSchema).variants[tag]!, value, held) as object, [(current as AnyVariantsSchema).discriminant]: tag };
    }
    if (current.kind !== "object") return value;
    const made: Record<string, unknown> = { ...value as object };
    for (const [key, field] of Object.entries((current as ObjectSchema<ObjectShape>).shape)) {
      if (field.kind !== "object" || made[key] === undefined) continue;
      const same = held.objects.filter(item => taken(field, item));
      made[key] = same.length === 0 ? repeated(field, made[key], held) : copyOf(pick(same));
    }
    return made;
  }

  // What came of a command where every effect succeeds; `error` where it could not be run to its end, which is left for the walk to meet.
  const outcomeOf = (state: State, command: Command): { readonly key: string; readonly changed: boolean } | { readonly error: true } => {
    try {
      const { steps, state: after } = runMachine(machine, state, command, { maxCommands, fails: () => false });
      const performed = steps.flatMap(step => step.performed ?? []).length > 0;
      const changed = performed || !deepEqual(after, state);
      return { changed, key: JSON.stringify([steps.map(step => [step.refused === undefined ? null : step.refused.replace(/\d+/g, "#"), shapeOf(step.after)]), changed]) };
    } catch (error) {
      if (error instanceof MachineLimitError || error instanceof MachineFailure || isEvaluationLimit(error)) return { error: true };
      throw error;
    }
  };

  // Halves the range between two numbers the machine answers differently until they are neighbours, and gives one of them.
  function edged(state: State, command: Command): Command {
    const places: { readonly grid: Grid; readonly path: Path; readonly value: unknown }[] = [];
    eachLeaf(schema, command, [], (leaf, value, path) => {
      const grid = gridOf(leaf);
      if (grid !== undefined && !domainIn(leaf).exhaustive) places.push({ grid, path, value });
    });
    if (places.length === 0) return command;
    const { grid, path, value } = pick(places);
    const at = (units: bigint) => withAt(command, path, grid.at(units, value)) as Command;
    const answer = (units: bigint): string => {
      const next = at(units);
      if (!taken(schema, next)) return "not a command";
      const outcome = outcomeOf(state, next);
      return "error" in outcome ? "error" : outcome.key;
    };
    let low = pick([-FAR, -1n, 0n, 1n]), high = pick([10n ** 3n, 10n ** 6n, FAR]);
    const from = answer(low);
    if (answer(high) === from) return command;
    while (high - low > 1n) {
      const middle = (low + high) / 2n === low ? low + 1n : (low + high) / 2n;
      if (answer(middle) === from) low = middle; else high = middle;
    }
    const found = [low, high].map(at).filter(item => taken(schema, item));
    return found.length === 0 ? command : pick(found);
  }

  const counts = new Map<string, { accepted: number; refused: number }>(tags.map(tag => [tag, { accepted: 0, refused: 0 }]));
  const seen = new Map<string, { readonly keys: Set<string>; least?: unknown; greatest?: unknown }>();
  const longest = new Map<string, number>();
  const below = (left: unknown, right: unknown): boolean => isDecimal(left) && isDecimal(right) ? left.comparedTo(right) < 0 : (left as number) < (right as number);
  const measured = (value: unknown, path: Path): void => {
    if (Array.isArray(value)) {
      longest.set(shown(path), Math.max(longest.get(shown(path)) ?? 0, value.length));
      value.forEach((item, index) => measured(item, [...path, index]));
    } else if (isPlain(value)) for (const [key, item] of Object.entries(value)) measured(item, [...path, key]);
  };

  // The cases a run draws from. A run that never closes the document is one whose list grows, so half the runs leave some cases out.
  let cases: readonly string[] = tags;
  return {
    startRun(): void {
      cases = tags;
      if (tags.length < 2 || random() < 0.5) return;
      const some = tags.filter(() => random() < 0.5);
      if (some.length > 0) cases = some;
    },
    // One command to run in this state, or none where the schema gave none.
    draw(state: State): Command | undefined {
      const held = heldIn(state);
      const once = (): Command | undefined => {
        const sum = schema as AnyVariantsSchema;
        const tag = tags.length === 0 ? undefined : pick(cases);
        const own = tag === undefined ? drawerOf(schema)() : (inner => inner === undefined ? undefined : { ...inner as object, [sum.discriminant]: tag })(drawerOf(sum.variants[tag]!)());
        if (own === undefined || !taken(schema, own)) return undefined;
        const command = filled(own, held);
        if (random() < 0.3) { const again = repeated(schema, command, held); if (taken(schema, again)) return again as Command; }
        return (random() < 0.25 ? edged(state, command as Command) : command) as Command;
      };
      let command: Command | undefined;
      // A run of refused commands goes nowhere, so most of those are drawn again; some are kept, since a refusal is held to the laws too.
      for (let attempt = 0; attempt < ATTEMPTS; attempt++) {
        command = once() ?? command;
        if (command === undefined) continue;
        if (random() < 0.15) break;
        const outcome = outcomeOf(state, command);
        if ("error" in outcome || outcome.changed) break;
      }
      const parsed = command === undefined ? undefined : machine.command.parse(command);
      return parsed?.success ? parsed.value : undefined;
    },
    note(command: Command, accepted: boolean, state: State): void {
      const name = tagOf(schema as never, command) ?? "command";
      const count = counts.get(name) ?? { accepted: 0, refused: 0 };
      count[accepted ? "accepted" : "refused"]++;
      counts.set(name, count);
      eachLeaf(schema, command, [], (leaf, value, path) => {
        if (domainIn(leaf).exhaustive) return;
        const at = `${tags.length === 0 ? "" : `${name}.`}${shown(path)}`;
        const known = seen.get(at) ?? { keys: new Set<string>() };
        seen.set(at, known);
        if (known.keys.size < DISTINCT_LIMIT) known.keys.add(String(value));
        if (!numeric(value)) return;
        if (known.least === undefined || below(value, known.least)) known.least = value;
        if (known.greatest === undefined || below(known.greatest, value)) known.greatest = value;
      });
      measured(state, ["state"]);
    },
    tried(): TriedCommands {
      return {
        commands: Object.fromEntries([...counts].map(([name, count]) => [name, { ...count }])),
        values: Object.fromEntries([...seen].map(([path, { keys, least, greatest }]) => [path, { distinct: keys.size, ...least === undefined ? {} : { least: String(least), greatest: String(greatest) } }])),
        longest: Object.fromEntries(longest),
      };
    },
  };
}
