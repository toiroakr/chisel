import { SpecificationError } from "./behavior.js";
import { domainOf, integralBounds } from "./domain.js";
import { deepEqual } from "./equal.js";
import { interpret } from "./model.js";
import { constantsOf, pathsRead } from "./rule.js";
import type { Rule } from "./rule.js";
import type { Machine } from "./machine.js";
import type { AnySchema } from "./schema.js";
import { object } from "./schema.js";
import { checks, mulberry32, sampler } from "./world.js";

// How many values a schema holds, where that can be read off it without listing them; undefined where it cannot (an unbounded number, a string).
function sizeOf(schema: AnySchema, limit: number, options: { signedZero?: boolean }): bigint | undefined {
  const s = schema as any;
  // An invariant on a container removes values the product counts, so only an unrefined one is counted.
  if ((schema.kind === "object" || schema.kind === "variants" || schema.kind === "array") && (schema.invariants?.length ?? 0) > 0) return undefined;
  const sum = (items: readonly (bigint | undefined)[]) => items.some(item => item === undefined) ? undefined : (items as bigint[]).reduce((a, b) => a + b, 0n);
  const product = (items: readonly (bigint | undefined)[]) => items.some(item => item === undefined) ? undefined : (items as bigint[]).reduce((a, b) => a * b, 1n);
  switch (schema.kind) {
    case "optional": { const inner = sizeOf(s.schema, limit, options); return inner === undefined ? undefined : inner + 1n; }
    case "object": return product(Object.values(s.shape).map(field => sizeOf(field as AnySchema, limit, options)));
    case "variants": return sum(s.variantTags.map((tag: string) => sizeOf(s.variants[tag], limit, options)));
    case "array": {
      const element = sizeOf(s.element, limit, options);
      const bounds = integralBounds(schema, "length");
      if (element === undefined || bounds.upper === undefined || bounds.upper > 10000) return undefined;
      let total = 0n;
      for (let length = bounds.lower; length <= bounds.upper; length++) total += element ** BigInt(length);
      return total;
    }
    default: {
      const domain = domainOf(schema, limit, [], options);
      return domain.exhaustive ? BigInt(domain.values.length) : undefined;
    }
  }
}

// The schema a start is drawn from: the state's, less the fields `derive` computes (neither drawn nor counted among the candidates).
function drawnSchema(from: NonNullable<Machine<unknown, unknown>["initialFrom"]>): AnySchema {
  const schema = from.schema as AnySchema;
  if (from.derive === undefined) return schema;
  const shape = Object.fromEntries(Object.entries((schema as any).shape).filter(([key]) => !Object.hasOwn(from.derive!, key)));
  return object(shape as never) as AnySchema;
}

// A drawn value with the derived fields set from it, each read from the drawn fields alone.
function withDerived(from: NonNullable<Machine<unknown, unknown>["initialFrom"]>, value: unknown): unknown {
  if (from.derive === undefined || typeof value !== "object" || value === null) return value;
  const derived: Record<string, unknown> = { ...value };
  for (const [key, expression] of Object.entries(from.derive)) {
    const computed = interpret(expression, { state: value });
    if (computed !== undefined) derived[key] = computed;
  }
  return derived;
}

// The completed start, held to the whole `initialFrom.schema` (its object-level invariants included, which the draw schema leaves out) and to the state.
function completed<State>(machine: Machine<State, unknown>, from: NonNullable<Machine<State, unknown>["initialFrom"]>, value: unknown): State | undefined {
  if (from.build !== undefined) {
    const built = interpret(from.build, { state: value });
    if (built === undefined) return undefined;
    // What is written to make a start is a part of the model, so a start the state refuses is a mistake and no draw to be made again.
    const start = machine.state.parse(built);
    if (!start.success) throw new SpecificationError(`Machine ${machine.name} makes a start its state refuses: ${start.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return start.value;
  }
  let full = withDerived(from, value);
  if (from.derive !== undefined) {
    const held = from.schema.parse(full);
    if (!held.success) return undefined;
    full = held.value;
  }
  const parsed = machine.state.parse(full);
  return parsed.success ? parsed.value : undefined;
}

const fieldsOf = (where: unknown): string => {
  try {
    const names = [...new Set(pathsRead(where as Rule).map(path => path.slice(1).join(".")))];
    return names.length <= 6 ? names.join(", ") : `${names.slice(0, 6).join(", ")} and ${names.length - 6} more`;
  } catch { return ""; }
};

export type Starts<State> =
  | { readonly status: "listed"; readonly states: readonly State[] }
  | { readonly status: "too many"; readonly reason: string; readonly candidates: string };

// The starts of a machine as a list: the ones it lists, or every value of its `initialFrom` schema that meets `where`, when the schema holds
// no more than `limit`. Past it the answer is the reason, never a sample, since a check over a sample would claim more than it ran.
export function startsOf<State>(machine: Machine<State, unknown>, limit: number, options: { signedZero?: boolean } = {}): Starts<State> {
  const from = machine.initialFrom;
  if (from === undefined) return { status: "listed", states: machine.initial };
  // `domainOf` counts the candidates it tries (a placeholder and each border beside the values) against its limit, so it is asked for `limit` and a margin
  // and the distinct values it lists are counted here: a schema of exactly `limit` values is then told from one of more.
  const domain = domainOf(drawnSchema(from), Math.min(limit + 64, Number.MAX_SAFE_INTEGER), from.where === undefined ? [] : constantsOf([from.where as never]), options);
  if (!domain.exhaustive || domain.values.length > limit) {
    const size = sizeOf(drawnSchema(from), limit, options);
    const candidates = size === undefined ? `more than ${limit}` : size.toString();
    return { status: "too many", candidates, reason: `initialFrom of ${machine.name} has ${candidates} candidate starts (before where), more than domainLimit (${limit}), so they are not all enumerated` };
  }
  const states = domain.values.map(value => {
    const start = completed(machine, from, value);
    if (start === undefined && from.derive === undefined && from.build === undefined) throw new SpecificationError(`Machine ${machine.name} initialFrom holds a value its state refuses`);
    return start;
  }).filter((state): state is State => state !== undefined)
    .filter(state => from.where === undefined || checks(from.where, { state }));
  if (states.length === 0) throw new SpecificationError(`Machine ${machine.name} starts from no state`);
  return { status: "listed", states };
}

// The machine with its starts listed, or the reason they cannot be.
export function withStarts<T extends { readonly machine: Machine<any, any> }>(specification: T, limit: number, options: { signedZero?: boolean } = {}): { readonly specification: T } | { readonly reason: string; readonly candidates: string } {
  if (specification.machine.initialFrom === undefined) return { specification };
  const starts = startsOf(specification.machine, limit, options);
  if (starts.status === "too many") return { reason: starts.reason, candidates: starts.candidates };
  const { initialFrom: _from, ...machine } = specification.machine;
  return { specification: { ...specification, machine: { ...machine, initial: starts.states } } };
}

// Up to `count` starts (a start drawn twice is kept once, so fewer may come back) drawn from `initialFrom` with the draw `simulateMachine` makes (the same seed gives the same starts), for a machine whose starts
// are too many to list; `candidates` is how many the schema holds before `where`, as `startsOf` words it.
export function sampledStarts<State>(machine: Machine<State, unknown>, count: number, seed: number): readonly State[] {
  const draw = drawStart(machine, mulberry32(seed));
  const starts: State[] = [];
  for (let drawn = 0; drawn < count; drawn++) {
    const start = draw();
    if (!starts.some(other => deepEqual(other, start))) starts.push(start);
  }
  return starts;
}

// A draw of one start at random, from the schema's candidate values; the same random source gives the same start.
export function drawStart<State>(machine: Machine<State, unknown>, random: () => number): () => State {
  const from = machine.initialFrom!;
  const draw = sampler(drawnSchema(from), from.where === undefined ? [] : constantsOf([from.where as never]), random, from.build === undefined ? undefined : 0.5);
  return () => {
    let drawn = 0, parsedCount = 0;
    for (let attempt = 0; attempt < 1000; attempt++) {
      const value = draw();
      // A start made of what is drawn takes any value of the schema, one left out included.
      if (from.build === undefined ? value === undefined : !from.schema.parse(value).success) continue;
      drawn++;
      const start = completed(machine, from, value);
      if (start !== undefined) parsedCount++;
      if (start !== undefined && (from.where === undefined || checks(from.where, { state: start }))) return start;
    }
    // A rare qualifying start the draws missed is no proof that none exists: the schema is listed when it is small enough.
    const listed = startsOf(machine, 10000);
    if (listed.status === "listed") return listed.states[Math.floor(random() * listed.states.length)]!;
    throw new SpecificationError(`Machine ${machine.name} initialFrom drew no start that meets where in 1000 attempts (${drawn} drawn, ${parsedCount} parsed, 0 met where${from.where === undefined ? "" : `; where reads ${fieldsOf(from.where) || "the state"}: a relation between drawn fields holds by chance with a probability that falls with their number, so give the dependent fields in derive instead of drawing them`}), which does not show that none exists`);
  };
}

// The starts as a list, for a reader that works from one: the listed ones, or those of `initialFrom` within `limit`; past it the reader is refused.
export function listedStarts<State>(machine: Machine<State, unknown>, reader: string, limit = 10000, options: { signedZero?: boolean } = {}): readonly State[] {
  const starts = startsOf(machine, limit, options);
  if (starts.status === "too many") throw new SpecificationError(`${reader}: ${starts.reason}`);
  return starts.states;
}
