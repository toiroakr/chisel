import { SpecificationError } from "./behavior.js";
import { domainOf, integralBounds } from "./domain.js";
import { constantsOf } from "./rule.js";
import type { Machine } from "./machine.js";
import type { AnySchema } from "./schema.js";
import { checks, sampler } from "./world.js";

// How many values a schema holds, where that can be read off it without listing them; undefined where it cannot (an unbounded number, a string).
function sizeOf(schema: AnySchema, limit: number): bigint | undefined {
  const s = schema as any;
  const sum = (items: readonly (bigint | undefined)[]) => items.some(item => item === undefined) ? undefined : (items as bigint[]).reduce((a, b) => a + b, 0n);
  const product = (items: readonly (bigint | undefined)[]) => items.some(item => item === undefined) ? undefined : (items as bigint[]).reduce((a, b) => a * b, 1n);
  switch (schema.kind) {
    case "optional": { const inner = sizeOf(s.schema, limit); return inner === undefined ? undefined : inner + 1n; }
    case "object": return product(Object.values(s.shape).map(field => sizeOf(field as AnySchema, limit)));
    case "variants": return sum(s.variantTags.map((tag: string) => sizeOf(s.variants[tag], limit)));
    case "array": {
      const element = sizeOf(s.element, limit);
      const bounds = integralBounds(schema, "length");
      if (element === undefined || bounds.upper === undefined || bounds.upper > 10000) return undefined;
      let total = 0n;
      for (let length = bounds.lower; length <= bounds.upper; length++) total += element ** BigInt(length);
      return total;
    }
    default: {
      const domain = domainOf(schema, limit);
      return domain.exhaustive ? BigInt(domain.values.length) : undefined;
    }
  }
}

export type Starts<State> =
  | { readonly status: "listed"; readonly states: readonly State[] }
  | { readonly status: "too many"; readonly reason: string };

// The starts of a machine as a list: the ones it lists, or every value of its `initialFrom` schema that meets `where`, when the schema holds
// no more than `limit`. Past it the answer is the reason, never a sample, since a check over a sample would claim more than it ran.
export function startsOf<State>(machine: Machine<State, unknown>, limit: number): Starts<State> {
  const from = machine.initialFrom;
  if (from === undefined) return { status: "listed", states: machine.initial };
  const domain = domainOf(from.schema as AnySchema, limit, from.where === undefined ? [] : constantsOf([from.where as never]));
  if (!domain.exhaustive) {
    const size = sizeOf(from.schema as AnySchema, limit);
    return { status: "too many", reason: `initialFrom of ${machine.name} holds ${size === undefined ? `more than ${limit}` : size.toString()} starts, more than domainLimit (${limit}), so they are not all enumerated` };
  }
  const states = domain.values.map(value => { const parsed = machine.state.parse(value); if (!parsed.success) throw new SpecificationError(`Machine ${machine.name} initialFrom holds a value its state refuses`); return parsed.value; })
    .filter(state => from.where === undefined || checks(from.where, state));
  if (states.length === 0) throw new SpecificationError(`Machine ${machine.name} starts from no state`);
  return { status: "listed", states };
}

// The machine with its starts listed, or the reason they cannot be.
export function withStarts<T extends { readonly machine: Machine<any, any> }>(specification: T, limit: number): { readonly specification: T } | { readonly reason: string } {
  if (specification.machine.initialFrom === undefined) return { specification };
  const starts = startsOf(specification.machine, limit);
  if (starts.status === "too many") return { reason: starts.reason };
  const { initialFrom: _from, ...machine } = specification.machine;
  return { specification: { ...specification, machine: { ...machine, initial: starts.states } } };
}

// A draw of one start at random, from the schema's candidate values; the same random source gives the same start.
export function drawStart<State>(machine: Machine<State, unknown>, random: () => number): () => State {
  const from = machine.initialFrom!;
  const draw = sampler(from.schema as AnySchema, from.where === undefined ? [] : constantsOf([from.where as never]), random);
  return () => {
    for (let attempt = 0; attempt < 1000; attempt++) {
      const value = draw();
      if (value === undefined) continue;
      const parsed = machine.state.parse(value);
      if (parsed.success && (from.where === undefined || checks(from.where, parsed.value))) return parsed.value;
    }
    throw new SpecificationError(`Machine ${machine.name} initialFrom drew no start that meets where in 1000 attempts`);
  };
}

// The listed starts, for a reader that cannot work from a schema: it refuses a machine that gives `initialFrom` rather than read no start at all.
export function listedStarts<State>(machine: Machine<State, unknown>, reader: string): readonly State[] {
  if (machine.initialFrom !== undefined) throw new SpecificationError(`${reader} needs the starts of machine ${machine.name} listed, but it gives initialFrom`);
  return machine.initial;
}
