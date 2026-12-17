import type { AnyBehavior, BehaviorDeps, BehaviorInput, BehaviorResult, Implementation } from "./behavior.js";
import { performExecutionSync } from "./behavior.js";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { SpecificationError } from "./errors.js";

export interface CompareOptions<B extends AnyBehavior, Answer = BehaviorResult<B>> {
  // The existing function, given the model's input as the schema takes it. It answers a value: a promise is refused.
  readonly reference: (input: BehaviorInput<B>) => Answer;
  // Reads the model's result as the reference answers; the whole result when left out.
  readonly project?: (result: BehaviorResult<B>) => Answer;
  // The inputs worth comparing, for a domain narrower than the schema's. It is applied after the schema is listed, so `limit` counts the inputs before it.
  readonly where?: (input: BehaviorInput<B>) => boolean;
  // The dependencies the model is run with, one fixed value for each: they are not listed as the input is.
  readonly deps?: BehaviorDeps<B>;
  // How many inputs the schema may hold before it is too many to run; 100000 when left out.
  readonly limit?: number;
}

export interface Mismatch<B extends AnyBehavior, Answer> {
  readonly input: BehaviorInput<B>;
  readonly expected: Answer;
  readonly actual: Answer;
}

export interface ComparisonReport<B extends AnyBehavior, Answer> {
  readonly compared: number;
  readonly mismatches: readonly Mismatch<B, Answer>[];
}

// The schema is listed with room to spare, then counted against `limit`: its own limit counts the candidate values it tries (out-of-range probes included), not the inputs it keeps,
// so it is given 64 candidates for each input `limit` allows. That keeps a small `limit` from listing a large schema before refusing it.
const LISTING_CEILING = 10_000_000;
const roomFor = (limit: number) => Math.min(LISTING_CEILING, limit * 64 + 1024);

// The input written as the schema holds it, which JSON.stringify cannot do for a bigint.
const written = (input: unknown) => JSON.stringify(input, (_, value) => typeof value === "bigint" ? `${value}n` : value);

// Told apart by its class, never by its message: a callback may throw a SpecificationError of its own.
class Refusal extends SpecificationError {}

const settled = <T>(value: T, what: string, input: unknown): T => {
  const then = (value as { then?: unknown } | null)?.then;
  if (typeof then === "function") {
    // Refused, so nobody will await it: a rejection left alone would end the process as unhandled.
    Promise.resolve(value).catch(() => undefined);
    throw new Refusal(`${what} answered a promise for ${written(input)}: compareWith compares values, so await it in the callback and return the value`);
  }
  return value;
};

// Every input is tried, so a schema that cannot be listed whole is refused: a field skipped without a word would leave the comparison looking complete.
export function compareWith<B extends AnyBehavior>(implementation: Implementation<B>, options: CompareOptions<B, BehaviorResult<B>> & { readonly project?: undefined }): ComparisonReport<B, BehaviorResult<B>>;
export function compareWith<B extends AnyBehavior, Answer>(implementation: Implementation<B>, options: CompareOptions<B, Answer> & { readonly project: (result: BehaviorResult<B>) => Answer }): ComparisonReport<B, Answer>;
export function compareWith<B extends AnyBehavior, Answer>(
  implementation: Implementation<B>,
  options: CompareOptions<B, Answer>,
): ComparisonReport<B, Answer> {
  const name = implementation.behavior.name;
  const limit = options.limit ?? 100_000;
  const domain = domainOf(implementation.behavior.input, roomFor(limit), [], { signedZero: true });
  if (!domain.exhaustive || domain.values.length > limit) {
    throw new SpecificationError(`${name} has an input compareWith cannot enumerate whole (a string, a number without bounds, a record, or more than ${limit} inputs): narrow the schema, or raise limit`);
  }
  const mismatches: Mismatch<B, Answer>[] = [];
  let compared = 0;
  for (const value of domain.values) {
    const input = value as BehaviorInput<B>;
    if (options.where !== undefined && !settled(options.where(input), "where", input)) continue;
    compared += 1;
    try {
      const result = performExecutionSync(implementation, input, options.deps).result;
      const actual = options.project !== undefined ? settled(options.project(result), "project", input) : (result as unknown as Answer);
      const expected = settled(options.reference(input), "reference", input);
      if (!deepEqual(expected, actual)) mismatches.push({ input, expected, actual });
    } catch (error) {
      if (error instanceof Refusal) throw error;
      throw new SpecificationError(`${name} failed on ${written(input)}: ${error instanceof Error ? error.message : String(error)}`);
    }
  }
  return { compared, mismatches };
}
