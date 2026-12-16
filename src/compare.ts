import type { AnyBehavior, BehaviorDeps, BehaviorInput, BehaviorResult, Implementation } from "./behavior.js";
import { performSync } from "./behavior.js";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { SpecificationError } from "./errors.js";

export interface CompareOptions<B extends AnyBehavior, Answer = BehaviorResult<B>> {
  // The existing function, given the model's input as the schema takes it.
  readonly reference: (input: BehaviorInput<B>) => Answer;
  // Reads the model's result as the reference answers; the whole result when left out.
  readonly project?: (result: BehaviorResult<B>) => Answer;
  // The inputs worth comparing, for a domain narrower than the schema's.
  readonly where?: (input: BehaviorInput<B>) => boolean;
  // The dependencies the model is run with, when it declares any.
  readonly deps?: BehaviorDeps<B>;
  // How many inputs the schema may hold before it is too many to run; 100000 when left out.
  readonly limit?: number;
}

export interface Mismatch<Answer> {
  readonly input: unknown;
  readonly expected: Answer;
  readonly actual: Answer;
}

export interface ComparisonReport<Answer> {
  readonly compared: number;
  readonly mismatches: readonly Mismatch<Answer>[];
}

// Every input is tried, so a schema that cannot be listed whole is refused: a field skipped without a word would leave the comparison looking complete.
export function compareWith<B extends AnyBehavior, Answer = BehaviorResult<B>>(
  implementation: Implementation<B>,
  options: CompareOptions<B, Answer>,
): ComparisonReport<Answer> {
  const domain = domainOf(implementation.behavior.input, options.limit ?? 100_000);
  if (!domain.exhaustive) throw new SpecificationError(`${implementation.behavior.name} has an input compareWith cannot enumerate whole (a string, a number without bounds, or more inputs than the limit): narrow the schema, or raise limit`);
  const mismatches: Mismatch<Answer>[] = [];
  let compared = 0;
  for (const value of domain.values) {
    const input = value as BehaviorInput<B>;
    if (options.where !== undefined && !options.where(input)) continue;
    compared += 1;
    const result = performSync(implementation, input, options.deps).result;
    const actual = options.project !== undefined ? options.project(result) : (result as unknown as Answer);
    const expected = options.reference(input);
    if (!deepEqual(expected, actual)) mismatches.push({ input, expected, actual });
  }
  return { compared, mismatches };
}
