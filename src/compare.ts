import type { AnyBehavior, BehaviorDeps, BehaviorInput, BehaviorResult, Implementation, SuppliedDeps } from "./behavior.js";
import { performExecution, performExecutionSync } from "./behavior.js";
import { kept, wholeDomain, writtenValue } from "./domain.js";
import { deepEqual } from "./equal.js";
import { SpecificationError, taking } from "./errors.js";

export interface InputsOptions<B extends AnyBehavior> {
  // The inputs worth comparing, for a domain narrower than the schema's. It is applied after the schema is listed, so `limit` counts the inputs before it.
  readonly where?: (input: BehaviorInput<B>) => boolean;
  // How many inputs the schema may hold before it is too many to run; 100000 when left out.
  readonly limit?: number;
}

export interface CompareOptions<B extends AnyBehavior, Answer = BehaviorResult<B>> extends InputsOptions<B> {
  // The existing function, given the model's input as the schema takes it. It answers a value: `compareWithAsync` takes one that answers a promise.
  readonly reference: (input: BehaviorInput<B>) => Answer;
  // Reads the model's result as the reference answers; the whole result when left out.
  readonly project?: (result: BehaviorResult<B>) => Answer;
  // The dependencies the model is run with, one fixed value for each: they are not listed as the input is.
  readonly deps?: BehaviorDeps<B>;
}

export interface CompareAsyncOptions<B extends AnyBehavior, Answer = BehaviorResult<B>> extends InputsOptions<B> {
  // The existing function, which may answer a promise. It is awaited before the next input is run.
  readonly reference: (input: BehaviorInput<B>) => Answer | PromiseLike<Answer>;
  readonly project?: (result: BehaviorResult<B>) => Answer | PromiseLike<Answer>;
  // As `perform` takes them: a function dependency may answer a promise.
  readonly deps?: SuppliedDeps<B>;
}

export interface Mismatch<B extends AnyBehavior, Answer> {
  readonly input: BehaviorInput<B>;
  // What each side answered, the model's read through `project`. Neither is taken to be the right one.
  readonly model: Answer;
  readonly reference: Answer;
  // The earlier names of `reference` and `model`.
  readonly expected: Answer;
  readonly actual: Answer;
}

export interface ComparisonReport<B extends AnyBehavior, Answer> {
  readonly compared: number;
  readonly mismatches: readonly Mismatch<B, Answer>[];
}

// Told apart by its class, never by its message: a callback may throw a SpecificationError of its own.
class Refusal extends SpecificationError {}

const settled = <T>(value: T, what: string, input: unknown): T => {
  const then = (value as { then?: unknown } | null)?.then;
  if (typeof then === "function") {
    // Refused, so nobody will await it: a rejection left alone would end the process as unhandled.
    Promise.resolve(value).catch(() => undefined);
    throw new Refusal(`${what} answered a promise for ${writtenValue(input)}: compareWith compares values, so compare with compareWithAsync, which awaits it`);
  }
  return value;
};

const failed = (name: string, input: unknown, error: unknown) =>
  error instanceof Refusal ? error : new SpecificationError(`${name} failed on ${writtenValue(input)}: ${error instanceof Error ? error.message : String(error)}`);

const mismatch = <B extends AnyBehavior, Answer>(input: BehaviorInput<B>, model: Answer, reference: Answer): Mismatch<B, Answer> =>
  ({ input, model, reference, expected: reference, actual: model });

// Every input is tried, so a schema that cannot be listed whole is refused: a field skipped without a word would leave the comparison looking complete.
function listedFor<B extends AnyBehavior>(who: string, definition: B, options: InputsOptions<B>): BehaviorInput<B>[] {
  const limit = options.limit ?? 100_000;
  const values = wholeDomain(definition.input, limit, { signedZero: true }) as readonly BehaviorInput<B>[] | undefined;
  if (values === undefined) {
    throw new SpecificationError(`${definition.name} has an input ${who} cannot enumerate whole (a string, a number without bounds, a record, or more than ${limit} inputs): narrow the schema, or raise limit`);
  }
  const { where } = options;
  return where === undefined ? [...values] : values.filter(input => kept(where(input), input));
}

// The inputs `compareWith` runs for the same `where` and `limit`, in the order it runs them.
export function inputsOf<B extends AnyBehavior>(of: Implementation<B> | B, options: InputsOptions<B> = {}): BehaviorInput<B>[] {
  taking("inputsOf", ["implementation", "behavior"], "a behavior or an implementation (what behavior or implement returns)", of);
  return listedFor("inputsOf", (of.kind === "implementation" ? of.behavior : of) as B, options);
}

export function compareWith<B extends AnyBehavior>(implementation: Implementation<B>, options: CompareOptions<B, BehaviorResult<B>> & { readonly project?: undefined }): ComparisonReport<B, BehaviorResult<B>>;
export function compareWith<B extends AnyBehavior, Answer>(implementation: Implementation<B>, options: CompareOptions<B, Answer> & { readonly project: (result: BehaviorResult<B>) => Answer }): ComparisonReport<B, Answer>;
export function compareWith<B extends AnyBehavior, Answer>(
  implementation: Implementation<B>,
  options: CompareOptions<B, Answer>,
): ComparisonReport<B, Answer> {
  taking("compareWith", ["implementation"], "an implementation (what implement returns)", implementation);
  const name = implementation.behavior.name;
  const inputs = listedFor("compareWith", implementation.behavior, options);
  const mismatches: Mismatch<B, Answer>[] = [];
  for (const input of inputs) {
    try {
      const result = performExecutionSync(implementation, input, options.deps).result;
      const model = options.project !== undefined ? settled(options.project(result), "project", input) : (result as unknown as Answer);
      const reference = settled(options.reference(input), "reference", input);
      if (!deepEqual(reference, model)) mismatches.push(mismatch(input, model, reference));
    } catch (error) {
      throw failed(name, input, error);
    }
  }
  return { compared: inputs.length, mismatches };
}

// `compareWith` for code that answers a promise: one input at a time, in the order `inputsOf` lists them, each side awaited before the next input is run.
export function compareWithAsync<B extends AnyBehavior>(implementation: Implementation<B>, options: CompareAsyncOptions<B, BehaviorResult<B>> & { readonly project?: undefined }): Promise<ComparisonReport<B, BehaviorResult<B>>>;
export function compareWithAsync<B extends AnyBehavior, Answer>(implementation: Implementation<B>, options: CompareAsyncOptions<B, Answer> & { readonly project: (result: BehaviorResult<B>) => Answer | PromiseLike<Answer> }): Promise<ComparisonReport<B, Answer>>;
export async function compareWithAsync<B extends AnyBehavior, Answer>(
  implementation: Implementation<B>,
  options: CompareAsyncOptions<B, Answer>,
): Promise<ComparisonReport<B, Answer>> {
  taking("compareWithAsync", ["implementation"], "an implementation (what implement returns)", implementation);
  const name = implementation.behavior.name;
  const inputs = listedFor("compareWithAsync", implementation.behavior, options);
  const mismatches: Mismatch<B, Answer>[] = [];
  for (const input of inputs) {
    try {
      const result = (await performExecution(implementation, input, options.deps)).result;
      const model = options.project !== undefined ? await options.project(result) : (result as unknown as Answer);
      const reference = await options.reference(input);
      if (!deepEqual(reference, model)) mismatches.push(mismatch(input, model, reference));
    } catch (error) {
      throw failed(name, input, error);
    }
  }
  return { compared: inputs.length, mismatches };
}
