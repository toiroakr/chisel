import { InvalidInputError } from "./errors.js";
import { invokeDependency } from "./dependency.js";
import { DATA, isPromiseLike, snapshotValue } from "./data.js";
import { CONSTANT_CASE, choicesOf, interpret, childrenOf, independentParts, guardsOf, inlineInputBindings, modelDependencyIssue, nodeOf, translationOf, model } from "./model.js";
import type { Template, Translation } from "./model.js";
import { SINGLE_CASE, SINGLE_INPUT, singleTable } from "./single-input.js";
import type { DeclaredDependencies, Resolved, Supplied } from "./dependency.js";
import type {
  AnySchema,
  AnyVariantsSchema,
  VariantsSchema,
  EnumSchema,
  Infer,
  ObjectSchema,
  ObjectShape,
  OptionalSchema,
  Schema,
  Tags,
  VariantOf,
} from "./schema.js";
import type {
  CompareRule,
  ComparisonObserver,
  Distinction,
  Rule,
  Term,
  TermOf,
} from "./rule.js";
import {
  DEPS,
  describeRule,
  holds,
  readOperand,
  rootTerm,
  selfTerm,
  depsTerm,
  withDeps,
  termData,
  pathsRead, rootsRead, positionOf, describeTerm,
} from "./rule.js";
import { conditionOf } from "./rule.js";
import type { Condition } from "./rule.js";
import { declarationChecks } from "./hooks.js";
import type { ProtocolRule, ProtocolRules } from "./protocol.js";
import { SpecificationError, TodoDecision, formatIssues } from "./errors.js";
import { isVariantsSchema, schemaAtPath, tagOf, variants } from "./schema.js";
import { IS, ONE_OF } from "./is-key.js";
import type { Is, OneOf } from "./is.js";

export interface Execution<Result, Effect> {
  readonly result: Result;
  readonly effects: readonly Effect[];
}

export interface Todo {
  readonly kind: "todo";
  readonly reason: string;
}

export interface Callback<Input, Result, Effect, Deps = unknown> {
  readonly kind: "callback";
  readonly id: string;
  run(input: Input, deps: Deps): Execution<Result, Effect> | Promise<Execution<Result, Effect>>;
}

export interface Guard<Input, Result, Effect, Deps = unknown> {
  readonly kind: "guard";
  readonly condition: Rule;
  orElse(input: Input, deps: Deps): Execution<Result, Effect>;
}

export type Handler<Input, Result, Effect, Deps = unknown> = {
  bivariant(input: Input, deps: Deps): Execution<Result, Effect>;
}["bivariant"];

export interface Match<Input, Result, Effect, Deps = unknown> {
  readonly kind: "match";
  readonly on: Term<string>;
  readonly cases: Readonly<Record<string, Handler<Input, Result, Effect, Deps>>>;
}

export type Otherwise<Input, Result, Effect, Deps = unknown> =
  | Handler<Input, Result, Effect, Deps>
  | Match<Input, Result, Effect, Deps>;

// What the analyses can read of a case: the body `model()` builds, and the one `action()` builds from its guards. A function written by hand is a `Callback`.
export interface ModelBody<Input, Result, Effect, Deps = unknown> {
  // The model as the analyses read it: with what its bindings hold read where
  // they are read, so a choice on a bound field is a guard on that field.
  readonly expression?: unknown;
  // The model as written, which is what runs where `expression` was rewritten,
  // and the rules and nodes of the one standing for those of the other, so a run
  // is recorded in the terms the analyses read.
  readonly runs?: unknown;
  readonly translate?: Translation;
  readonly kind: "model";
  readonly id: string;
  readonly guards: readonly Guard<Input, Result, Effect, Deps>[];
  readonly otherwise: Otherwise<Input, Result, Effect, Deps>;
}

export type Branch = Distinction | Match<unknown, unknown, unknown>;

export interface ControlPolicy {
  readonly execution: "direct" | "outbox" | "queue";
  readonly idempotency: "required" | "not-required";
  readonly compensation: "automatic" | "manual" | "none";
  readonly exposure?: "normal" | "shadow" | "canary";
}

export type ControlTable<Effects extends AnyVariantsSchema> = Readonly<
  Partial<Record<Tags<Effects>, ControlPolicy | Todo>>
>;

export interface EnsuresClause {
  readonly name: string;
  readonly cases: readonly string[] | undefined;
  readonly rule: Rule;
}

type Answer<ResultSchema extends Schema<unknown>> = ResultSchema extends AnyVariantsSchema ? Tags<ResultSchema> : Infer<ResultSchema>;

export interface EnsuresBuilder<Input, ResultSchema extends Schema<unknown>> {
  when<Tag extends Tags<ResultSchema>>(
    name: string,
    cases: readonly Tag[],
    rule: (input: TermOf<Input>, value: TermOf<VariantOf<ResultSchema, Tag>>) => Rule,
  ): EnsuresClause;
  always(
    name: string,
    rule: (input: TermOf<Input>, value: TermOf<Infer<ResultSchema>>) => Rule,
  ): EnsuresClause;
  // The answer (the case's name where the result is a sum), or none of the answers of a c.oneOf, is never given when the condition holds of the input.
  never(name: string, condition: Is, answer: Answer<ResultSchema> | OneOf<Answer<ResultSchema>>): EnsuresClause;
  // The answer, or one of the answers of a c.oneOf, is given only when the condition holds of the input.
  only(name: string, answer: Answer<ResultSchema> | OneOf<Answer<ResultSchema>>, condition: Is): EnsuresClause;
}

export interface Behavior<
  InputSchema extends AnyVariantsSchema,
  ResultSchema extends Schema<unknown>,
  EffectSchema extends AnyVariantsSchema,
  Requires extends DeclaredDependencies = {},
> {
  readonly kind: "behavior";
  readonly name: string;
  // What the behavior does, for the people reading the specification.
  readonly description?: string;
  readonly input: InputSchema;
  readonly result: ResultSchema;
  readonly effects: EffectSchema;
  // Set when the behavior was declared without `effects`: it answers its result itself.
  readonly effectless?: true;
  readonly dependencies: Requires;
  readonly ensures: readonly EnsuresClause[];
  // What it says of the order and the conditions of its calls; absent when it says nothing.
  readonly protocol?: readonly ProtocolRule[];
  readonly disregards: Readonly<Record<string, readonly (readonly string[])[]>>;
}

type KeysOfEvery<T> = T extends unknown ? keyof T : never;

type ValueAt<T, K> = T extends unknown ? (K extends keyof T ? T[K] : never) : never;

type Merged<T, Keys extends PropertyKey> = { readonly [K in Keys]: ValueAt<T, K> };

type Fielded<T> = Merged<T, KeysOfEvery<T>>;

type Disregarded<T> = (input: TermOf<T>) => readonly Term<unknown>[];

export type Disregards<InputSchema extends AnyVariantsSchema> = {
  readonly [Key in Tags<InputSchema> | "$default"]?: Key extends Tags<InputSchema>
    ? Disregarded<VariantOf<InputSchema, Key>>
    : Disregarded<Fielded<Infer<InputSchema>>>;
};

export interface Effectless {
  readonly effectless: true;
}

// What perform answers: the result itself where the behavior declares no effects, else the result with its effects.
export type Answered<B extends AnyBehavior> = B extends Effectless
  ? BehaviorResult<B>
  : Execution<BehaviorResult<B>, BehaviorEffect<B>>;

export type AnyBehavior = Behavior<AnyVariantsSchema, Schema<unknown>, AnyVariantsSchema, DeclaredDependencies>;

export type BehaviorInput<B> = B extends { readonly input: infer Input } ? Infer<Input> : never;
export type BehaviorResult<B> = B extends { readonly result: infer Result }
  ? Infer<Result>
  : never;
export type BehaviorEffect<B> = B extends { readonly effects: infer Effect }
  ? Infer<Effect>
  : never;
export type BehaviorDeps<B> = B extends { readonly dependencies: infer Requires }
  ? Resolved<Requires>
  : never;
// The dependencies a caller hands `perform`: a function may answer a promise.
export type SuppliedDeps<B> = B extends { readonly dependencies: infer Requires }
  ? Supplied<Requires>
  : never;

export type ImplementationCases<B extends AnyBehavior> = {
  readonly [Tag in Tags<B["input"]>]:
    | Callback<VariantOf<B["input"], Tag>, BehaviorResult<B>, BehaviorEffect<B>, BehaviorDeps<B>>
    | ModelBody<
        VariantOf<B["input"], Tag>,
        BehaviorResult<B>,
        BehaviorEffect<B>,
        BehaviorDeps<B>
      >
    | Todo;
};

export interface Implementation<B extends AnyBehavior> {
  readonly kind: "implementation";
  readonly behavior: B;
  readonly cases: ImplementationCases<B>;
  readonly controls: ControlTable<B["effects"]>;
  readonly pipeline?: readonly [Implementation<AnyBehavior>, Implementation<AnyBehavior>];
  readonly external?: { readonly reason: string };
}

export type AnyImplementation = Implementation<AnyBehavior>;

export { SpecificationError };

export { TodoDecision };

export function match<Input, Result, Effect, Deps = unknown, Tag extends string = string>(
  select: (input: TermOf<Input>) => Term<Tag>,
  cases: {
    readonly [Case in Tag]: (input: Input, deps: Deps) => Execution<Result, Effect>;
  },
): Match<Input, Result, Effect, Deps> {
  return { kind: "match", on: select(selfTerm<Input>()), cases };
}

export type ValueDepsOf<Deps> = {
  readonly [K in keyof Deps as Deps[K] extends (...args: never[]) => unknown ? never : K]: Deps[K];
};

export function action<Input, Result, Effect, Deps = unknown>(
  id: string,
  body: {
    readonly guards?: (
      input: TermOf<NoInfer<Input>>,
      deps: TermOf<ValueDepsOf<NoInfer<Deps>>>,
    ) => readonly Guard<NoInfer<Input>, NoInfer<Result>, NoInfer<Effect>, NoInfer<Deps>>[];
    readonly run: Otherwise<NoInfer<Input>, NoInfer<Result>, NoInfer<Effect>, NoInfer<Deps>>;
  },
): ModelBody<Input, Result, Effect, Deps> {
  return {
    kind: "model",
    id,
    guards:
      body.guards?.(selfTerm<NoInfer<Input>>(), depsTerm<ValueDepsOf<NoInfer<Deps>>>()) ?? [],
    otherwise: body.run,
  };
}

export function todo(reason = "not decided yet"): Todo {
  return { kind: "todo", reason };
}

// What a row writes for an answer it states only the case of, as Souther's bare
// case name `-> Submitted` asserts the arm and none of its fields.
declare const caseOnlyBrand: unique symbol;

export interface CaseOnly<Tag extends string = string> {
  readonly kind: "case";
  readonly case: Tag;
  // Not structural: only caseOf writes the mark isCaseOnly reads at run time.
  readonly [caseOnlyBrand]: true;
}

const caseOnlyMark = Symbol.for("chisel.caseOf");

export function caseOf<const Tag extends string>(tag: Tag): CaseOnly<Tag> {
  return Object.defineProperty({ kind: "case", case: tag }, caseOnlyMark, { value: true }) as CaseOnly<Tag>;
}

export function isCaseOnly(value: unknown): value is CaseOnly {
  return typeof value === "object" && value !== null && (value as Record<symbol, unknown>)[caseOnlyMark] === true;
}

export function isTodo(value: unknown): value is Todo {
  return (
    typeof value === "object" &&
    value !== null &&
    (value as Readonly<Record<string, unknown>>).kind === "todo"
  );
}

// A behavior takes a sum of cases, or one object, which it holds as a sum of the one case `input`.
export type SingleInput<Input extends ObjectSchema<ObjectShape>> = VariantsSchema<typeof SINGLE_INPUT, { readonly [SINGLE_CASE]: Input }>;
export type InputOf<Input> = Input extends AnyVariantsSchema ? Input : Input extends ObjectSchema<ObjectShape> ? SingleInput<Input> : never;
type InputSchemas = AnyVariantsSchema | ObjectSchema<ObjectShape>;

type BehaviorOptions<
  InputSchema extends InputSchemas,
  ResultSchema extends Schema<unknown>,
  Requires extends DeclaredDependencies,
> = {
  readonly description?: string;
  readonly input: InputSchema;
  readonly result: ResultSchema;
  readonly dependencies?: Requires;
  readonly ensures?: (
    clause: EnsuresBuilder<Infer<InputSchema>, ResultSchema>,
  ) => readonly EnsuresClause[];
  readonly disregards?: Disregards<NoInfer<InputOf<InputSchema>>>;
};

export type NoEffects = VariantsSchema<"effect", {}>;

// What a model answers: the effects may be left out where the behavior declares none.
export type ModelAnswer<Result, Effect> = [Effect] extends [never]
  ? { readonly result: Result; readonly effects?: readonly never[] }
  : Execution<Result, Effect>;

export function behavior<
  const InputSchema extends InputSchemas,
  const ResultSchema extends Schema<unknown>,
  const Requires extends DeclaredDependencies = {},
>(name: string, options: BehaviorOptions<InputSchema, ResultSchema, Requires> & { readonly effects?: undefined }): Behavior<InputOf<InputSchema>, ResultSchema, NoEffects, Requires> & Effectless;
export function behavior<
  const InputSchema extends InputSchemas,
  const ResultSchema extends Schema<unknown>,
  const EffectSchema extends AnyVariantsSchema,
  const Requires extends DeclaredDependencies = {},
>(name: string, options: BehaviorOptions<InputSchema, ResultSchema, Requires> & { readonly effects: EffectSchema }): Behavior<InputOf<InputSchema>, ResultSchema, EffectSchema, Requires>;
export function behavior(name: string, declared: unknown): AnyBehavior {
  const asWritten = declared as BehaviorOptions<InputSchemas, Schema<unknown>, DeclaredDependencies> & { readonly effects?: AnyVariantsSchema };
  const options = { ...asWritten, input: isVariantsSchema(asWritten.input as AnySchema) ? asWritten.input : variants(SINGLE_INPUT, singleTable(asWritten.input as ObjectSchema<ObjectShape>)) } as BehaviorOptions<AnyVariantsSchema, Schema<unknown>, DeclaredDependencies> & { readonly effects?: AnyVariantsSchema };
  if (options.input.variantTags.includes("$default")) {
    throw new SpecificationError(`${name} cannot take a case named $default`);
  }
  if (Object.hasOwn(options, "requires")) {
    throw new SpecificationError(`${name} no longer takes requires; declare its dependencies under dependencies`);
  }
  if (Object.keys(options.dependencies ?? {}).length && (options.input.discriminant === DEPS || options.input.variantTags.some(tag => Object.hasOwn(options.input.variants[tag]!.shape, DEPS)))) {
    throw new SpecificationError("#deps is reserved when dependencies are declared");
  }
  const clauses = options.ensures?.(ensuresBuilder(options.result)) ?? [];
  const repeated = clauses.find(
    (clause, index) => clauses.findIndex(other => other.name === clause.name) !== index,
  );
  if (repeated !== undefined) {
    throw new SpecificationError(`Ensures ${repeated.name} is declared more than once`);
  }
  for (const clause of clauses) {
    const roots = rootsRead(clause.rule);
    if (!roots.has("input") || !roots.has("value")) {
      throw new SpecificationError(
        `Ensures ${clause.name} must relate the input to the answer`,
      );
    }
    const found = declarationChecks.ensures?.(clause, options);
    if (found !== undefined) {
      throw new SpecificationError(`Ensures ${clause.name} ${found}`);
    }
  }
  const written = options.disregards ?? {};
  let disregarded: Readonly<Record<string, readonly (readonly string[])[]>> | undefined;
  const disregards = () => {
    if (disregarded === undefined && declarationChecks.disregards !== undefined) disregarded = declarationChecks.disregards(name, options.input, written);
    return disregarded ?? {};
  };
  disregards();
  return {
    kind: "behavior",
    name,
    ...(options.description === undefined ? {} : { description: options.description }),
    input: options.input,
    result: options.result,
    effects: options.effects ?? variants("effect", {}),
    ...(options.effects === undefined ? { effectless: true as const } : {}),
    dependencies: options.dependencies ?? {},
    ensures: clauses,
    get disregards() {
      return disregards();
    },
  };
}

function ensuresBuilder<Input, ResultSchema extends Schema<unknown>>(result: ResultSchema): EnsuresBuilder<
  Input,
  ResultSchema
> {
  const build = (
    name: string,
    cases: readonly string[] | undefined,
    rule: (input: never, value: never) => Rule,
  ): EnsuresClause => ({
    name,
    cases,
    rule: rule(rootTerm("input") as never, rootTerm("value") as never),
  });
  // The rule that the answer is none of the values written (the case's name for a sum, every value of a c.oneOf).
  const differsFrom = (answer: unknown, value: unknown): Rule & Condition => {
    const answered = (isVariantsSchema(result) ? (value as Record<string, unknown>)[result.discriminant] : value) as { $ne(other: unknown): Rule & Condition };
    const listed = typeof answer === "object" && answer !== null && ONE_OF in answer ? (answer as { readonly [ONE_OF]: readonly unknown[] })[ONE_OF] : [answer];
    return listed.length === 1 ? answered.$ne(listed[0]) : conditionOf({ kind: "and", rules: listed.map(each => answered.$ne(each)) });
  };
  // `never`: the answer differs wherever the condition holds; `only`: the answer differs wherever the condition does not.
  const ruled = (name: string, condition: Is, answer: unknown, never: boolean): EnsuresClause => build(name, undefined, (input, value) => {
    const differs = differsFrom(answer, value);
    const when = condition[IS](input);
    if (typeof when === "boolean") return when === never ? differs : conditionOf({ kind: "or", rules: [differs, conditionOf({ kind: "not", rule: differs })] });
    return conditionOf({ kind: "or", rules: [never ? conditionOf({ kind: "not", rule: when }) : when, differs] });
  });
  return {
    when: (name, cases, rule) => build(name, cases, rule as never),
    always: (name, rule) => build(name, undefined, rule as never),
    never: (name, condition, answer) => ruled(name, condition, answer, true),
    only: (name, answer, condition) => ruled(name, condition, answer, false),
  };
}

export function brokenEnsures(
  definition: AnyBehavior,
  input: unknown,
  result: unknown,
): EnsuresClause | undefined {
  const tag = isVariantsSchema(definition.result) ? tagOf(definition.result, result) : undefined;
  return definition.ensures.find(
    clause =>
      (clause.cases === undefined || (tag !== undefined && clause.cases.includes(tag))) &&
      !holds(clause.rule, { input, value: result }),
  );
}

type CaseDecision<B extends AnyBehavior, Input> =
  | Callback<Input, BehaviorResult<B>, BehaviorEffect<B>, BehaviorDeps<B>>
  | ModelBody<Input, BehaviorResult<B>, BehaviorEffect<B>, BehaviorDeps<B>>
  | Todo;

export type CasesWithDefault<B extends AnyBehavior> =
  | ImplementationCases<B>
  | (Partial<ImplementationCases<B>> & {
      readonly $default: CaseDecision<B, BehaviorInput<B>>;
    });

// How the one case of a single input is decided, written as a function of the input: it answers the result itself where the behavior declares no effects, else the result with its effects.
export type SingleModel<B extends AnyBehavior> = (
  input: TermOf<BehaviorInput<B>>,
  deps: TermOf<BehaviorDeps<B>>,
) => Template<B extends Effectless ? BehaviorResult<B> : ModelAnswer<BehaviorResult<B>, BehaviorEffect<B>>>;

// A behavior whose input is one object is implemented by `model` and no cases; every other is implemented by its cases.
export type ImplementOptions<B extends AnyBehavior> = {
  readonly controls?: ControlTable<B["effects"]>;
  readonly constructs?: readonly Schema<unknown>[];
} & (B["input"]["discriminant"] extends typeof SINGLE_INPUT
  ? { readonly model: SingleModel<B> | Todo | Callback<BehaviorInput<B>, BehaviorResult<B>, BehaviorEffect<B>, BehaviorDeps<B>> }
  : { readonly cases: CasesWithDefault<B> });

export function implement<B extends AnyBehavior>(definition: B, options: NoInfer<ImplementOptions<B>>): Implementation<NoInfer<B>>;
export function implement(
  definition: AnyBehavior,
  declared: { readonly cases?: CasesWithDefault<AnyBehavior>; readonly model?: ((input: never, deps: never) => unknown) | Todo | Callback<never, unknown, unknown, never>; readonly controls?: ControlTable<AnyVariantsSchema>; readonly constructs?: readonly Schema<unknown>[] },
): Implementation<AnyBehavior> {
  const options = { ...declared, cases: declared.cases === undefined || declared.model !== undefined ? singleCase(definition, declared) : declared.cases };
  const written = casesWithoutDefault(definition, options.cases);
  const writtenTags = new Map<unknown, string[]>();
  for (const [tag, decision] of Object.entries(written) as [string, unknown][]) {
    writtenTags.set(decision, [...(writtenTags.get(decision) ?? []), tag]);
  }
  const analysed = new Map<unknown, unknown>();
  for (const [decision, tags] of writtenTags) {
    const rules = decision as ImplementationCases<AnyBehavior>[string];
    if (rules.kind !== "model" || rules.runs === undefined) continue;
    // Partial rules treat missing operands as satisfied. Table rows must
    // therefore read required fields even without the optional check hooks.
    for (const choice of choicesOf(rules.runs)) {
      if (!choice.tableRows) continue;
      for (const path of pathsRead(choice.condition)) {
        if (path.length === 1 && path[0] === definition.input.discriminant && path[0] !== SINGLE_INPUT) continue;
        for (const tag of tags) {
          let field: Schema<unknown> = definition.input.variants[tag]!;
          for (const key of path) {
            const shape = field.kind === "object" ? (field as ObjectSchema<ObjectShape>).shape : undefined;
            if (!shape || !Object.hasOwn(shape, key) || shape[key]!.kind === "optional") {
              throw new SpecificationError(`Table condition requires a declared, required field at $.${path.join(".")}`);
            }
            field = shape[key]!;
          }
        }
      }
    }
    const id = CONSTANT_CASE in rules ? `constant ${JSON.stringify(tags)}` : rules.id;
    let analysis: ReturnType<NonNullable<typeof declarationChecks.analysis>> | null | undefined;
    const read = () => {
      if (analysis === undefined && declarationChecks.analysis !== undefined) analysis = declarationChecks.analysis(rules, definition, tags) ?? null;
      return analysis ?? undefined;
    };
    analysed.set(decision, Object.freeze(Object.defineProperties({ kind: rules.kind, id, runs: rules.runs, otherwise: rules.otherwise }, {
      expression: { enumerable: true, get: () => read()?.expression ?? rules.expression },
      translate: { enumerable: true, get: () => read()?.translate },
      guards: { enumerable: true, get: () => read()?.guards ?? rules.guards },
    })));
  }
  const cases = Object.fromEntries(
    Object.entries(written).map(([tag, decision]) => [tag, analysed.get(decision) ?? decision]),
  ) as typeof written;
  const tagsOf = new Map<unknown, string[]>();
  for (const [tag, decision] of Object.entries(cases) as [string, unknown][]) {
    tagsOf.set(decision, [...(tagsOf.get(decision) ?? []), tag]);
  }
  declarationChecks.implementation?.(definition, tagsOf, options.constructs);
  return {
    kind: "implementation",
    behavior: definition,
    cases,
    controls: options.controls ?? ({} as ControlTable<AnyVariantsSchema>),
  };
}

// The one case of a single input decided by a function of the input.
function singleCase(definition: AnyBehavior, { cases, model: decide }: { readonly cases?: unknown; readonly model?: ((input: never, deps: never) => unknown) | Todo | Callback<never, unknown, unknown, never> }): CasesWithDefault<AnyBehavior> {
  if (decide === undefined || cases !== undefined || definition.input.discriminant !== SINGLE_INPUT) throw new SpecificationError(`${definition.name} is implemented by its cases, or by a model where its input is one object`);
  if (typeof decide !== "function") return { [SINGLE_CASE]: decide } as never;
  const build = definition.effectless === true ? (input: never, deps: never) => ({ result: decide(input, deps) }) : decide;
  return { [SINGLE_CASE]: model(definition.name, build as never) } as never;
}

// A case may be named like an Object.prototype member, such as toString, so a
// plain index would read the inherited method as the builder or decision written.
function ownAt<T>(record: Readonly<Record<string, T>>, key: string): T | undefined {
  return Object.hasOwn(record, key) ? record[key] : undefined;
}

function casesWithoutDefault<B extends AnyBehavior>(
  definition: B,
  written: CasesWithDefault<B>,
): ImplementationCases<B> {
  const { $default: fallback, ...cases } = written as Readonly<Record<string, unknown>>;
  if (fallback === undefined) {
    return written as ImplementationCases<B>;
  }
  const left = definition.input.variantTags.filter(tag => ownAt(cases, tag) === undefined);
  if (left.length === 0) {
    throw new SpecificationError(`$default of ${definition.name} decides no case`);
  }
  return Object.fromEntries(
    definition.input.variantTags.map(tag => [tag, ownAt(cases, tag) ?? fallback]),
  ) as ImplementationCases<B>;
}

export function external<B extends AnyBehavior>(definition: B, reason: string): Implementation<B> {
  return {
    kind: "implementation",
    behavior: definition,
    cases: {} as ImplementationCases<B>,
    controls: {} as ControlTable<B["effects"]>,
    external: { reason },
  };
}

export function isBehavior(value: unknown): value is AnyBehavior {
  return (
    typeof value === "object" &&
    value !== null &&
    (value as Readonly<Record<string, unknown>>).kind === "behavior"
  );
}

export interface ComparisonReached {
  readonly rule: CompareRule;
  readonly scope: unknown;
}

export interface WayTaken {
  readonly decision: string;
  readonly steps: readonly { readonly distinction: Branch; readonly outcome: boolean | string }[];
  // The map or fold whose body one element took this way through.
  readonly within?: unknown;
}

export interface ArmTaken {
  readonly decision: string;
  readonly guard: number;
  readonly arm: string;
}

export async function perform<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B> | (B extends { readonly scalarInput: infer I } ? Infer<I> : never),
  deps?: SuppliedDeps<B>,
): Promise<Answered<B>> {
  return answeredBy(implementation, (await runTraced(implementation, input as BehaviorInput<B>, deps)).execution);
}

// perform with the effects kept, whether or not the behavior declares any.
export async function performExecution<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B>,
  deps?: SuppliedDeps<B>,
): Promise<Execution<BehaviorResult<B>, BehaviorEffect<B>>> {
  return (await runTraced(implementation, input, deps)).execution;
}

function answeredBy<B extends AnyBehavior>(implementation: Implementation<B>, execution: Execution<unknown, unknown>): Answered<B> {
  return (implementation.behavior.effectless === true ? execution.result : execution) as Answered<B>;
}

export async function runTraced<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B>,
  deps?: SuppliedDeps<B>,
): Promise<{
  readonly execution: Execution<BehaviorResult<B>, BehaviorEffect<B>>;
  readonly arms: readonly ArmTaken[];
  readonly comparisons: readonly ComparisonReached[];
  readonly way: WayTaken | undefined;
  readonly iterations: readonly WayTaken[];
}> {
  const definition = implementation.behavior;
  const parsedInput = parsedInputOf(implementation, input);
  if (implementation.pipeline !== undefined) {
    const execution = await runStages(implementation.pipeline, parsedInput, deps);
    return {
      execution: validated(definition, parsedInput, execution),
      arms: [],
      comparisons: [],
      way: undefined,
      iterations: [],
    };
  }
  const selected = decisionFor(implementation, parsedInput);
  const iterations: WayTaken[] = [];
  const arms: ArmTaken[] = [];
  const comparisons: ComparisonReached[] = [];
  const steps: { distinction: Branch; outcome: boolean | string }[] = [];
  const decisionInput = selected.kind === "model" && selected.runs !== undefined ? snapshotValue(parsedInput) : parsedInput;
  const execution =
    selected.kind === "model"
      ? await decide(
          selected,
          decisionInput,
          deps,
          arms,
          (rule, scope) => comparisons.push({ rule, scope }),
          (distinction, outcome) => steps.push({ distinction, outcome }),
          definition,
          (within, taken) => iterations.push({ decision: selected.id, steps: taken, within }),
        )
      : await selected.run(parsedInput as never, answeringValues(definition, deps) as never);
  return {
    execution: validated(definition, decisionInput, execution),
    arms,
    comparisons,
    way: selected.kind === "model" ? { decision: selected.id, steps } : undefined,
    iterations,
  };
}

function validated<B extends AnyBehavior>(
  definition: B,
  input: unknown,
  execution: Execution<unknown, unknown>,
): Execution<BehaviorResult<B>, BehaviorEffect<B>> {
  const parsedResult = definition.result.parse(execution.result);
  if (!parsedResult.success) {
    throw new SpecificationError(formatIssues("Invalid result", parsedResult.issues));
  }
  const broken = brokenEnsures(definition, input, parsedResult.value);
  if (broken !== undefined) {
    throw new SpecificationError(
      `Ensures ${broken.name} does not hold: ${describeRule(broken.rule, "")}`,
    );
  }
  const parsedEffects: unknown[] = [];
  const answered = execution.effects ?? (definition.effects.variantTags.length === 0 ? [] : undefined);
  if (answered === undefined) throw new SpecificationError(`${definition.name} answered no list of effects, which it declares`);
  for (const [index, effect] of answered.entries()) {
    const parsedEffect = definition.effects.parse(effect, `$.effects[${index}]`);
    if (!parsedEffect.success) {
      throw new SpecificationError(formatIssues("Invalid effect", parsedEffect.issues));
    }
    parsedEffects.push(parsedEffect.value);
  }
  (definition.protocol as ProtocolRules | undefined)?.check?.(parsedEffects as Record<string, unknown>[], definition.effects.discriminant, { input, value: parsedResult.value });
  return {
    result: parsedResult.value as BehaviorResult<B>,
    effects: parsedEffects as BehaviorEffect<B>[],
  };
}

async function runStages(
  [first, second]: readonly [AnyImplementation, AnyImplementation],
  input: unknown,
  deps: unknown,
): Promise<Execution<unknown, unknown>> {
  const answered = (await runTraced(first, input as never, deps as never)).execution;
  if (continuingTag(first, second, answered) === undefined) {
    return answered;
  }
  const continued = (await runTraced(second, answered.result as never, deps as never)).execution;
  return { result: continued.result, effects: [...answered.effects, ...continued.effects] };
}

function parsedInputOf(implementation: AnyImplementation, input: unknown): unknown {
  const definition = implementation.behavior;
  const parsedInput = definition.input.parse("scalarInput" in definition && typeof input === "string" ? { value: input } : input);
  if (!parsedInput.success) {
    throw new InvalidInputError(parsedInput.issues);
  }
  if (implementation.external !== undefined) {
    throw new SpecificationError(
      `${definition.name} is implemented outside Chisel: ${implementation.external.reason}`,
    );
  }
  return parsedInput.value;
}

function decisionFor(
  implementation: AnyImplementation,
  input: unknown,
): Exclude<AnyImplementation["cases"][string], { readonly kind: "todo" }> {
  const definition = implementation.behavior;
  const tag = tagOf(definition.input, input);
  if (tag === undefined) {
    throw new SpecificationError("Input has no recognized variant");
  }
  const selected = implementation.cases[tag];
  if (selected === undefined) {
    throw new SpecificationError(`No decision for input variant ${tag}`);
  }
  if (selected.kind === "todo") {
    throw new TodoDecision(definition.name, tag, selected.reason);
  }
  refuseOlderKind(definition.name, tag, selected);
  return selected;
}

// An implementation built by an older version names its cases "decision" and
// "rules". Read as a callback it fails at run time, and the analyses would skip
// it and call the ways complete, so it is refused where it is read.
export function refuseOlderKind(behavior: string, tag: string, { kind }: { readonly kind: string }): void {
  if (kind === "decision" || kind === "rules") throw new SpecificationError(`${behavior}: case ${tag} is "${kind}", built by an older version: rebuild it`);
}

export function refuseOlderKinds(implementation: AnyImplementation, seen = new Set<AnyImplementation>()): void {
  if (seen.has(implementation)) return;
  seen.add(implementation);
  if (implementation.pipeline !== undefined) {
    for (const stage of implementation.pipeline) refuseOlderKinds(stage, seen);
    return;
  }
  for (const [tag, body] of Object.entries(implementation.cases)) {
    refuseOlderKind(implementation.behavior.name, tag, body);
  }
}

// perform for a caller that cannot await: the same parsing, decision and
// validation, refusing an implementation whose answer would be a promise.
export function performSync<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B> | (B extends { readonly scalarInput: infer I } ? Infer<I> : never),
  deps?: BehaviorDeps<B>,
): Answered<B> {
  return answeredBy(implementation, executeSync(implementation as AnyImplementation, input, deps));
}

export function performExecutionSync<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B>,
  deps?: BehaviorDeps<B>,
): Execution<BehaviorResult<B>, BehaviorEffect<B>> {
  return executeSync(implementation as AnyImplementation, input, deps) as Execution<BehaviorResult<B>, BehaviorEffect<B>>;
}

function executeSync(implementation: AnyImplementation, input: unknown, deps: unknown): Execution<unknown, unknown> {
  const definition = implementation.behavior;
  const parsedInput = parsedInputOf(implementation, input);
  if (implementation.pipeline !== undefined) {
    const [first, second] = implementation.pipeline;
    const answered = executeSync(first, parsedInput, deps);
    if (continuingTag(first, second, answered) === undefined) return validated(definition, parsedInput, answered);
    const continued = executeSync(second, answered.result, deps);
    return validated(definition, parsedInput, { result: continued.result, effects: [...answered.effects, ...continued.effects] });
  }
  const selected = decisionFor(implementation, parsedInput);
  const decisionInput = selected.kind === "model" && selected.runs !== undefined ? snapshotValue(parsedInput) : parsedInput;
  const execution =
    selected.kind === "model"
      ? decide(selected, decisionInput, deps, [], () => undefined, () => undefined, definition, undefined, pending => {
          Promise.resolve(pending).catch(() => undefined);
          throw new SpecificationError(`${definition.name} answered a promise; use perform, which awaits it`);
        })
      : selected.run(parsedInput as never, answeringValues(definition, deps) as never);
  if (isPromiseLike(execution)) {
    Promise.resolve(execution).catch(() => undefined);
    throw new SpecificationError(`${definition.name} answered a promise; use perform, which awaits it`);
  }
  return validated(definition, decisionInput, execution as Execution<unknown, unknown>);
}

function continuingTag(first: AnyImplementation, second: AnyImplementation, answered: Execution<unknown, unknown>): string | undefined {
  const departed = (first.behavior as { readonly departed?: readonly string[] }).departed ?? [];
  const firstResult = first.behavior.result;
  const tag = isVariantsSchema(firstResult) ? tagOf(firstResult, answered.result) : undefined;
  return tag === undefined || departed.includes(tag) || !second.behavior.input.variantTags.includes(tag) ? undefined : tag;
}

export function traceSync(
  implementation: AnyImplementation,
  input: unknown,
  deps?: unknown,
): { readonly comparisons: readonly ComparisonReached[]; readonly way: WayTaken | undefined; readonly iterations: readonly WayTaken[]; readonly ended?: true; readonly error?: unknown } {
  const parsed = implementation.behavior.input.parse(input);
  const tag = parsed.success ? tagOf(implementation.behavior.input, parsed.value) : undefined;
  const decision = tag === undefined ? undefined : implementation.cases[tag];
  if (!parsed.success || decision?.kind !== "model") {
    return { comparisons: [], way: undefined, iterations: [] };
  }
  const iterations: WayTaken[] = [];
  const comparisons: ComparisonReached[] = [];
  const steps: { distinction: Branch; outcome: boolean | string }[] = [];
  const pendingCall = Symbol("a call answering a promise");
  try {
    const execution = decide(
      decision,
      decision.runs !== undefined ? snapshotValue(parsed.value) : parsed.value,
      deps,
      [],
      (rule, scope) => comparisons.push({ rule, scope }),
      (distinction, outcome) => steps.push({ distinction, outcome }),
      implementation.behavior,
      (within, taken) => iterations.push({ decision: decision.id, steps: taken, within }),
      pending => {
        Promise.resolve(pending).catch(() => undefined);
        throw pendingCall;
      },
    );
    // A dependency that answers a promise ends the trace where it is called:
    // the comparisons and the way so far are what can be read synchronously.
    if (isPromiseLike(execution)) {
      Promise.resolve(execution).catch(() => undefined);
      return { comparisons, way: { decision: decision.id, steps }, iterations };
    }
  } catch (error) {
    if (error === pendingCall) return { comparisons, way: { decision: decision.id, steps }, iterations };
    // Not undefined: the way is settled before a handler runs, so a handler
    // that needs a stand-in generate does not have leaves the way intact.
    return { comparisons, way: { decision: decision.id, steps }, iterations, error };
  }
  return { comparisons, way: { decision: decision.id, steps }, iterations, ended: true };
}

export function comparisonsReached(
  implementation: AnyImplementation,
  input: unknown,
  deps?: unknown,
): readonly ComparisonReached[] {
  return traceSync(implementation, input, deps).comparisons;
}

function decide<Result, Effect>(
  decision: ModelBody<unknown, Result, Effect>,
  input: unknown,
  deps: unknown,
  arms: ArmTaken[],
  observe: ComparisonObserver,
  distinguish: (distinction: Branch, outcome: boolean | string) => void,
  definition: AnyBehavior,
  iterate?: (within: unknown, steps: readonly { readonly distinction: Branch; readonly outcome: boolean | string }[]) => void,
  onPending?: (pending: PromiseLike<unknown>) => never,
): Execution<Result, Effect> | Promise<Execution<Result, Effect>> {
  let resolved = Object.keys(definition.dependencies).length === 0 ? undefined : deps;
  if (decision.runs !== undefined) {
    const issue = declarationChecks.run?.(decision, definition, tagOf(definition.input, input)!);
    if (issue) throw new SpecificationError(issue);
  }
  if (decision.runs !== undefined && Object.keys(definition.dependencies).length > 0) {
    const values: Record<string, unknown> = Object.assign(Object.create(null), typeof deps === "object" && deps !== null ? deps : {});
    for (const [name, dependency] of Object.entries(definition.dependencies)) {
      if (dependency.takes !== "nothing") continue;
      const parsed = dependency.output.parse(values[name]);
      if (!parsed.success) throw new SpecificationError(formatIssues(`Invalid dependency ${name}`, parsed.issues));
      values[name] = snapshotValue(parsed.value);
    }
    resolved = values;
  }
  const scope = withDeps(input, resolved);
  if (decision.runs === undefined) deps = answeringValues(definition, deps);
  if (decision.runs !== undefined) {
    const rule = <R>(written: R): R => (decision.translate?.rules.get(written as object) as R | undefined) ?? written;
    const node = <N>(written: N): N => (decision.translate?.nodes.get(written as object) as N | undefined) ?? written;
    return interpret(decision.runs, scope, {
      observe: (written, value) => observe(rule(written), value),
      distinguish: (distinction, outcome) => distinguish(rule(distinction), outcome),
      ...(onPending === undefined ? {} : { onPending }),
      ...(iterate === undefined ? {} : {
        iterate: (within, steps) => iterate(node(within), steps.map(step => ({ ...step, distinction: rule(step.distinction) }))),
        parts: new Set<never>(declarationChecks.parts?.(decision.runs) ?? []),
      }),
      invoke: (name, argument) => invokeDependency(name, Object.hasOwn(definition.dependencies, name) ? definition.dependencies[name] : undefined, (resolved as Record<string, unknown> | undefined)?.[name], argument),
      arm: (guard, outcome) => arms.push({ decision: decision.id, guard, arm: outcome ? "holds" : "else" }),
    }) as Execution<Result, Effect> | Promise<Execution<Result, Effect>>;
  }
  for (const [index, candidate] of decision.guards.entries()) {
    if (!holds(candidate.condition, scope, observe, distinguish)) {
      arms.push({ decision: decision.id, guard: index, arm: "else" });
      return candidate.orElse(input, deps);
    }
    arms.push({ decision: decision.id, guard: index, arm: "holds" });
  }
  const { otherwise } = decision;
  if (typeof otherwise === "function") {
    return otherwise(input, deps);
  }
  const tag = readOperand(otherwise.on, input);
  const selected = typeof tag === "string" ? otherwise.cases[tag] : undefined;
  if (selected === undefined) {
    throw new SpecificationError(`No case of ${decision.id} for ${String(tag)}`);
  }
  arms.push({ decision: decision.id, guard: decision.guards.length, arm: tag as string });
  distinguish(otherwise as Match<unknown, unknown, unknown>, tag as string);
  return selected(input, deps);
}

// An action's own code reads a function dependency's answer as a value
// (`BehaviorDeps`), so only a model's `call` awaits one: a promise handed to
// such code is refused rather than read as if it were the answer. The function
// is read as the handler would read it (a method of a class instance too) and
// called on the dependencies supplied, so a method reading `this` still works.
// Every declared dependency is read that way, a value one too, since a copy of
// the object's own keys drops a getter or a property of its class.
function answeringValues(definition: AnyBehavior, deps: unknown): unknown {
  if (typeof deps !== "object" || deps === null) return deps;
  const wrapped: Record<string, unknown> = { ...deps };
  for (const [name, dependency] of Object.entries(definition.dependencies)) {
    if (!(name in deps)) continue;
    const supplied = (deps as Record<string, unknown>)[name];
    if (dependency.takes === "nothing" || typeof supplied !== "function") {
      wrapped[name] = supplied;
      continue;
    }
    wrapped[name] = (...args: unknown[]) => {
      const answer: unknown = Reflect.apply(supplied, deps, args);
      if (!isPromiseLike(answer)) return answer;
      Promise.resolve(answer).catch(() => undefined);
      throw new SpecificationError(`Dependency ${name} answered a promise, which only a model's call awaits`);
    };
  }
  return wrapped;
}

