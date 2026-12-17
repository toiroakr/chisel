import { SpecificationError, formatIssues, todo } from "../errors.js";
import type { Protocolled } from "./protocol.js";
import type { Given } from "./given.js";
import type { ProtocolRules } from "../protocol.js";
import { declarationChecks } from "../hooks.js";
import { compileRule, describe, term } from "./rule.js";
import { variants } from "./schema.js";
import { model } from "./model.js";
import type { Template } from "./model.js";
import { SINGLE_CASE, SINGLE_INPUT, singleTable } from "../single-input.js";
import type { Terms } from "./rule.js";
import type {
  Answered, AnyBehavior, Behavior, BehaviorDeps, BehaviorEffect, Effectless, InputOf, ModelAnswer, NoEffects, Todo, BehaviorInput, BehaviorResult, ControlTable, EnsuresClause, Execution, Implementation, ImplementationCases,
} from "../behavior.js";
import type { Infer, ObjectSchema, ObjectShape, Schema, AnyVariantsSchema, Tags, ValidationResult, VariantOf } from "../schema.js";
import type { Rule } from "../rule.js";

export { SpecificationError, todo };

interface Clauses<InputSchema extends Schema<unknown>, ResultSchema extends Schema<unknown>> {
  // The rule is held of the answers in the named result cases only.
  when<Tag extends Tags<ResultSchema>>(name: string, cases: readonly Tag[], rule: (input: Terms<Infer<InputSchema>>, value: Terms<VariantOf<ResultSchema, Tag>>) => Rule): EnsuresClause;
  always(name: string, rule: (input: Terms<Infer<InputSchema>>, value: Terms<Infer<ResultSchema>>) => Rule): EnsuresClause;
}

export const clause = (name: string, cases: readonly string[] | undefined, build: (input: never, value: never) => Rule): EnsuresClause => {
  const rule = build(term(["input"]) as never, term(["value"]) as never);
  return { name, cases, rule, holds: compileRule(rule) } as EnsuresClause;
};
const clauses: Clauses<never, never> = {
  when: (name, cases, rule) => clause(name, cases, rule as never),
  always: (name, rule) => clause(name, undefined, rule as never),
};

type InputSchemas = AnyVariantsSchema | ObjectSchema<ObjectShape>;

type LeanOptions<InputSchema extends InputSchemas, ResultSchema extends Schema<unknown>> = {
  readonly description?: string;
  readonly input: InputSchema;
  readonly result: ResultSchema;
  readonly ensures?: (clause: Clauses<InputSchema, ResultSchema>) => readonly (EnsuresClause | Given<InputSchema, ResultSchema>)[];
  readonly disregards?: Readonly<Record<string, unknown>>;
};

export function behavior<
  const InputSchema extends InputSchemas,
  const ResultSchema extends Schema<unknown>,
>(name: string, options: LeanOptions<InputSchema, ResultSchema> & { readonly effects?: undefined; readonly protocol?: undefined }): Behavior<InputOf<InputSchema>, ResultSchema, NoEffects> & Effectless;
export function behavior<
  const InputSchema extends InputSchemas,
  const ResultSchema extends Schema<unknown>,
  const EffectSchema extends AnyVariantsSchema,
>(name: string, options: LeanOptions<InputSchema, ResultSchema> & { readonly effects: EffectSchema; readonly protocol?: Protocolled<InputOf<InputSchema>, EffectSchema> }): Behavior<InputOf<InputSchema>, ResultSchema, EffectSchema>;
export function behavior(name: string, declared: unknown): AnyBehavior {
  const options = declared as LeanOptions<AnyVariantsSchema, Schema<unknown>> & { readonly effects?: AnyVariantsSchema; readonly protocol?: Protocolled<AnyVariantsSchema, AnyVariantsSchema> };
  const input = (options.input as { kind: string }).kind === "variants" ? options.input : variants(SINGLE_INPUT, singleTable(options.input as unknown as ObjectSchema<ObjectShape>) as never);
  const ensures = (options.ensures?.(clauses as never) ?? []).map(item => (typeof item === "function" ? item(input.discriminant) : item)) as EnsuresClause[];
  const effects = options.effects ?? variants("effect", {});
  const protocol = options.protocol?.(effects);
  declarationChecks.behavior?.(name, ensures, { ...options, input, effects });
  const written = options.disregards ?? {};
  let disregarded: Readonly<Record<string, readonly (readonly string[])[]>> | undefined;
  const disregards = () => {
    if (disregarded === undefined && declarationChecks.disregards !== undefined) disregarded = declarationChecks.disregards(name, input, written as never);
    return disregarded ?? {};
  };
  disregards();
  return {
    kind: "behavior",
    name,
    ...(options.description === undefined ? {} : { description: options.description }),
    input,
    result: options.result,
    effects,
    ...(options.effects === undefined ? { effectless: true as const } : {}),
    dependencies: {},
    ensures,
    ...(protocol === undefined ? {} : { protocol }),
    get disregards() {
      return disregards();
    },
  } as AnyBehavior;
}

type Run = (scope: unknown) => Execution<unknown, unknown>;

// How the one case of a single input is decided, written as a function of the input: it answers the result itself where the behavior declares no effects, else the result with its effects.
type SingleModel<B extends AnyBehavior> = (
  input: Terms<BehaviorInput<B>>,
  deps: Terms<BehaviorDeps<B>>,
) => Template<B extends Effectless ? BehaviorResult<B> : ModelAnswer<BehaviorResult<B>, BehaviorEffect<B>>>;

// A behavior whose input is one object is implemented by `model` and no cases; every other is implemented by its cases.
type ImplementOptions<B extends AnyBehavior> = {
  readonly controls?: ControlTable<B["effects"]>;
  readonly constructs?: readonly Schema<unknown>[];
} & (B["input"]["discriminant"] extends typeof SINGLE_INPUT ? { readonly model: SingleModel<B> | Todo } : { readonly cases: ImplementationCases<B> });

export function implement<B extends AnyBehavior>(definition: B, options: NoInfer<ImplementOptions<B>>): Implementation<NoInfer<B>>;
export function implement(
  definition: AnyBehavior,
  declared: { readonly cases?: unknown; readonly model?: ((input: never, deps: never) => unknown) | Todo; readonly controls?: ControlTable<AnyVariantsSchema>; readonly constructs?: readonly Schema<unknown>[] },
): Implementation<AnyBehavior> {
  const cases = (declared.cases === undefined || declared.model !== undefined ? singleCase(definition, declared) : declared.cases) as ImplementationCases<AnyBehavior>;
  declarationChecks.cases?.(definition, cases, declared.constructs);
  return { kind: "implementation", behavior: definition, cases, controls: declared.controls ?? {} } as Implementation<AnyBehavior>;
}

// The one case of a single input decided by a function of the input, which answers the result itself where the behavior declares no effects.
function singleCase(definition: AnyBehavior, { cases, model: decide }: { readonly cases?: unknown; readonly model?: ((input: never, deps: never) => unknown) | Todo }): ImplementationCases<AnyBehavior> {
  if (decide === undefined || cases !== undefined || definition.input.discriminant !== SINGLE_INPUT) throw new SpecificationError(`${definition.name} is implemented by its cases, or by a model where its input is one object`);
  if (typeof decide !== "function") return { [SINGLE_CASE]: decide } as never;
  const build = definition.effectless === true ? (input: never, deps: never) => ({ result: decide(input, deps) }) : decide;
  return { [SINGLE_CASE]: model(definition.name, build as never) } as never;
}

const must = <T>(result: ValidationResult<T>, title: string): T => {
  if (!result.success) throw new SpecificationError(formatIssues(title, result.issues));
  return result.value;
};

export function performSync<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B>,
  _deps?: unknown,
): Answered<B> {
  const { behavior: definition } = implementation;
  const scope = must(definition.input.parse(input), "Invalid input") as Record<string, unknown>;
  const { discriminant: key, variantTags } = definition.input;
  const tag = (key === SINGLE_INPUT ? variantTags[0] : scope[key]) as string;
  const decision = (implementation.cases as Record<string, { kind: string; reason?: string; refuse?: (behavior: string, variant: string) => Error; run?: Run }>)[tag];
  if (decision === undefined) throw new SpecificationError(`No decision for input variant ${tag}`);
  if (decision.kind === "todo") throw decision.refuse?.(definition.name, tag) ?? new SpecificationError(`The decision for ${tag} of ${definition.name} is still todo: ${decision.reason}`);
  if (decision.run === undefined) throw new SpecificationError(`${definition.name} decides ${tag} with code that only the full entry runs`);
  const execution = decision.run(scope);
  const value = must(definition.result.parse(execution.result), "Invalid result");
  const outcome = (value as Record<string, unknown> | undefined)?.[(definition.result as { discriminant?: string }).discriminant ?? ""];
  for (const item of definition.ensures) {
    if (item.cases !== undefined && !item.cases.includes(outcome as string)) continue;
    if (!(item as EnsuresClause & { holds(scope: unknown): boolean }).holds({ input: scope, value })) throw new SpecificationError(`Ensures ${item.name} does not hold: ${describe((item as { inner?: Rule }).inner ?? item.rule, "")}`);
  }
  const answered = execution.effects ?? (definition.effects.variantTags.length === 0 ? [] : undefined);
  if (answered === undefined) throw new SpecificationError(`${definition.name} answered no list of effects, which it declares`);
  const effects = answered.map((effect, index) => must(definition.effects.parse(effect, `$.effects[${index}]`), "Invalid effect")) as Record<string, unknown>[];
  (definition.protocol as ProtocolRules | undefined)?.check?.(effects, definition.effects.discriminant, { input: scope, value });
  return (definition.effectless === true ? value : { result: value, effects }) as Answered<B>;
}

export async function perform<B extends AnyBehavior>(implementation: Implementation<B>, input: BehaviorInput<B>, deps?: unknown): Promise<Answered<B>> {
  return performSync(implementation, input, deps);
}
