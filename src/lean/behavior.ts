import { SpecificationError, formatIssues, todo } from "../errors.js";
import type { Protocolled } from "./protocol.js";
import type { Given } from "./given.js";
import type { ProtocolRules } from "../protocol.js";
import { declarationChecks } from "../hooks.js";
import { compileRule, describe, term } from "./rule.js";
import { variants } from "./schema.js";
import type { Terms } from "./rule.js";
import type {
  Answered, AnyBehavior, Behavior, BehaviorEffect, Effectless, NoEffects, BehaviorInput, BehaviorResult, ControlTable, EnsuresClause, Execution, Implementation, ImplementationCases,
} from "../behavior.js";
import type { Infer, Schema, AnyVariantsSchema, Tags, ValidationResult, VariantOf } from "../schema.js";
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

type LeanOptions<InputSchema extends AnyVariantsSchema, ResultSchema extends Schema<unknown>> = {
  readonly description?: string;
  readonly input: InputSchema;
  readonly result: ResultSchema;
  readonly ensures?: (clause: Clauses<InputSchema, ResultSchema>) => readonly (EnsuresClause | Given<InputSchema, ResultSchema>)[];
  readonly disregards?: Readonly<Record<string, unknown>>;
};

export function behavior<
  const InputSchema extends AnyVariantsSchema,
  const ResultSchema extends Schema<unknown>,
>(name: string, options: LeanOptions<InputSchema, ResultSchema> & { readonly effects?: undefined; readonly protocol?: undefined }): Behavior<InputSchema, ResultSchema, NoEffects> & Effectless;
export function behavior<
  const InputSchema extends AnyVariantsSchema,
  const ResultSchema extends Schema<unknown>,
  const EffectSchema extends AnyVariantsSchema,
>(name: string, options: LeanOptions<InputSchema, ResultSchema> & { readonly effects: EffectSchema; readonly protocol?: Protocolled<InputSchema, EffectSchema> }): Behavior<InputSchema, ResultSchema, EffectSchema>;
export function behavior(name: string, declared: unknown): AnyBehavior {
  const options = declared as LeanOptions<AnyVariantsSchema, Schema<unknown>> & { readonly effects?: AnyVariantsSchema; readonly protocol?: Protocolled<AnyVariantsSchema, AnyVariantsSchema> };
  const ensures = (options.ensures?.(clauses as never) ?? []).map(item => (typeof item === "function" ? item(options.input.discriminant) : item)) as EnsuresClause[];
  const effects = options.effects ?? variants("effect", {});
  const protocol = options.protocol?.(effects);
  declarationChecks.behavior?.(name, ensures, { ...options, effects });
  const written = options.disregards ?? {};
  let disregarded: Readonly<Record<string, readonly (readonly string[])[]>> | undefined;
  const disregards = () => {
    if (disregarded === undefined && declarationChecks.disregards !== undefined) disregarded = declarationChecks.disregards(name, options.input, written as never);
    return disregarded ?? {};
  };
  disregards();
  return {
    kind: "behavior",
    name,
    ...(options.description === undefined ? {} : { description: options.description }),
    input: options.input,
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

export function implement<B extends AnyBehavior>(
  definition: B,
  options: NoInfer<{
    readonly cases: ImplementationCases<B>;
    readonly controls?: ControlTable<B["effects"]>;
    readonly constructs?: readonly Schema<unknown>[];
  }>,
): Implementation<NoInfer<B>> {
  declarationChecks.cases?.(definition, options.cases, options.constructs);
  return { kind: "implementation", behavior: definition, cases: options.cases, controls: options.controls ?? {} } as Implementation<NoInfer<B>>;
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
  const tag = scope[definition.input.discriminant] as string;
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
