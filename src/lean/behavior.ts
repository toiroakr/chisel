import { SpecificationError, TodoDecision, formatIssues, todo } from "../errors.js";
import { declarationChecks } from "../hooks.js";
import { compileRule, describe, term } from "./rule.js";
import type { Terms } from "./rule.js";
import { snapshot } from "./snapshot.js";
import type {
  AnyBehavior, Behavior, BehaviorEffect, BehaviorInput, BehaviorResult, ControlTable, EnsuresClause, Execution, Implementation, ImplementationCases,
} from "../behavior.js";
import type { Infer, Schema, AnyVariantsSchema, Tags, ValidationResult, VariantOf } from "../schema.js";
import type { Rule } from "../rule.js";

export { SpecificationError, TodoDecision, todo };

interface Clauses<Input, ResultSchema extends Schema<unknown>> {
  when<Tag extends Tags<ResultSchema>>(name: string, cases: readonly Tag[], rule: (input: Terms<Input>, value: Terms<Infer<VariantOf<ResultSchema, Tag>>>) => Rule): EnsuresClause;
  always(name: string, rule: (input: Terms<Input>, value: Terms<Infer<ResultSchema>>) => Rule): EnsuresClause;
}

const clause = (name: string, cases: readonly string[] | undefined, rule: (input: never, value: never) => Rule): EnsuresClause =>
  ({ name, cases, rule: rule(term(["input"]) as never, term(["value"]) as never) });
const clauses: Clauses<never, never> = {
  when: (name, cases, rule) => clause(name, cases, rule as never),
  always: (name, rule) => clause(name, undefined, rule as never),
};

export function behavior<
  const InputSchema extends AnyVariantsSchema,
  const ResultSchema extends Schema<unknown>,
  const EffectSchema extends AnyVariantsSchema,
>(name: string, options: {
  readonly description?: string;
  readonly input: InputSchema;
  readonly result: ResultSchema;
  readonly effects: EffectSchema;
  readonly ensures?: (clause: Clauses<Infer<InputSchema>, ResultSchema>) => readonly EnsuresClause[];
  readonly disregards?: Readonly<Record<string, unknown>>;
}): Behavior<InputSchema, ResultSchema, EffectSchema> {
  const ensures = options.ensures?.(clauses as never) ?? [];
  const names = ensures.map(item => item.name);
  const repeated = names.find((item, index) => names.indexOf(item) !== index);
  if (repeated !== undefined) throw new SpecificationError(`Ensures ${repeated} is declared more than once`);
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
    effects: options.effects,
    dependencies: {},
    ensures,
    get disregards() {
      return disregards();
    },
  } as Behavior<InputSchema, ResultSchema, EffectSchema>;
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
  const cases = options.cases;
  const byDecision = new Map<unknown, string[]>();
  for (const [tag, decision] of Object.entries(cases)) byDecision.set(decision, [...(byDecision.get(decision) ?? []), tag]);
  declarationChecks.implementation?.(definition, byDecision, options.constructs);
  return { kind: "implementation", behavior: definition, cases, controls: options.controls ?? {} } as Implementation<NoInfer<B>>;
}

const clauseRules = new WeakMap<EnsuresClause, (scope: unknown) => boolean>();

const must = <T>(result: ValidationResult<T>, title: string): T => {
  if (!result.success) throw new SpecificationError(formatIssues(title, result.issues));
  return result.value;
};

export function performSync<B extends AnyBehavior>(
  implementation: Implementation<B>,
  input: BehaviorInput<B>,
  deps?: unknown,
): Execution<BehaviorResult<B>, BehaviorEffect<B>> {
  const { behavior: definition } = implementation;
  const scope = snapshot(must(definition.input.parse(input), "Invalid input")) as Record<string, unknown>;
  const tag = scope[definition.input.discriminant] as string;
  const decision = (implementation.cases as Record<string, { kind: string; reason?: string; run?: Run }>)[tag];
  if (decision === undefined) throw new SpecificationError(`No decision for input variant ${tag}`);
  if (decision.kind === "todo") throw new TodoDecision(definition.name, tag, decision.reason ?? "");
  if (decision.run === undefined) throw new SpecificationError(`${definition.name} decides ${tag} with code that only the full entry runs`);
  void deps;
  const execution = decision.run(scope);
  const value = must(definition.result.parse(execution.result), "Invalid result");
  const outcome = (value as Record<string, unknown> | undefined)?.[(definition.result as { discriminant?: string }).discriminant ?? ""];
  for (const item of definition.ensures) {
    if (item.cases !== undefined && !item.cases.includes(outcome as string)) continue;
    let test = clauseRules.get(item);
    if (test === undefined) clauseRules.set(item, test = compileRule(item.rule));
    if (!test({ input: scope, value })) throw new SpecificationError(`Ensures ${item.name} does not hold: ${describe(item.rule, "")}`);
  }
  return { result: value, effects: execution.effects.map((effect, index) => must(definition.effects.parse(effect, `$.effects[${index}]`), "Invalid effect")) } as unknown as Execution<BehaviorResult<B>, BehaviorEffect<B>>;
}
