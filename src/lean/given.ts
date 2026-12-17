import { clause } from "./behavior.js";
import { term } from "./rule.js";
import type { Terms } from "./rule.js";
import type { EnsuresClause } from "../behavior.js";
import type { Infer, Schema, Tags, VariantOf } from "../schema.js";
import type { Rule } from "../rule.js";
import { SINGLE_INPUT } from "../single-input.js";

// What `ensures` takes beside the clauses `clause.when` and `clause.always` build: handed the input's discriminant, it builds the clause. `input` and `result` only carry the schemas' types to the rule.
export type Given<InputSchema extends Schema<unknown>, ResultSchema extends Schema<unknown>> = {
  (discriminant: string): EnsuresClause;
  readonly input?: InputSchema;
  readonly result?: ResultSchema;
};

// A clause of some input cases: the rule is held of inputs in the named cases only, and reads them as those cases, so a field only one case declares needs no cast. A function of its own, so a bundle holds it only where a clause is written with it.
// The rule is the data "not in those cases, or the rule", which the checks that narrow by an earlier disjunct read as the cases it names; it is built as data and held through the rule written, so that `or`, `not` and `eq` are not in a bundle for it.
export function given<InputSchema extends Schema<unknown>, ResultSchema extends Schema<unknown>, const Tag extends Tags<InputSchema>>(
  name: string,
  cases: readonly Tag[],
  rule: (input: Terms<VariantOf<InputSchema, Tag>>, value: Terms<Infer<ResultSchema>>) => Rule,
): Given<InputSchema, ResultSchema> {
  return discriminant => {
    if (discriminant === SINGLE_INPUT) throw new Error("A single input has no case; use clause.always");
    const inner = clause(name, undefined, rule as never);
    const input = term(["input"]) as unknown as Record<string, never>;
    const named = (tag: string) => ({ kind: "compare", operator: "==", left: input[discriminant], right: tag });
    const narrowed = Object.freeze({ kind: "or", rules: Object.freeze([Object.freeze({ kind: "not", rule: cases.length === 1 ? named(cases[0]!) : { kind: "or", rules: cases.map(named) } }), inner.rule]) });
    const kept = (inner as EnsuresClause & { holds(scope: unknown): boolean }).holds;
    return { ...inner, rule: narrowed, inner: inner.rule, holds: (scope: { input: Record<string, unknown> }) => !(cases as readonly string[]).includes(scope.input[discriminant] as string) || kept(scope) } as unknown as EnsuresClause;
  };
}
