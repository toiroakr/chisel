import { SpecificationError } from "../errors.js";
import { compileRule, describe, term } from "./rule.js";
import type { Terms } from "./rule.js";
import type { ProtocolRule, ProtocolRules } from "../protocol.js";
import type { Infer, Schema, AnyVariantsSchema, Tags } from "../schema.js";
import type { Rule } from "../rule.js";

export interface Protocol<InputSchema extends Schema<unknown>, EffectSchema extends AnyVariantsSchema> {
  // Every `later` call is made after an `earlier` one.
  before(earlier: Tags<EffectSchema>, later: Tags<EffectSchema>): ProtocolRule;
  // The call is made only when the rule holds of the input, which may carry what an earlier call answered (a value read twice, once before the call and once again).
  only<Tag extends Tags<EffectSchema>>(effect: Tag, rule: (input: Terms<Infer<InputSchema>>) => Rule): ProtocolRule;
  atMostOnce(effect: Tags<EffectSchema>): ProtocolRule;
}

// What `behavior` takes as its `protocol`: handed the effects the behavior declares, it builds the rules. `input` only carries the input schema's type to the builder.
export type Protocolled<InputSchema extends Schema<unknown>, EffectSchema extends AnyVariantsSchema> = {
  (effects: EffectSchema): ProtocolRules;
  readonly input?: InputSchema;
};

// A function of its own, not an option's callback, so a bundle holds the checks of protocols only where one is written.
export function protocol<InputSchema extends Schema<unknown>, EffectSchema extends AnyVariantsSchema>(
  build: (rule: Protocol<InputSchema, EffectSchema>) => readonly ProtocolRule[],
): Protocolled<InputSchema, EffectSchema> {
  return effects => {
    const declared = (effect: string): string => {
      if (!effects.variantTags.includes(effect)) throw new SpecificationError(`Protocol names ${effect}, which is not a declared effect (${effects.variantTags.join(", ")})`);
      return effect;
    };
    const rules = build({
      before: (earlier, later) => {
        if (declared(earlier) === declared(later)) throw new SpecificationError(`Protocol cannot put ${later} before itself`);
        return { kind: "before", name: `${earlier} before every ${later}`, earlier, later, kept: calls => calls.every((call, index) => call !== later || calls.slice(0, index).includes(earlier)) };
      },
      only: (effect, rule) => {
        const built = (rule as (input: never) => Rule)(term(["input"]) as never);
        const holds = compileRule(built);
        return { kind: "only", name: `${declared(effect)} only when ${describe(built, "")}`, effect, rule: built, kept: (calls, scope) => !calls.includes(effect) || holds(scope) };
      },
      atMostOnce: effect => ({ kind: "atMostOnce", name: `${declared(effect)} at most once`, effect, kept: calls => calls.filter(call => call === effect).length <= 1 }),
    });
    return Object.assign([...rules], {
      check: (made: readonly Record<string, unknown>[], discriminant: string, scope: unknown) => {
        const calls = made.map(effect => effect[discriminant] as string);
        const unkept = rules.find(rule => !rule.kept(calls, scope));
        if (unkept !== undefined) throw new SpecificationError(`Protocol ${unkept.name} does not hold of the effects ${calls.join(", ") || "(none)"}`);
      },
    });
  };
}
