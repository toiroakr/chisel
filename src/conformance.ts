// Runs code that makes its calls itself (a function that lists, asks, then deletes) against what a behavior declares of those calls.
import { SpecificationError, formatIssues } from "./errors.js";
import { brokenProtocol } from "./protocol.js";
import { constantsOf, domainOf } from "./domain.js";
import { copyOf, holds } from "./rule.js";
import type { AnyBehavior, BehaviorInput } from "./behavior.js";
import type { Tags, VariantOf } from "./schema.js";

// What each declared call is handed: the call's fields without its discriminant.
export type EffectApi<B extends AnyBehavior> = {
  readonly [Tag in Tags<B["effects"]>]: (fields?: Omit<VariantOf<B["effects"], Tag>, B["effects"]["discriminant"]>) => unknown;
};

export interface ProtocolOptions<B extends AnyBehavior> {
  // The inputs to run the code on; by default the inputs the behavior's schema and the protocol's constants give, up to `candidates`.
  readonly inputs?: readonly BehaviorInput<B>[];
  // What a call answers for an input: the value read the second time, for instance.
  readonly answers?: { readonly [Tag in Tags<B["effects"]>]?: (input: BehaviorInput<B>, call: VariantOf<B["effects"], Tag>) => unknown };
  readonly candidates?: number;
  // Count inputs that actually made the call constrained by each rule.
  readonly coverage?: boolean;
}

export interface ProtocolFailure {
  readonly input: unknown;
  readonly calls: readonly string[];
  readonly reason: string;
}

export interface ProtocolReport {
  // `failed` when some input made the code break the declaration, `passed` when none did over the inputs run.
  readonly status: "passed" | "failed";
  readonly checked: number;
  // Whether those were every input the schema allows; a pass over a sample says nothing of the rest.
  readonly exhaustive: boolean;
  readonly failures: readonly ProtocolFailure[];
  readonly coverage?: readonly { readonly name: string; readonly triggered: number }[];
}

export async function checkProtocol<B extends AnyBehavior>(
  definition: B,
  subject: (api: EffectApi<B>, input: BehaviorInput<B>) => unknown,
  options: ProtocolOptions<B> = {},
): Promise<ProtocolReport> {
  const protocol = definition.protocol;
  if (!protocol?.length) throw new SpecificationError(`${definition.name} declares no protocol rules`);
  const coverage = options.coverage ? protocol.map(rule => ({ name: rule.name, triggered: 0 })) : undefined;
  const domain = options.inputs === undefined ? domainOf(definition.input, options.candidates ?? 4096, constantsOf(protocol.flatMap(rule => (rule.kind === "only" ? [rule.rule] : [])))) : undefined;
  const inputs = (options.inputs ?? domain!.values) as readonly BehaviorInput<B>[];
  if (!inputs.length) throw new SpecificationError("checkProtocol needs at least one input");
  const answers = (options.answers ?? {}) as Record<string, ((input: unknown, call: unknown) => unknown) | undefined>;
  const failures: ProtocolFailure[] = [];
  for (const given of inputs) {
    const parsed = definition.input.parse(given);
    if (!parsed.success) throw new SpecificationError(formatIssues("Invalid input", parsed.issues));
    // The subject gets a copy of its own, so that rewriting it cannot make an `only` rule hold; copyOf keeps Decimal, Rational and Temporal values as they are.
    const input = copyOf(parsed.value) as BehaviorInput<B>;
    const asked = copyOf(parsed.value);
    const calls: string[] = [];
    let undeclared: string | undefined;
    const api = new Proxy({}, {
      get: (_target, key) => typeof key !== "string" ? undefined : (fields: object = {}) => {
        const call = definition.effects.parse({ ...fields, [definition.effects.discriminant]: key });
        if (!call.success) {
          undeclared ??= `${key} is not a call ${definition.name} declares${definition.effects.variantTags.includes(key) ? " with those fields" : ` (${definition.effects.variantTags.join(", ")})`}`;
          throw new SpecificationError(`${definition.name} made a call it does not declare: ${key}`);
        }
        calls.push(key);
        return answers[key]?.(input, call.value);
      },
    }) as EffectApi<B>;
    try { await subject(api, input); } catch { /* the code may fail for its own reasons; the calls it made before are still held to the declaration */ }
    coverage?.forEach((row, index) => {
      const rule = protocol[index]!;
      if (calls.includes(rule.kind === "before" ? rule.later : rule.effect)) row.triggered++;
    });
    const unkept = undeclared === undefined ? brokenProtocol(protocol, calls, rule => holds(rule, { input: asked, value: undefined })) : undefined;
    if (undeclared !== undefined) failures.push({ input: asked, calls, reason: undeclared });
    else if (unkept !== undefined) failures.push({ input: asked, calls, reason: `Protocol ${unkept.name} does not hold` });
  }
  return { status: failures.length === 0 ? "passed" : "failed", checked: inputs.length, exhaustive: domain?.exhaustive ?? false, failures, ...(coverage ? { coverage } : {}) };
}
