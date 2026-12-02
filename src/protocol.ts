import type { Rule } from "./rule.js";

// What a behavior says of the calls it makes, apart from what it answers: which call must come
// before another, which may be made only when the input says so, and which at most once.
export type ProtocolRule = (
  | { readonly kind: "before"; readonly name: string; readonly earlier: string; readonly later: string }
  | { readonly kind: "only"; readonly name: string; readonly effect: string; readonly rule: Rule }
  | { readonly kind: "atMostOnce"; readonly name: string; readonly effect: string }
) & {
  // Whether the calls, made for the scope `{ input, value }`, keep the rule: each rule carries its own check, so the runtime that performs a behavior holds only the checks of the rules written.
  readonly kept: (calls: readonly string[], scope: unknown) => boolean;
};

// The first rule the calls break, in the order they were made. Evaluating an `only` rule is the
// caller's to say, since the lean and the method-based runtime each read a rule their own way.
export function brokenProtocol(
  rules: readonly ProtocolRule[] | undefined,
  calls: readonly string[],
  holdsOf: (rule: Rule) => boolean = () => true,
): ProtocolRule | undefined {
  return (rules ?? []).find(rule => {
    switch (rule.kind) {
      case "before": return calls.some((call, index) => call === rule.later && !calls.slice(0, index).includes(rule.earlier));
      case "only": return calls.includes(rule.effect) && !holdsOf(rule.rule);
      case "atMostOnce": return calls.filter(call => call === rule.effect).length > 1;
    }
  });
}

// The rules a behavior declares, with the check `performSync` runs on the effects an answer makes: it throws when a rule is broken. The check is the declaring function's, so a bundle holds it only where a protocol is written.
export type ProtocolRules = readonly ProtocolRule[] & {
  readonly check: (effects: readonly Record<string, unknown>[], discriminant: string, scope: unknown) => void;
};
