import type { Rule } from "./rule.js";

// A rule folded with the constants it is joined to: `true` is what `and` ignores, `false` what `or` ignores, and the other one settles the whole.
export function join<R extends Rule>(absorbing: boolean, values: readonly (boolean | R)[], make: (rules: readonly R[]) => R): boolean | R {
  const rest = values.filter(value => value !== !absorbing);
  if (rest.includes(absorbing)) return absorbing;
  if (rest.length === 0) return !absorbing;
  return rest.length === 1 ? rest[0]! : make(rest as R[]);
}

export const negate = <R extends Rule>(value: boolean | R, make: (rule: R) => R): boolean | R => typeof value === "boolean" ? !value : make(value);
