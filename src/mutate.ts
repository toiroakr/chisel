import { effect, isEffectRecord } from "./machine.js";
import type { Effect } from "./machine.js";
import { childrenOf, expressionOf, nodeOf } from "./model.js";
import type { Node } from "./model.js";
import { conditionOf, describeRule, isTerm } from "./rule.js";
import type { Operator, Rule } from "./rule.js";

type Choose = Extract<Node, { kind: "choose" }>;

export interface Mutation {
  readonly description: string;
  // The machine's update with the one change made.
  readonly update: unknown;
}

const FLIPPED: Readonly<Record<Operator, Operator>> = { ">": ">=", ">=": ">", "<": "<=", "<=": "<", "==": "!=", "!=": "==" };

const shifted = (value: unknown, by: 1 | -1): unknown =>
  typeof value === "bigint" ? value + BigInt(by) : typeof value === "number" && Number.isSafeInteger(value) ? value + by : undefined;

// The rules one small change away from `rule`: a comparison flipped (`>` to `>=`, `==` to `!=`),
// a whole-number constant moved by one, or a conjunct left out of an `and`.
function variantsOf(rule: Rule): readonly { readonly changed: string; readonly rule: Rule }[] {
  const make = (changes: object): Rule => conditionOf({ ...rule, ...changes } as Rule);
  const out: { changed: string; rule: Rule }[] = [];
  const within = (inner: Rule, wrap: (variant: Rule) => Rule) => {
    for (const variant of variantsOf(inner)) out.push({ changed: variant.changed, rule: wrap(variant.rule) });
  };
  if (rule.kind === "compare") {
    out.push({ changed: `${describeRule(rule)} → ${rule.operator} becomes ${FLIPPED[rule.operator]}`, rule: make({ operator: FLIPPED[rule.operator] }) });
    for (const side of ["left", "right"] as const) {
      for (const by of [1, -1] as const) {
        const moved = isTerm(rule[side]) ? undefined : shifted(rule[side], by);
        if (moved !== undefined) out.push({ changed: `${describeRule(rule)} → constant ${String(rule[side])} becomes ${String(moved)}`, rule: make({ [side]: moved }) });
      }
    }
  } else if (rule.kind === "and" || rule.kind === "or") {
    rule.rules.forEach((part, index) => {
      within(part, variant => make({ rules: rule.rules.map((other, at) => at === index ? variant : other) }));
      if (rule.kind === "and" && rule.rules.length > 1) {
        const rest = rule.rules.filter((_, at) => at !== index);
        out.push({ changed: `delete the guard ${describeRule(part)} of ${describeRule(rule)}`, rule: rest.length === 1 ? rest[0]! : make({ rules: rest }) });
      }
    });
  } else if (rule.kind === "not") within(rule.rule, variant => make({ rule: variant }));
  else if (rule.kind === "all" || rule.kind === "any") within(rule.each, variant => make({ each: variant }));
  return out;
}

const isPlain = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !isTerm(value) && nodeOf(value) === undefined && Object.getPrototypeOf(value) === Object.prototype;

// `template` with every `from` replaced by `to` (a node shared by two places changes in both).
function replaced(template: unknown, from: Node, to: unknown): unknown {
  const memo = new Map<unknown, unknown>();
  const go = (value: unknown): unknown => {
    if (typeof value === "object" && value !== null && memo.has(value)) return memo.get(value);
    const node = nodeOf(value);
    let result = value;
    if (node === from) result = to;
    else if (node !== undefined) {
      const rebuilt = ((): Node => {
        switch (node.kind) {
          case "bind": return { ...node, value: go(node.value), body: go(node.body) };
          case "map": return { ...node, values: go(node.values), body: go(node.body) };
          case "fold": return { ...node, values: go(node.values), initial: go(node.initial), body: go(node.body) };
          case "call": return { ...node, input: go(node.input) };
          case "choose": return { ...node, yes: go(node.yes), no: go(node.no) };
          case "construct": return { ...node, value: go(node.value) };
          default: return { ...node, left: go(node.left), right: go(node.right) };
        }
      })();
      const next = expressionOf(rebuilt);
      const after = childrenOf(next);
      result = childrenOf(value).every((child, index) => child === after[index]) ? value : next;
    } else if (Array.isArray(value)) {
      const items = value.map(go);
      result = items.every((item, index) => item === value[index]) ? value : items;
    } else if (isEffectRecord(value)) {
      const record = value as unknown as Effect<unknown>;
      const state = go(record.state);
      const failure = Object.hasOwn(record, "failure") ? go(record.failure) : undefined;
      result = state === record.state && failure === record.failure ? value
        : effect(record.name, state as never, { ...(Object.hasOwn(record, "failure") ? { failure: failure as never } : {}),
          ...(record.ifUnchanged === undefined ? {} : { ifUnchanged: record.ifUnchanged }), ...(record.writes === undefined ? {} : { writes: record.writes }) });
    } else if (isPlain(value)) {
      const entries = Object.entries(value).map(([key, child]) => [key, go(child)] as const);
      result = entries.every(([key, child]) => child === value[key]) ? value : Object.fromEntries(entries);
    }
    if (typeof value === "object" && value !== null) memo.set(value, result);
    return result;
  };
  return go(template);
}

function chooses(template: unknown): readonly Choose[] {
  const found = new Set<Choose>();
  const seen = new Set<unknown>();
  const visit = (value: unknown) => {
    if (typeof value === "object" && value !== null) { if (seen.has(value)) return; seen.add(value); }
    const node = nodeOf(value);
    if (node?.kind === "choose") found.add(node);
    for (const child of childrenOf(value)) visit(child);
  };
  visit(template);
  return [...found];
}

// Every machine update one small change away from `update`, never guessed: a guard of a `choose`
// changed (a comparison flipped, a constant moved by one, a conjunct left out) or the whole guard
// deleted, the choice always taking its `yes` branch.
export function mutationsOf(update: unknown): readonly Mutation[] {
  const out: Mutation[] = [];
  for (const choice of chooses(update)) {
    for (const variant of variantsOf(choice.condition)) {
      out.push({ description: `change guard: ${variant.changed}`, update: replaced(update, choice, expressionOf({ ...choice, condition: variant.rule })) });
    }
    out.push({ description: `delete the guard ${describeRule(choice.condition)}`, update: replaced(update, choice, choice.yes) });
  }
  return out;
}
