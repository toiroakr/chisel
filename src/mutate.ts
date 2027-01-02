import { effect, isEffectRecord, withUpdate } from "./machine.js";
import type { Effect } from "./machine.js";
import { childrenOf, expressionOf, nodeOf } from "./model.js";
import type { Node } from "./model.js";
import { SpecificationError } from "./errors.js";
import { deepEqual } from "./equal.js";
import { isRecord, isRuleLike, siteKey, siteOf } from "./mutation-site.js";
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

// `rule` with `go` applied to the rules it is made of; the rule itself when none changes, so identity says whether anything did.
function rebuiltRule(rule: Rule, goTo: (value: unknown) => unknown): Rule {
  // A boolean settles a `choose` condition as a whole, but nothing reads one as a part of a rule: it would stand there as a rule of no kind, and hold of nothing.
  const go = goTo;
  const goRule = (value: unknown): unknown => {
    const changed = goTo(value);
    if (typeof changed === "boolean") throw new SpecificationError(`A boolean replaces a rule inside ${rule.kind}; write the rule it stands for, or replace the whole condition of the choice`);
    return changed;
  };
  switch (rule.kind) {
    case "and": case "or": {
      const rules = rule.rules.map(part => goRule(part) as Rule);
      return rules.every((part, index) => part === rule.rules[index]) ? rule : conditionOf({ ...rule, rules });
    }
    case "not": { const inner = goRule(rule.rule) as Rule; return inner === rule.rule ? rule : conditionOf({ ...rule, rule: inner }); }
    case "all": case "any": {
      const of = go(rule.of) as typeof rule.of;
      const each = goRule(rule.each) as Rule;
      return of === rule.of && each === rule.each ? rule : conditionOf({ ...rule, of, each });
    }
    case "compare": {
      const left = go(rule.left) as typeof rule.left;
      const right = go(rule.right) as typeof rule.right;
      return left === rule.left && right === rule.right ? rule : conditionOf({ ...rule, left, right });
    }
    case "relation": {
      const subject = go(rule.subject) as typeof rule.subject;
      const other = go(rule.other) as typeof rule.other;
      return subject === rule.subject && other === rule.other ? rule : conditionOf({ ...rule, subject, other });
    }
    default: return rule;
  }
}

const isPlain = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !isTerm(value) && nodeOf(value) === undefined && Object.getPrototypeOf(value) === Object.prototype;

// `template` with every `from` (a node, or a record a mutation site wraps) replaced by `to` (one shared by two places changes in both).
function replaced(template: unknown, from: object, to: unknown): unknown {
  return replacedAll(template, new Map([[from, to]]));
}

// `template` with every key of `replacements` replaced by what it maps to, all in one walk of the template as it was: an inserted replacement is not walked, so a later
// replacement never changes what an earlier one put in.
function replacedAll(template: unknown, replacements: ReadonlyMap<object, unknown>): unknown {
  const memo = new Map<unknown, unknown>();
  const go = (value: unknown): unknown => {
    if (typeof value === "object" && value !== null && memo.has(value)) return memo.get(value);
    const node = nodeOf(value);
    let result = value;
    const key = node !== undefined && replacements.has(node) ? node : typeof value === "object" && value !== null && replacements.has(value) ? value : undefined;
    if (key !== undefined) result = replacements.get(key);
    else if (node !== undefined) {
      const rebuilt = ((): Node => {
        switch (node.kind) {
          case "bind": return { ...node, value: go(node.value), body: go(node.body) };
          case "map": return { ...node, values: go(node.values), body: go(node.body) };
          case "fold": return { ...node, values: go(node.values), initial: go(node.initial), body: go(node.body) };
          case "call": return { ...node, input: go(node.input) };
          case "choose": return { ...node, condition: go(node.condition) as Rule, yes: go(node.yes), no: go(node.no) };
          case "construct": return { ...node, value: go(node.value) };
          case "native": return node;
          default: return { ...node, left: go(node.left), right: go(node.right) };
        }
      })();
      const next = expressionOf(rebuilt);
      const after = childrenOf(next);
      const conditionChanged = node.kind === "choose" && (rebuilt as Choose).condition !== node.condition;
      result = !conditionChanged && childrenOf(value).every((child, index) => child === after[index]) ? value : next;
      // `choose` settles a condition written as a boolean when it is built, so a replacement that is one settles it here too.
      const settled = (rebuilt as Choose).condition as unknown;
      if (node.kind === "choose" && typeof settled === "boolean") result = settled ? (rebuilt as Choose).yes : (rebuilt as Choose).no;
    } else if (isRuleLike(value)) {
      result = rebuiltRule(value as Rule, go);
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

export interface SitePlace { readonly key: object; readonly context: unknown; readonly declaration?: object; readonly paths: readonly (readonly string[] | undefined)[] }

// The places of a machine named with `mutationSite`, by name, in the order a walk of `templates` first reaches them. A choice's condition is read too
// (`childrenOf` leaves it out, as a mutation replaces the choice as a whole), but only as the condition itself, never what it is made of.
export function sitesOf(...templates: readonly unknown[]): ReadonlyMap<string, readonly SitePlace[]> {
  const found = new Map<string, SitePlace[]>();
  const seen = new Set<unknown>();
  const visit = (value: unknown) => {
    if (typeof value === "object" && value !== null) { if (seen.has(value)) return; seen.add(value); }
    const place = siteOf(value);
    const key = siteKey(value);
    if (place !== undefined && key !== undefined) found.set(place.name, [...found.get(place.name) ?? [], { key, context: place.context, ...place.declaration === undefined ? {} : { declaration: place.declaration }, paths: place.paths }]);
    const node = nodeOf(value);
    if (node?.kind === "choose") visit(node.condition);
    for (const child of childrenOf(value)) visit(child);
  };
  for (const template of templates) visit(template);
  return found;
}

// The machine with each named site replaced: in `update`, and in the `where` and `derive` of `initialFrom`, which is how a change to the starts is written.
// A replacement that is a function (and no term, which may be one) is handed the context of each place it replaces. A record site is replaced as a whole where the
// machine still holds it, and leaf by leaf where `ite` or `select` took it apart; a leaf held in two fields takes one value, or the replacement is refused.
export function mutatedMachine<M extends { readonly name?: string; readonly update: unknown; readonly recording?: unknown; readonly initialFrom?: { readonly where?: unknown; readonly derive?: Readonly<Record<string, unknown>> } }>(
  machine: M, sites: ReadonlyMap<string, readonly SitePlace[]>, replacements: Readonly<Record<string, unknown>>): M {
  const chosen = new Map<object, unknown>();
  for (const [name, to] of Object.entries(replacements)) {
    const places = sites.get(name)!;
    const wholeHeld = places.some(place => place.paths.includes(undefined));
    for (const place of places) {
      const given = typeof to === "function" && !isTerm(to) ? (to as (context: unknown) => unknown)(place.context) : to;
      const values = place.paths.map(path => {
        if (path === undefined) return given;
        // An expression has no fields: where the record is still held whole, replacing the whole replaces what it holds.
        if (!isRecord(given)) {
          if (wholeHeld) return chosen.get(place.key);
          throw new SpecificationError(`The replacement of ${name} is not a record, but the machine holds the record leaf by leaf (${path.join(".")}), so each leaf needs its own`);
        }
        const leaf = path.reduce<unknown>((record, field) => (record as Record<string, unknown> | undefined)?.[field], given);
        if (leaf === undefined) throw new SpecificationError(`The replacement of ${name} has no ${path.join(".")}, which the place it replaces holds`);
        return leaf;
      });
      const leaves = values.filter((_, index) => place.paths[index] !== undefined);
      if (leaves.length > 0 && !leaves.every(value => deepEqual(value, leaves[0]))) throw new SpecificationError(`The replacement of ${name} gives different values to one leaf held in two fields`);
      if (!isRecord(given) && place.paths[0] !== undefined) continue;
      if (given === undefined) throw new SpecificationError(`The replacement of ${name} is undefined`);
      chosen.set(place.key, place.paths.includes(undefined) ? given : values[0]);
    }
  }
  const change = (template: unknown) => replacedAll(template, chosen);
  const from = machine.initialFrom;
  return { ...withUpdate(machine, change(machine.recording ?? machine.update)),
    ...from === undefined ? {} : { initialFrom: { ...from, ...from.where === undefined ? {} : { where: change(from.where) },
      ...from.derive === undefined ? {} : { derive: change(from.derive) as Readonly<Record<string, unknown>> } } } };
}
