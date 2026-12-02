import type { ElementLabels, Rule } from "./rule.js";
import { childrenOf, dependencyName, nodeOf } from "./model.js";
import { describeTerm, isTerm, localLabel, termData } from "./rule.js";
import type { AnySchema, ArraySchema, ObjectSchema, ObjectShape, OptionalSchema, VariantTable } from "./schema.js";

// A comparison reading a value that may be left out would hold whenever it is,
// so it is refused where it is written: an absence is a case of a sum, and a
// field of some cases of a sum is read under a test of its discriminant.

export interface Fact {
  readonly rule: Rule;
  readonly outcome: boolean;
}

export interface Roots {
  readonly scope: AnySchema;
  // What each dependency the behavior declares answers, so a call can be read as what it answers.
  readonly outputs?: Readonly<Record<string, AnySchema>>;
  readonly locals?: ReadonlyMap<string, AnySchema>;
  // How an element of `all`/`any` is named to the author, `$.xs[]`, rather than
  // by the internal name its term is rooted at.
  readonly labels?: ElementLabels;
  // Names some case of the input declares, so one the checked case leaves out is a field it lacks rather than a name the scope does not list.
  readonly declared?: ReadonlySet<string>;
  // The input sum and the case checked: once the facts settle another case, nothing is read under this one.
  readonly input?: { readonly sum: { readonly discriminant: string; readonly variants: VariantTable }; readonly tag: string };
}

// What a rule settled with the outcome tells of the comparisons in it.
export function factsOf(rule: Rule, outcome: boolean): readonly Fact[] {
  switch (rule.kind) {
    case "compare":
      return [{ rule, outcome }];
    case "and":
      return outcome ? rule.rules.flatMap(part => factsOf(part, true)) : [];
    case "or":
      return outcome ? [] : rule.rules.flatMap(part => factsOf(part, false));
    case "not":
      return factsOf(rule.rule, !outcome);
    default:
      return [];
  }
}

// The first read of the rule that may be left out, described, or undefined.
export function leftOutReadIn(rule: Rule, roots: Roots, facts: readonly Fact[] = [], label = "$"): string | undefined {
  switch (rule.kind) {
    case "and":
    case "or": {
      const known = [...facts];
      for (const part of rule.rules) {
        const found = leftOutReadIn(part, roots, known, label);
        if (found !== undefined) return found;
        known.push(...factsOf(part, rule.kind === "and"));
      }
      return undefined;
    }
    case "not":
      return leftOutReadIn(rule.rule, roots, facts, label);
    case "all":
    case "any": {
      const found = leftOutOperand(rule.of, roots, facts, label);
      if (found !== undefined) return found;
      const of = termData(rule.of);
      const arrays = of.kind === "position" ? resolve(of.path, roots, facts) : [];
      for (const array of arrays) {
        if (array.kind !== "array") continue;
        const locals = new Map(roots.locals ?? []);
        locals.set(rule.element, (array as ArraySchema<unknown>).element as AnySchema);
        const labels = { ...roots.labels, [rule.element]: `${describeTerm(rule.of, label, roots.labels)}[]` };
        const inner = leftOutReadIn(rule.each, { ...roots, locals, labels }, facts, label);
        if (inner !== undefined) return inner;
      }
      return undefined;
    }
    case "compare":
      if (!isTerm(rule.left) && !isTerm(rule.right)) return undefined;
      for (const side of [rule.left, rule.right]) {
        if (side === undefined) return "compares with undefined, which no value is: write the absence as a case of a sum";
        const found = leftOutOperand(side, roots, facts, label);
        if (found !== undefined) return found;
      }
      return undefined;
    case "relation":
      // The subject is read first, as the comparison above reads its left side, so a missing read on it is not masked by an undefined other.
      return leftOutOperand(rule.subject, roots, facts, label)
        ?? (rule.other === undefined
          ? `$${rule.relation} with undefined, which no value is: write the absence as a case of a sum`
          : leftOutOperand(rule.other, roots, facts, label));
  }
}

// Rules and models compare text as NFC, so a value that is only carried as
// written must not be read by one: it would answer as if it were normalized.
function carriedOnly(operand: unknown, roots: Roots, facts: readonly Fact[], label: string): string | undefined {
  if (!isTerm(operand)) {
    // What a choice hands on is read as what it chooses between.
    const node = nodeOf(operand);
    if (node?.kind === "call") {
      const name = dependencyName(node.dependency as never);
      return roots.outputs?.[name]?.kind === "rawString" ? `calls ${name}, which answers a rawString, which is only carried: have it answer a string() instead` : undefined;
    }
    return node?.kind === "choose" ? carriedOnly(node.yes, roots, facts, label) ?? carriedOnly(node.no, roots, facts, label) : undefined;
  }
  const data = termData(operand);
  const paths = data.kind === "position" ? [data.path] : data.parts.map(part => part.path);
  const path = paths.find(found => resolve(found, roots, facts).some(schema => schema.kind === "rawString"));
  return path === undefined ? undefined : `reads ${render(path, label, roots)}, a rawString, which is only carried: compare a string() instead`;
}

function leftOutOperand(operand: unknown, roots: Roots, facts: readonly Fact[], label: string): string | undefined {
  if (!isTerm(operand)) return undefined;
  const carried = carriedOnly(operand, roots, facts, label);
  if (carried !== undefined) return carried;
  const data = termData(operand);
  const paths = data.kind === "position" ? [data.path] : data.parts.map(part => part.path);
  for (const path of paths) {
    const at = leftOutAt(path, roots, facts);
    if (at !== undefined) {
      const read = render(path, label, roots);
      const where = render(path.slice(0, at), label, roots);
      return read === where || at === 0
        ? `reads ${read}, which may be left out: write its absence as a case of a sum`
        : `reads ${read}, which may be left out at ${where}: write its absence as a case of a sum`;
    }
  }
  return undefined;
}

function render(path: readonly string[], label: string, roots: Roots): string {
  const [first, ...rest] = path;
  if (first === undefined) return label;
  const named = (roots.labels !== undefined && Object.hasOwn(roots.labels, first) ? roots.labels[first] : undefined) ?? (first.startsWith("#local:") ? localLabel(first) : undefined);
  if (named !== undefined) return [named, ...rest].join(".");
  return first.startsWith("#") || label === "" ? path.join(".") : [label, ...path].join(".");
}

// How many keys of the path lead to where it may be left out, or undefined
// where the value it reads is always there.
function leftOutAt(path: readonly string[], roots: Roots, facts: readonly Fact[]): number | undefined {
  if (roots.input !== undefined && !casesLeft(roots.input.sum, [], facts).includes(roots.input.tag)) return undefined;
  // The input's discriminant is restored by parse whatever a case declares of it.
  if (roots.input !== undefined && roots.locals?.get(path[0] ?? "") === undefined && path[0] === roots.input.sum.discriminant) return undefined;
  const local = path.length > 0 ? roots.locals?.get(path[0]!) : undefined;
  // Every case a sum may still hold is walked, so a field one of them leaves
  // out is found whichever case is declared first.
  const from = (current: AnySchema | undefined, index: number): number | undefined => {
    if (current === undefined) return undefined;
    if (current.kind === "optional") return index;
    if (index === path.length) return undefined;
    const key = path[index]!;
    // An entry of a record, or an element of an array, read by its key may be missing.
    if (current.kind === "record" || current.kind === "array") return index + 1;
    if (current.kind === "object") {
      const { shape } = current as ObjectSchema<ObjectShape>;
      // Below the root a field the object does not declare is one left out; at the root the name may be a local or a dependency the scope does not list.
      if (!Object.hasOwn(shape, key)) return index > (local === undefined ? 0 : 1) || (local === undefined && roots.declared?.has(key)) ? index : undefined;
      return from(shape[key], index + 1);
    }
    if (current.kind === "variants") {
      const sum = current as AnySchema & { readonly discriminant: string; readonly variants: VariantTable };
      if (key === sum.discriminant) return undefined;
      const cases = casesLeft(sum, path.slice(0, index), facts).map(tag => sum.variants[tag]!.shape);
      if (cases.some(shape => !Object.hasOwn(shape, key))) return index;
      const found = cases.map(shape => from(shape[key], index + 1)).filter((at): at is number => at !== undefined);
      return found.length === 0 ? undefined : Math.min(...found);
    }
    return undefined;
  };
  return from(local ?? roots.scope, local === undefined ? 0 : 1);
}

// What the choices around each choose settle when it is read: the condition of
// each enclosing choose, held in its yes and failed in its no. A choose reached
// under different facts keeps none, since neither holds of every read of it.
export function choiceFacts(template: unknown): ReadonlyMap<unknown, readonly Fact[]> {
  const found = new Map<unknown, readonly Fact[] | undefined>();
  function visit(value: unknown, facts: readonly Fact[]) {
    const node = nodeOf(value);
    if (node?.kind === "choose") {
      const known = found.get(node);
      const same = known !== undefined && known.length === facts.length && known.every((fact, index) => fact.rule === facts[index]!.rule && fact.outcome === facts[index]!.outcome);
      found.set(node, found.has(node) && !same ? undefined : facts);
      visit(node.yes, [...facts, ...factsOf(node.condition, true)]);
      visit(node.no, [...facts, ...factsOf(node.condition, false)]);
      return;
    }
    childrenOf(value).forEach(child => visit(child, facts));
  }
  visit(template, []);
  return new Map([...found].map(([node, facts]) => [node, facts ?? []]));
}

export function casesLeft(sum: { readonly discriminant: string; readonly variants: VariantTable }, at: readonly string[], facts: readonly Fact[]): readonly string[] {
  let tags = Object.keys(sum.variants);
  for (const { rule, outcome } of facts) {
    if (rule.kind !== "compare" || (rule.operator !== "==" && rule.operator !== "!=")) continue;
    for (const [term, bound] of [[rule.left, rule.right], [rule.right, rule.left]] as const) {
      if (!isTerm(term) || typeof bound !== "string") continue;
      const data = termData(term);
      if (data.kind !== "position" || data.measure !== "value" || data.path.length !== at.length + 1) continue;
      if (!at.every((key, index) => data.path[index] === key) || data.path[at.length] !== sum.discriminant) continue;
      const equal = (rule.operator === "==") === outcome;
      tags = tags.filter(tag => (tag === bound) === equal);
    }
  }
  return tags;
}

// Every schema a path may reach: through each case of a sum still possible
// that declares the next key.
function resolve(path: readonly string[], roots: Roots, facts: readonly Fact[]): readonly AnySchema[] {
  const local = path.length > 0 ? roots.locals?.get(path[0]!) : undefined;
  const from = (current: AnySchema | undefined, index: number): readonly AnySchema[] => {
    if (current?.kind === "optional") current = (current as OptionalSchema<unknown>).schema as AnySchema;
    if (current === undefined) return [];
    if (index === path.length) return [current];
    const key = path[index]!;
    if (current.kind === "object") {
      const { shape }: { shape: ObjectShape } = current as ObjectSchema<ObjectShape>;
      return Object.hasOwn(shape, key) ? from(shape[key], index + 1) : [];
    }
    if (current.kind === "variants") {
      const sum = current as AnySchema & { readonly discriminant: string; readonly variants: VariantTable };
      return casesLeft(sum, path.slice(0, index), facts)
        .filter(tag => Object.hasOwn(sum.variants[tag]!.shape, key))
        .flatMap(tag => from(sum.variants[tag]!.shape[key], index + 1));
    }
    return [];
  };
  return from(local ?? roots.scope, local === undefined ? 0 : 1);
}

// The same over a model: each choice is read under what the choices around it
// settled, and a local is read as the schema it was bound under.
export function leftOutReadInModel(template: unknown, roots: Roots, facts: readonly Fact[] = []): string | undefined {
  const node = nodeOf(template);
  const within = (name: string, schema: AnySchema) => ({ ...roots, locals: new Map([...(roots.locals ?? []), [name, schema]]) });
  switch (node?.kind) {
    case "choose":
      return leftOutReadIn(node.condition, roots, facts)
        ?? leftOutReadInModel(node.yes, roots, [...facts, ...factsOf(node.condition, true)])
        ?? leftOutReadInModel(node.no, roots, [...facts, ...factsOf(node.condition, false)]);
    case "bind":
      return leftOutReadInModel(node.value, roots, facts) ?? leftOutReadInModel(node.body, within(node.name, node.schema as AnySchema), facts);
    case "map":
      return leftOutReadInModel(node.values, roots, facts) ?? leftOutReadInModel(node.body, within(node.name, node.element as AnySchema), facts);
    case "fold": {
      const body = { ...within(node.name, node.element as AnySchema) };
      return leftOutReadInModel(node.values, roots, facts) ?? leftOutReadInModel(node.initial, roots, facts)
        ?? leftOutReadInModel(node.body, { ...body, locals: new Map([...(body.locals ?? []), [node.accumulator, node.output as AnySchema]]) }, facts);
    }
    case "operation":
      if (node.operator === "concat") {
        const carried = carriedOnly(node.left, roots, facts, "$") ?? carriedOnly(node.right, roots, facts, "$");
        if (carried !== undefined) return carried;
      }
      for (const child of childrenOf(template)) {
        const found = leftOutReadInModel(child, roots, facts);
        if (found !== undefined) return found;
      }
      return undefined;
    default:
      for (const child of childrenOf(template)) {
        const found = leftOutReadInModel(child, roots, facts);
        if (found !== undefined) return found;
      }
      return undefined;
  }
}
