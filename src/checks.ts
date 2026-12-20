import { SpecificationError } from "./behavior.js";
import type { AnyBehavior, EnsuresClause, ImplementationCases, ModelBody } from "./behavior.js";
import { DATA } from "./data.js";
import { declarationChecks } from "./hooks.js";
import { factsOf, leftOutReadIn, leftOutReadInModel } from "./absence.js";
import { scopesOf } from "./ensures.js";
import { guardScope, offGridEqualityIn } from "./guard-scope.js";
import { checkedTemplate, childrenOf, guardsOf, independentParts, inlineInputBindings, declaredFor, modelDependencyIssue, nodeOf, translationOf } from "./model.js";
import { offGridEquality } from "./off-grid.js";
import { selfTerm, conjuncts, constantsOf, decimalStep, describeTerm, holds, isDecimal, isTerm, positionOf, rootsRead, satisfy } from "./rule.js";
import { deepEqual } from "./equal.js";
import { Rational } from "./exact.js";
import type { Decimal } from "decimal.js";
import type { Rule, Term } from "./rule.js";
import { fieldOf, isVariantsSchema, schemaAtPath } from "./schema.js";
import type { AnySchema, AnyVariantsSchema, DecimalSchema, EnumSchema, ObjectSchema, ObjectShape, OptionalSchema, Schema } from "./schema.js";

// The roots an ensures clause reads, the answer narrowed to the cases it names.
function ensuresScope(clause: EnsuresClause, definition: Pick<AnyBehavior, "input" | "result">): AnySchema {
  const { result } = definition;
  const value = clause.cases === undefined || !isVariantsSchema(result)
    ? result
    : { ...result, variants: Object.fromEntries(clause.cases.map(tag => [tag, result.variants[tag]])) };
  return { kind: "object", shape: { input: definition.input, value } } as unknown as AnySchema;
}

function checkMatch(
  definition: AnyBehavior,
  tags: readonly string[],
  decision: ImplementationCases<AnyBehavior>[string],
): void {
  if (decision?.kind !== "model" || typeof decision.otherwise === "function") {
    return;
  }
  const { path: keys, measure } = positionOf(decision.otherwise.on);
  // A match's cases are the values of what it selects; `$lowercase()` would hand
  // it a value no case is written for, and the arms would be measured on another.
  if (measure !== "value") {
    throw new SpecificationError(
      `match in ${decision.id} selects ${describeTerm(decision.otherwise.on)}, not the value of a field`,
    );
  }
  const caseTags = new Set<string>();
  let what = "sum";
  for (const tag of tags) {
    const variant = definition.input.variants[tag] as Schema<unknown>;
    // A match has a case for every value it selects and none for its absence, so a
    // value that may be left out would reach no case; its absence is a case of a
    // sum instead.
    const leftOut = optionalAlong(variant, keys);
    if (leftOut !== undefined) {
      throw new SpecificationError(
        `match in ${decision.id} selects $.${keys.join(".")}, which may be left out at $.${leftOut.join(".")}`,
      );
    }
    // A match selects an enum field, whose cases are its values, or the
    // discriminant of a sum field, whose cases are the sum's.
    const field = schemaAtPath(variant, keys);
    const selected = schemaAtPath(variant, keys.slice(0, -1));
    const cases =
      field?.kind === "enum"
        ? (field as EnumSchema<string>).values
        : selected !== undefined && isVariantsSchema(selected) && selected.discriminant === keys[keys.length - 1]
          ? selected.variantTags
          : undefined;
    if (cases === undefined) {
      throw new SpecificationError(
        `match in ${decision.id} does not select an enum field or the discriminant of a sum field`,
      );
    }
    if (field?.kind === "enum") {
      what = "enum";
    }
    cases.forEach(caseTag => caseTags.add(caseTag));
  }
  const written = Object.keys(decision.otherwise.cases);
  const missing = [...caseTags].find(caseTag => !written.includes(caseTag));
  if (missing !== undefined) {
    throw new SpecificationError(`match in ${decision.id} has no case for ${missing}`);
  }
  const unknown = written.find(caseTag => !caseTags.has(caseTag));
  if (unknown !== undefined) {
    throw new SpecificationError(`match in ${decision.id} has a case ${unknown} the ${what} does not`);
  }
}

function checkGuards(
  definition: AnyBehavior,
  tags: readonly string[],
  decision: ImplementationCases<AnyBehavior>[string],
): void {
  if (decision?.kind !== "model") {
    return;
  }
  for (const tag of tags) {
    const offGrid = offGridEqualityIn(definition, tag, decision);
    if (offGrid !== undefined) {
      throw new SpecificationError(`guard in ${decision.id} ${offGrid}`);
    }
    const declared = new Set(Object.values(definition.input.variants).flatMap(variant => Object.keys((variant as { readonly shape: object }).shape)));
    declared.delete(definition.input.discriminant);
    const roots = { scope: guardScope(definition, tag), declared, input: { sum: definition.input, tag }, outputs: Object.fromEntries(Object.entries(definition.dependencies).map(([name, dependency]) => [name, (dependency as { output: AnySchema }).output])) };
    if (decision.runs !== undefined) {
      const found = leftOutReadInModel(decision.runs, roots);
      if (found !== undefined) throw new SpecificationError(`model ${decision.id} ${found}`);
      continue;
    }
    const facts: ReturnType<typeof factsOf>[number][] = [];
    for (const candidate of decision.guards) {
      const found = leftOutReadIn(candidate.condition, roots, facts);
      if (found !== undefined) throw new SpecificationError(`guard in ${decision.id} ${found}`);
      facts.push(...factsOf(candidate.condition, true));
    }
  }
}

// The keys down to the first optional along a path, if any.
function optionalAlong(schema: Schema<unknown>, keys: readonly string[]): readonly string[] | undefined {
  let current: Schema<unknown> | undefined = schema;
  for (const [index, key] of keys.entries()) {
    const field: Schema<unknown> | undefined =
      current?.kind === "object" ? (current as ObjectSchema<ObjectShape>).shape[key] : undefined;
    if (field?.kind === "optional") {
      return keys.slice(0, index + 1);
    }
    current = field;
  }
  return undefined;
}


function ensuresIssue(clause: EnsuresClause, definition: Pick<AnyBehavior, "input" | "result">): string | undefined {
  const roots = rootsRead(clause.rule);
  if (!roots.has("input") || !roots.has("value")) return "must relate the input to the answer";
  const resolve = ([root, ...keys]: readonly string[]) =>
    scopesOf(root, clause, definition)
      .map(scope => schemaAtPath(scope, keys))
      .find(schema => schema !== undefined);
  return offGridEquality(clause.rule, resolve, "") ?? leftOutReadIn(clause.rule, { scope: ensuresScope(clause, definition) }, [], "");
}

function implementationIssues(
  definition: AnyBehavior,
  tagsOf: ReadonlyMap<unknown, readonly string[]>,
  constructs: readonly Schema<unknown>[] | undefined,
): void {
  for (const decision of tagsOf.keys() as IterableIterator<ImplementationCases<AnyBehavior>[string]>) {
    if (decision.kind !== "model" || decision.runs === undefined) continue;
    const dependencyIssue = modelDependencyIssue(decision.runs, definition, tagsOf.get(decision)!);
    if (dependencyIssue) throw new SpecificationError(dependencyIssue);
    const inspect = (value: unknown): void => {
      const node = nodeOf(value);
      if (node?.kind === "construct" && DATA in node.schema && !constructs?.includes(node.schema)) throw new SpecificationError(`Construction of ${(node.schema as unknown as { name: string }).name} requires an explicit constructs declaration`);
      childrenOf(value).forEach(inspect);
    };
    inspect(decision.runs);
  }
  for (const [decision, tags] of tagsOf) {
    checkMatch(definition, tags, decision as ImplementationCases<AnyBehavior>[string]);
    checkGuards(definition, tags, decision as ImplementationCases<AnyBehavior>[string]);
  }
}

declarationChecks.refine = (rule, schema) =>
  offGridEquality(rule, keys => fieldOf(schema, keys), "$") ?? leftOutReadIn(rule, { scope: schema });
declarationChecks.ensures = ensuresIssue;
declarationChecks.implementation = implementationIssues;
// A template the checks froze reads the same on every run, so that it was found sound is kept for what the check reads of the behavior and the case.
const sound = new WeakMap<object, Set<string>>();
declarationChecks.run = (decision, definition, tag) => {
  const rules = decision as ImplementationCases<AnyBehavior>[string];
  if (rules.kind !== "model" || rules.runs === undefined) return undefined;
  const runs: unknown = rules.runs;
  if (typeof runs !== "object" || runs === null || isTerm(runs) || !Object.isFrozen(runs)) return modelDependencyIssue(runs, definition, [tag]);
  const declared = declaredFor(definition, tag);
  if (sound.get(runs)?.has(declared)) return undefined;
  const issue = modelDependencyIssue(runs, definition, [tag]);
  if (issue === undefined) sound.set(runs, (sound.get(runs) ?? new Set<string>()).add(declared));
  return issue;
};

function satisfiedPlaceholder(schema: AnySchema, base: (name?: string) => unknown, invariants: readonly Rule[], name?: string): unknown {
      // An enum has no value to step to, so a rule on one, its own or one an
      // enclosing object or sum writes on it, takes the first value that rule keeps
      // among those the enum's own invariants keep; a decimal steps by the unit of
      // its last digit.
      const stepAt = (path: readonly string[]) => {
        const at = fieldOf(schema, path);
        if (at?.kind === "enum") {
          return { among: (at as EnumSchema<string>).values.filter(value => at.invariants.every(rule => holds(rule, value))) };
        }
        // A decimal of any scale steps exactly, one digit finer than any value the
        // invariants write, so a step past one bound stays short of the next.
        // The field's own invariants count too, so a step an enclosing rule takes
        // stays short of a finer bound the field writes on itself.
        const finer = at?.kind === "decimal" ? Math.max(finest, ...placesIn(at.invariants)) : finest;
        return at?.kind === "decimal" ? ((at as DecimalSchema).scale === undefined ? (value: unknown, direction: 1 | -1) => decimalStep(Math.max((value as Decimal).decimalPlaces(), finer + 1))(value, direction) : decimalStep((at as DecimalSchema).scale!))
          : at?.kind === "int64" ? (value: unknown, direction: 1 | -1) => (value as bigint) + BigInt(direction)
          : at?.kind === "rational" ? (value: unknown, direction: 1 | -1) => (value as Rational).plus(new Rational(BigInt(direction))) : undefined;
      };
      const placesIn = (rules: readonly Rule[]) => constantsOf(rules).filter(isDecimal).map(value => value.decimalPlaces());
      const finest = Math.max(0, ...placesIn(invariants));
      // Stepping past one bound may break another written before it, so the
      // rules are read again until they hold, a pass changes nothing, or a value
      // comes round again (rules no value keeps).
      const rules = invariants.flatMap(conjuncts);
      let value = base(name);
      const seen: unknown[] = [value];
      for (let pass = 0; pass <= 2 * rules.length + 2; pass++) {
        const next = rules.reduce<unknown>((current, rule) => satisfy(rule, current, stepAt), value);
        if (rules.every(rule => holds(rule, next)) || seen.some(earlier => deepEqual(earlier, next))) return next;
        seen.push(next);
        value = next;
      }
      return value;
}

declarationChecks.placeholder = satisfiedPlaceholder;

// The schema a path reaches, through a sum where every case declaring the next
// key declares it with one schema; undefined where it reaches none or several.
function declaredAt(schema: Schema<unknown>, keys: readonly string[]): Schema<unknown> | undefined {
  const unwrapped = (schema as { readonly kind?: string }).kind === "optional" ? (schema as OptionalSchema<unknown>).schema : schema;
  const [key, ...rest] = keys;
  if (key === undefined) return unwrapped;
  if (isVariantsSchema(unwrapped)) {
    const found = (Object.values(unwrapped.variants) as ObjectSchema<ObjectShape>[]).flatMap(variant => Object.hasOwn(variant.shape, key) ? [variant.shape[key]!] : []);
    return found.length > 0 && found.every(field => field === found[0]) ? declaredAt(found[0]!, rest) : undefined;
  }
  if ((unwrapped as { readonly kind?: string }).kind !== "object") return undefined;
  const { shape } = unwrapped as ObjectSchema<ObjectShape>;
  return Object.hasOwn(shape, key) ? declaredAt(shape[key]!, rest) : undefined;
}

declarationChecks.analysis = (rules, definition, tags) => {
  const decision = rules as ModelBody<unknown, unknown, unknown>;
  const schemaAt = (path: readonly string[]) => {
    const found = tags.map(tag => declaredAt(definition.input.variants[tag] as Schema<unknown>, path));
    return found.every(schema => schema !== undefined && schema === found[0]) ? found[0] : undefined;
  };
  const expression = inlineInputBindings(decision.runs, schemaAt);
  return expression === decision.runs ? undefined : { expression, translate: translationOf(decision.runs, expression), guards: guardsOf(expression) as never };
};
declarationChecks.parts = runs => independentParts(runs) as readonly never[] | undefined;

// Not schemaAtPath: that stops at a sum so a match selects its discriminant,
// while a term reaches a field through a nested sum any of whose cases declares it.
function reachesPath(schema: Schema<unknown>, keys: readonly string[]): boolean {
  let unwrapped = schema;
  while ((unwrapped as { readonly kind?: string }).kind === "optional") unwrapped = (unwrapped as OptionalSchema<unknown>).schema;
  const [key, ...rest] = keys;
  if (key === undefined) {
    return true;
  }
  if (isVariantsSchema(unwrapped)) {
    return Object.values(unwrapped.variants).some(variant =>
      reachesPath(variant as Schema<unknown>, keys),
    );
  }
  if ((unwrapped as { readonly kind?: string }).kind !== "object") {
    return false;
  }
  const { shape } = unwrapped as ObjectSchema<ObjectShape>;
  return Object.hasOwn(shape, key) && reachesPath(shape[key]!, rest);
}

function disregardedPaths(
  name: string,
  input: AnyVariantsSchema,
  written: Readonly<Record<string, ((input: never) => readonly Term<unknown>[]) | undefined>>,
): Readonly<Record<string, readonly (readonly string[])[]>> {
  const pathsOf = (builder: (input: never) => readonly Term<unknown>[]) =>
    builder(selfTerm() as never).map(term => positionOf(term).path);
  const byDefault = written.$default === undefined ? [] : pathsOf(written.$default);
  const covered = input.variantTags.filter(tag => ownKey(written, tag) === undefined);
  const declares = (tag: string, keys: readonly string[]) =>
    reachesPath(input.variants[tag] as Schema<unknown>, keys);
  const stray = byDefault.find(keys => !covered.some(tag => declares(tag, keys)));
  if (stray !== undefined) {
    throw new SpecificationError(
      `${name} disregards ${stray.join(".")}, which no case $default covers declares`,
    );
  }
  return Object.fromEntries(
    input.variantTags.flatMap(tag => {
      const builder = ownKey(written, tag);
      if (builder !== undefined) {
        return [[tag, pathsOf(builder)]];
      }
      const paths = byDefault.filter(keys => declares(tag, keys));
      return paths.length === 0 ? [] : [[tag, paths]];
    }),
  );
}


declarationChecks.disregards = disregardedPaths;

function ownKey<T>(record: Readonly<Record<string, T>>, key: string): T | undefined {
  return Object.hasOwn(record, key) ? record[key] : undefined;
}
declarationChecks.guards = template => guardsOf(template) as readonly never[];
declarationChecks.template = template => checkedTemplate(template);
// What `pipe` of the function-based root leaves to the checks: each rule of a schema a behavior reads is held to the laws `refine` of the method-based runtime holds a rule to.
function invariantIssue(schema: AnySchema, seen: Set<AnySchema> = new Set()): string | undefined {
  if (seen.has(schema)) return undefined;
  seen.add(schema);
  const named = schema.invariants.flatMap(rule => (rule.name === undefined ? [] : [rule.name]));
  const repeated = named.find((name, index) => named.indexOf(name) !== index);
  if (repeated !== undefined) return `Invariant ${repeated} is declared more than once`;
  for (const rule of schema.invariants) {
    const refused = declarationChecks.refine?.(rule, schema);
    if (refused !== undefined) return `refine ${refused}`;
  }
  const { shape, variants, element, schema: inner, value } = schema as unknown as {
    shape?: Record<string, AnySchema>; variants?: Record<string, AnySchema>; element?: AnySchema; schema?: AnySchema; value?: AnySchema;
  };
  // A literal's `value` is the value it holds, not a schema, so only what carries invariants is read.
  for (const child of [...Object.values(shape ?? {}), ...Object.values(variants ?? {}), element, inner, value]) {
    const found = Array.isArray((child as AnySchema | undefined)?.invariants) ? invariantIssue(child!, seen) : undefined;
    if (found !== undefined) return found;
  }
  return undefined;
}
declarationChecks.behavior = (_name, ensures, options) => {
  const names = ensures.map(item => item.name);
  const repeated = names.find((item, index) => names.indexOf(item) !== index);
  if (repeated !== undefined) throw new SpecificationError(`Ensures ${repeated} is declared more than once`);
  for (const item of ensures) {
    const found = ensuresIssue(item, options);
    if (found !== undefined) throw new SpecificationError(`Ensures ${item.name} ${found}`);
  }
  for (const schema of [options.input, options.result, options.effects]) {
    const found = invariantIssue(schema as AnySchema);
    if (found !== undefined) throw new Error(found);
  }
};
declarationChecks.cases = (definition, cases, constructs) => {
  const byDecision = new Map<unknown, string[]>();
  for (const [tag, decision] of Object.entries(cases)) byDecision.set(decision, [...(byDecision.get(decision) ?? []), tag]);
  implementationIssues(definition, byDecision, constructs);
};
