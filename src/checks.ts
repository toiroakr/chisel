import { SpecificationError } from "./behavior.js";
import type { AnyBehavior, EnsuresClause, ImplementationCases } from "./behavior.js";
import { DATA } from "./data.js";
import { declarationChecks } from "./hooks.js";
import { factsOf, leftOutReadIn, leftOutReadInModel } from "./absence.js";
import { scopesOf } from "./ensures.js";
import { guardScope, offGridEqualityIn } from "./guard-scope.js";
import { childrenOf, modelDependencyIssue, nodeOf } from "./model.js";
import { offGridEquality } from "./off-grid.js";
import { describeTerm, positionOf } from "./rule.js";
import type { Rule } from "./rule.js";
import { fieldOf, isVariantsSchema, schemaAtPath } from "./schema.js";
import type { AnySchema, EnumSchema, ObjectSchema, ObjectShape, OptionalSchema, Schema } from "./schema.js";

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
  if (decision?.kind !== "rules" || typeof decision.otherwise === "function") {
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
  if (decision?.kind !== "rules") {
    return;
  }
  for (const tag of tags) {
    const offGrid = offGridEqualityIn(definition, tag, decision);
    if (offGrid !== undefined) {
      throw new SpecificationError(`guard in ${decision.id} ${offGrid}`);
    }
    const declared = new Set(Object.values(definition.input.variants).flatMap(variant => Object.keys((variant as { readonly shape: object }).shape)));
    declared.delete(definition.input.discriminant);
    const roots = { scope: guardScope(definition, tag), declared, input: { sum: definition.input, tag } };
    if (decision.expression !== undefined) {
      const found = leftOutReadInModel(decision.runs ?? decision.expression, roots);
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
    if (decision.kind !== "rules" || decision.expression === undefined) continue;
    const dependencyIssue = modelDependencyIssue(decision.runs ?? decision.expression, definition, tagsOf.get(decision)!);
    if (dependencyIssue) throw new SpecificationError(dependencyIssue);
    const inspect = (value: unknown): void => {
      const node = nodeOf(value);
      if (node?.kind === "construct" && DATA in node.schema && !constructs?.includes(node.schema)) throw new SpecificationError(`Construction of ${(node.schema as unknown as { name: string }).name} requires an explicit constructs declaration`);
      childrenOf(value).forEach(inspect);
    };
    inspect(decision.runs ?? decision.expression);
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
declarationChecks.run = (decision, definition, tag) => {
  const rules = decision as ImplementationCases<AnyBehavior>[string];
  return rules.kind === "rules" && rules.expression !== undefined ? modelDependencyIssue(rules.runs ?? rules.expression, definition, [tag]) : undefined;
};
