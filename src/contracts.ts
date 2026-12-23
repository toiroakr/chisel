// The relation between inputs and results, independent of any implementation.
import { isCaseOnly, isTodo } from "./behavior.js";
import type { AnyBehavior } from "./behavior.js";
import { constantsOf, domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { SpecificationError } from "./errors.js";
import { isVariantsSchema, tagOf } from "./schema.js";
import type { ExampleSet } from "./specification.js";
import { holds } from "./rule.js";
import type { Rule, Operator } from "./rule.js";

export interface ContractOptions {
  /** Maximum number of candidate input/result pairs per search. */
  readonly candidates?: number;
}

export interface ContractRow {
  readonly name: string;
  readonly given: unknown;
  readonly status: "entailed" | "underconstrained" | "contradiction" | "refuted" | "invalid" | "unanswered" | "undetermined";
  readonly expected?: unknown;
  readonly alternative?: unknown;
}

function limitOf(options: ContractOptions) {
  const limit = options.candidates ?? 4096;
  if (!Number.isSafeInteger(limit) || limit < 1) throw new SpecificationError("Expected a positive contract search limit");
  return limit;
}

function scopeOf(definition: AnyBehavior) {
  if (definition.effectless !== true || Object.keys(definition.dependencies).length || definition.protocol?.length) {
    throw new SpecificationError("Contract analysis requires an effectless behavior without dependencies");
  }
  return constantsOf(definition.ensures.map(clause => clause.rule));
}

function domains(definition: AnyBehavior, limit: number) {
  const constants = scopeOf(definition);
  return {
    inputs: domainOf(definition.input, limit, constants, { signedZero: true }),
    results: domainOf(definition.result, limit, constants, { signedZero: true }),
  };
}

const compiled = (clause: AnyBehavior["ensures"][number]) =>
  (clause as { holds?: (scope: unknown) => boolean }).holds;

function allows(behavior: AnyBehavior, input: unknown, result: unknown): boolean {
  const tag = isVariantsSchema(behavior.result) ? tagOf(behavior.result, result) : undefined;
  const scope = { input, value: result };
  return behavior.ensures.every(clause =>
    (clause.cases !== undefined && (tag === undefined || !clause.cases.includes(tag))) ||
    (compiled(clause)?.(scope) ?? holds(clause.rule, scope)));
}

// An empty set of allowed outputs must never prove a row by vacuous implication.
export function checkContract<B extends AnyBehavior>(examples: ExampleSet<B>, options: ContractOptions = {}) {
  const definition = examples.behavior;
  let remaining = limitOf(options);
  const results = domainOf(definition.result, remaining, scopeOf(definition), { signedZero: true });
  const rows = examples.rows.map(({ name, given, expect }): ContractRow => {
    const row = { name, given };
    const input = definition.input.parse(given);
    if (!input.success) return { ...row, status: "invalid" };
    if (isTodo(expect)) return { ...row, status: "unanswered" };
    const expected: unknown = expect.result;
    const schema = definition.result;
    let matches: (result: unknown) => boolean;
    let rejected = false;
    if (isCaseOnly(expected)) {
      if (!isVariantsSchema(schema) || !schema.variantTags.includes(expected.case)) return { ...row, status: "invalid" };
      matches = result => tagOf(schema, result) === expected.case;
    } else {
      const parsed = schema.parse(expected);
      if (!parsed.success) return { ...row, status: "invalid" };
      matches = result => deepEqual(result, parsed.value);
      rejected = !allows(definition, input.value, parsed.value);
    }
    const detail = { ...row, expected };
    let found = !isCaseOnly(expected) && !rejected;
    let other: { alternative: unknown } | undefined;
    let exhaustive = results.exhaustive;
    for (const result of results.values) {
      if (remaining <= 0) { exhaustive = false; break; }
      remaining--;
      if (!allows(definition, input.value, result)) continue;
      if (matches(result)) found = true;
      else other ??= { alternative: result };
      if (other && (found || rejected)) break;
    }
    if (other && found) return { ...detail, ...other, status: "underconstrained" };
    if ((other && exhaustive) || (rejected && (other || !exhaustive))) return { ...detail, ...other, status: "refuted" };
    if (!exhaustive) return { ...detail, ...other, status: "undetermined" };
    return { ...detail, status: found ? "entailed" : "contradiction" };
  });
  return { behavior: definition.name, rows, entailed: rows.length > 0 && rows.every(row => row.status === "entailed") };
}

export type ContractFinding =
  | { readonly kind: "contradiction"; readonly input: unknown }
  | { readonly kind: "ambiguous"; readonly input: unknown; readonly answers: readonly unknown[] };

export function analyzeContract(definition: AnyBehavior, options: ContractOptions & { deterministic?: boolean } = {}) {
  const limit = limitOf(options);
  const { inputs, results } = domains(definition, limit);
  const findings: ContractFinding[] = [];
  let checked = 0;
  let complete = inputs.exhaustive && results.exhaustive && inputs.values.length > 0;
  outer: for (const input of inputs.values) {
    const answers: unknown[] = [];
    for (const result of results.values) {
      if (checked === limit) { complete = false; break outer; }
      checked++;
      if (allows(definition, input, result) && answers.length < 2) answers.push(result);
    }
    if (answers.length === 0 && results.exhaustive) findings.push({ kind: "contradiction", input });
    if (options.deterministic && answers.length > 1) findings.push({ kind: "ambiguous", input, answers });
  }
  const status = findings.length ? "refuted" : complete ? "held" : "undetermined";
  return { behavior: definition.name, status, complete, checked, findings } as const;
}

type Witness = { readonly input: unknown; readonly result: unknown };
export interface ContractDiff {
  readonly status: "equivalent" | "weakened" | "strengthened" | "changed" | "undetermined";
  readonly added?: Witness;
  readonly removed?: Witness;
  readonly reason?: string;
}

// Only compare contracts on the very same finite domains. A newly invalid input
// must not be mistaken for an input whose contract forbids every result.
export function diffContracts(before: AnyBehavior, after: AnyBehavior, options: ContractOptions = {}): ContractDiff {
  const limit = limitOf(options);
  const left = domains(before, limit), right = domains(after, limit);
  for (const kind of ["inputs", "results"] as const) {
    const a = left[kind], b = right[kind];
    if (!a.exhaustive || !b.exhaustive || !a.values.length || a.values.length !== b.values.length ||
        !a.values.every((value, i) => deepEqual(value, b.values[i]) || b.values.some(other => deepEqual(value, other)))) {
      return { status: "undetermined", reason: "Need identical, nonempty finite " + kind };
    }
  }
  let remaining = limit;
  const changes: { added?: Witness; removed?: Witness } = {};
  for (const input of left.inputs.values) {
    for (const result of left.results.values) {
      if (remaining-- <= 0) return { status: "undetermined", ...changes, reason: "Pair limit reached" };
      const was = allows(before, input, result), now = allows(after, input, result);
      if (!was && now) changes.added ??= { input, result };
      if (was && !now) changes.removed ??= { input, result };
      if (changes.added && changes.removed) return { status: "changed", ...changes };
    }
  }
  return { status: changes.added ? "weakened" : changes.removed ? "strengthened" : "equivalent", ...changes };
}

const flipped: Record<Operator, Operator> = { "<": "<=", "<=": "<", ">": ">=", ">=": ">", "==": "!=", "!=": "==" };

function* variants(rule: Rule, path: string): Generator<[string, Rule]> {
  if (rule.kind === "compare") {
    yield [path + " " + rule.operator + " to " + flipped[rule.operator], { ...rule, operator: flipped[rule.operator] }];
  } else if (rule.kind === "and" || rule.kind === "or") {
    yield [path + " swap " + rule.kind, { ...rule, kind: rule.kind === "and" ? "or" : "and" }];
    for (const [index, child] of rule.rules.entries()) {
      const at = path + "[" + index + "]";
      if (rule.rules.length > 1) yield ["drop " + at, { ...rule, rules: rule.rules.filter((_, i) => i !== index) }];
      for (const [description, changed] of variants(child, at)) yield [description, { ...rule, rules: rule.rules.with(index, changed) }];
    }
  } else if (rule.kind === "not") {
    for (const [description, changed] of variants(rule.rule, path + ".not")) yield [description, { ...rule, rule: changed }];
  }
}

function* changes(definition: AnyBehavior) {
  const clauses = definition.ensures;
  for (const [index, clause] of clauses.entries()) {
    yield { description: "remove " + clause.name, ensures: clauses.filter((_, i) => i !== index) };
    // The root stores a compiled predicate on the original clause. Reusing it
    // after rewriting the expression would silently test the old predicate.
    if (compiled(clause)) continue;
    for (const [description, rule] of variants(clause.rule, clause.name)) {
      yield { description, ensures: clauses.with(index, { ...clause, rule }) };
    }
  }
}

export interface ContractMutation {
  readonly description: string;
  readonly status: "killed" | "gap" | "equivalent" | "undetermined";
  readonly row?: ContractRow;
  readonly difference?: ContractDiff;
}

export function mutateContract<B extends AnyBehavior>(examples: ExampleSet<B>, options: ContractOptions & { maxMutants?: number } = {}) {
  const limit = options.maxMutants ?? 100;
  if (!Number.isSafeInteger(limit) || limit < 1) throw new SpecificationError("Expected a positive mutant limit");
  const original = checkContract(examples, options);
  if (!original.entailed) throw new SpecificationError("The original contract must entail every example before mutation");
  const mutants: ContractMutation[] = [];
  let omitted = 0;
  for (const { description, ensures } of changes(examples.behavior)) {
    if (mutants.length >= limit) { omitted++; continue; }
    const behavior = { ...examples.behavior, ensures };
    const report = checkContract({ ...examples, behavior }, options);
    const row = report.rows.find(item => item.status !== "entailed" && item.status !== "undetermined");
    if (row) { mutants.push({ description, status: "killed", row }); continue; }
    const difference = diffContracts(examples.behavior, behavior, options);
    const status = difference.status === "equivalent" ? "equivalent" :
      !report.entailed || difference.status === "undetermined" ? "undetermined" : "gap";
    mutants.push({ description, status, difference });
  }
  return { mutants, omitted, complete: omitted === 0 && mutants.length > 0 && mutants.every(item => item.status === "killed" || item.status === "equivalent") };
}
