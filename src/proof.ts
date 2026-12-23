import { EvaluationLimit } from "./exact.js";
import { SpecificationError, taking } from "./errors.js";
import { mutatedMachine, sitesOf } from "./mutate.js";
import { provesNumeric, provesTemporal } from "./interval.js";
import type { AnyBehavior, AnyImplementation } from "./behavior.js";
import { brokenEnsures, performExecutionSync, refuseOlderKinds } from "./behavior.js";
import { isPromiseLike } from "./data.js";
import { brokenProtocol } from "./protocol.js";
import type { ProtocolRule } from "./protocol.js";
import { constantsOf, domainOf } from "./domain.js";
import { feasibilityOf } from "./feasibility.js";
import { feasibilityScope } from "./guard-borders.js";
import { childrenOf, choicesOf, guardsOf, independentParts, localRoots, dependencyName, interpret, modelDependencyIssue, modelPaths, nodeOf, partTemplate, replaceChildren } from "./model.js";
import type { Rule } from "./rule.js";
import { selfTerm, conjuncts, describeRule, holds, isDecimal, isTerm, positionData, positionOf, positionTerm, pathsRead, termPaths, rootsRead, withDeps, measured } from "./rule.js";
import type { Chain, Schema, AnySchema, AnyVariantsSchema, DecimalSchema, ArraySchema, ObjectSchema, ObjectShape, OptionalSchema, RecordSchema, EnumSchema, LiteralSchema } from "./schema.js";
import { isVariantsSchema, schemaAtPath, tagOf, object, literal, array } from "./schema.js";
import type { Step } from "./ways.js";
import { outcomesOf } from "./ways.js";
import { NO_FACTS, withSteps } from "./outcomes.js";
import { taggedFields } from "./single-input.js";

export interface ConstructionProof {
  readonly decision: string;
  readonly status: "verified" | "refuted" | "undetermined";
  readonly reason: string;
  readonly counterexample?: unknown;
}
// A mutant is killed when some input makes the changed model break what the model is held to (the answer's schema, its clauses, its protocol), survives when no
// input does, and is undetermined where the inputs could not all be tried.
export interface MutantProof {
  readonly name: string;
  readonly status: "killed" | "survived" | "undetermined";
  readonly reason: string;
  readonly counterexample?: unknown;
}
export interface ProofReport {
  readonly status: "verified" | "refuted" | "undetermined";
  readonly decisions: readonly ConstructionProof[];
  readonly mutants?: readonly MutantProof[];
  readonly tables?: readonly DecisionTableCoverage[];
}
export interface VerifyOptions {
  readonly candidates?: number;
  readonly ways?: number;
  // Changes written by hand: each says what replaces the places the model named with `mutationSite`.
  readonly mutants?: Readonly<Record<string, Readonly<Record<string, unknown>>>>;
}
// What a proof over the ways of a template holds them to: the answer to a schema, where given, with
// the effects to theirs, and the clauses named.
interface PathChecks {
  readonly answer?: AnySchema;
  readonly clauses: readonly AnyBehavior["ensures"][number][];
  readonly protocol?: readonly ProtocolRule[];
}

// A model whose answer holds independent parts (`independentParts`), each a field the answer
// reaches through plain objects and lists, is proved part by part rather than over every way
// through all of them together: the answer's frame with each part standing as any value of the
// schema at its place (so a part's own schema is all the frame is proved from); each part's ways
// against that schema; and each clause over the ways of the parts it reads only, the rest standing
// as any value of their schemas. Undefined where the model is not split this way or the frame is
// not proved so, which leaves it to be proved over every way together.
function partedProof(
  written: unknown,
  definition: AnyBehavior,
  scope: AnySchema,
  provesPaths: (template: unknown, checks: PathChecks, scope: AnySchema) => boolean,
): boolean | undefined {
  const parts = independentParts(written);
  if (parts === undefined || isVariantsSchema(definition.result)) return undefined;
  const places = new Map<unknown, readonly string[]>();
  const locate = (value: unknown, path: readonly string[]): void => {
    const node = nodeOf(value);
    if (node !== undefined) { if (parts.includes(node)) places.set(node, path); return; }
    if (isTerm(value) || value === null || typeof value !== "object") return;
    if (Array.isArray(value)) value.forEach((child, index) => locate(child, [...path, String(index)]));
    else for (const [key, child] of Object.entries(value)) locate(child, [...path, key]);
  };
  locate(written, []);
  if (places.size !== parts.length) return undefined;
  const schemaOfPlace = (path: readonly string[]): AnySchema | undefined =>
    path[0] === "result" ? schemaAtPath(definition.result, path.slice(1)) : path[0] === "effects" && path.length === 2 ? definition.effects : undefined;
  const names = new Map<unknown, string>();
  let shape = (scope as ObjectSchema<ObjectShape>).shape;
  for (const [index, part] of parts.entries()) {
    const schema = schemaOfPlace(places.get(part)!);
    if (schema === undefined) return undefined;
    let name = `#part${index}`;
    while (Object.hasOwn(shape, name)) name = `#${name}`;
    names.set(part, name);
    shape = { ...shape, [name]: schema };
  }
  const framed = { ...(scope as ObjectSchema<ObjectShape>), shape } as AnySchema;
  // The template with every part but those kept standing as the value of its place in the scope.
  const standing = (value: unknown, kept: ReadonlySet<unknown>): unknown => {
    const node = nodeOf(value);
    if (node !== undefined) return parts.includes(node) && !kept.has(node) ? positionTerm([names.get(node)!], "value") : value;
    if (isTerm(value) || value === null || typeof value !== "object") return value;
    if (Array.isArray(value)) return value.map(child => standing(child, kept));
    return Object.fromEntries(Object.entries(value).map(([key, child]) => [key, standing(child, kept)]));
  };
  const nothing = new Set<unknown>();
  const frame = standing(written, nothing);
  if (choicesOf(frame).length > 0) return undefined;
  const readsOf = (clause: AnyBehavior["ensures"][number]): Set<unknown> | undefined => {
    const rule = substitute(clause.rule, { input: positionTerm([], "value"), value: (frame as { result?: unknown }).result });
    if (!rule) return undefined;
    const read = new Set(pathsRead(rule).map(path => path[0]));
    return new Set(parts.filter(part => read.has(names.get(part))));
  };
  const clauseParts = definition.ensures.map(clause => ({ clause, reads: readsOf(clause) }));
  if (clauseParts.some(item => item.reads === undefined)) return undefined;
  // The frame first: the answer's schema with every part any value of its place, and the clauses that read no part.
  if (!provesPaths(frame, { answer: definition.result, clauses: clauseParts.filter(item => item.reads!.size === 0).map(item => item.clause) }, framed)) return undefined;
  for (const part of parts) {
    if (!provesPaths({ result: partTemplate(part), effects: [] }, { answer: schemaOfPlace(places.get(part)!)!, clauses: [] }, framed)) return false;
  }
  for (const { clause, reads } of clauseParts) {
    if (reads!.size === 0) continue;
    if (!provesPaths(standing(written, reads!), { clauses: [clause] }, framed)) return false;
  }
  return true;
}

export function verify(implementation: AnyImplementation, options: VerifyOptions = {}): ProofReport {
  taking("verify", ["implementation"], "an implementation (what implement returns; of a specification, its implementation)", implementation);
  refuseOlderKinds(implementation);
  const { mutants, ...budgets } = options;
  if (mutants !== undefined && implementation.pipeline) throw new SpecificationError("Mutants are written for one model, not for a composition of stages");
  const checked = proved(implementation, budgets);
  const tables = tableCoverage(implementation, budgets.candidates ?? 4096);
  const report = tables.length ? { ...checked, tables } : checked;
  return mutants === undefined ? report : { ...report, mutants: mutantsOf(implementation, mutants, budgets) };
}

function mutantsOf(implementation: AnyImplementation, declared: NonNullable<VerifyOptions["mutants"]>, budgets: VerifyOptions): readonly MutantProof[] {
  const written = (decision: AnyImplementation["cases"][string]) => decision.kind === "model" ? decision.runs ?? decision.expression : undefined;
  const sites = sitesOf(...Object.values(implementation.cases).map(written));
  for (const [name, replacements] of Object.entries(declared)) {
    const places = Object.keys(replacements);
    if (places.length === 0) throw new SpecificationError(`Mutant ${name} replaces no mutation site`);
    for (const place of places) {
      if (!sites.has(place)) throw new SpecificationError(`Mutant ${name} replaces ${place}, which the model does not declare as a mutation site (it declares: ${[...sites.keys()].join(", ") || "none"})`);
    }
  }
  const original = proved(implementation, budgets);
  return Object.entries(declared).map(([name, replacements]): MutantProof => {
    // One replacement over every case's model at once, so a replacement written as a function is handed each place's context once.
    const templates = Object.values(implementation.cases).map(written);
    const mutated = mutatedMachine({ update: templates }, sites, replacements).update as readonly unknown[];
    // A case is the mutant's when it holds a place the mutant names, even where the replacement is what the place already holds.
    const named = new Set(Object.keys(replacements));
    const changed = new Set(templates.flatMap((template, index) => template !== undefined && [...sitesOf(template).keys()].some(site => named.has(site)) ? [index] : []));
    const cases = Object.fromEntries(Object.entries(implementation.cases).map(([tag, decision], index) =>
      [tag, changed.has(index) ? { ...decision, runs: mutated[index], guards: guardsOf(mutated[index]) } : decision]));
    const report = proved({ ...implementation, cases } as AnyImplementation, budgets);
    // Only the cases the mutant changed say anything of it: another case that is refuted or undetermined in the model itself would otherwise decide for it.
    const at = [...changed];
    if (at.some(index => original.decisions[index]?.status === "refuted")) return { name, status: "undetermined", reason: "The model itself is refuted where the mutant changes it, so the change cannot be told from it" };
    const mine = at.map(index => report.decisions[index]!);
    const refuted = mine.find(item => item.status === "refuted");
    if (refuted !== undefined) return { name, status: "killed", reason: refuted.reason, ...refuted.counterexample === undefined ? {} : { counterexample: refuted.counterexample } };
    if (mine.length > 0 && mine.every(item => item.status === "verified")) return { name, status: "survived", reason: "Every input keeps what the model is held to" };
    return { name, status: "undetermined", reason: mine.find(item => item.status === "undetermined")?.reason ?? "Not every input was tried" };
  });
}

function proved(implementation: AnyImplementation, options: { readonly candidates?: number; readonly ways?: number } = {}): ProofReport {
  const candidates = options.candidates ?? 4096, ways = options.ways ?? 10000;
  for (const limit of [candidates, ways]) if (!Number.isSafeInteger(limit) || limit < 1) throw new Error("Proof budgets must be positive safe integers");
  if (implementation.pipeline) {
    const [first, second] = implementation.pipeline;
    const boundary = pipelineBoundary(first, second, candidates);
    return summarize([...implementation.pipeline.flatMap(stage => proved(stage, options).decisions), boundary]);
  }
  if (implementation.external) return summarize([{ decision: implementation.behavior.name, status: "undetermined", reason: "External implementation has no inspectable body" }]);
  const definition = implementation.behavior;
  const decisions: ConstructionProof[] = [];
  for (const [tag, decision] of Object.entries(implementation.cases)) {
    if (decision.kind === "callback") { decisions.push(ranOnEveryInput(implementation, tag, decision, candidates)); continue; }
    if (decision.kind !== "model" || decision.expression === undefined) {
      decisions.push({ decision: decision.kind === "todo" ? tag : decision.id, status: "undetermined", reason: "Use model() to make all constructions and decisions inspectable" });
      continue;
    }
    const base = { decision: decision.id };
    const written = decision.runs ?? decision.expression;
    const dependencyIssue = modelDependencyIssue(written, definition, [tag]);
    if (dependencyIssue) { decisions.push({ ...base, status: "undetermined", reason: dependencyIssue }); continue; }
    const calls = containsCalls(written);
    // A root model compiles its guards with the root runtime's equality. The
    // stored closure belongs to the original expression, never to a mutant.
    const compiled = (decision as { run?: (input: unknown) => unknown }).run;
    const sensitive = compiled !== undefined && decision.guards.some(guard => mayCompareSignedZero(guard.condition));
    if (sensitive && written !== decision.expression) {
      decisions.push({ ...base, status: "undetermined", reason: "A changed root guard may distinguish signed zero" });
      continue;
    }
    const domain = domainOf(object({ input: definition.input, deps: object(Object.fromEntries(Object.entries(definition.dependencies).filter(([, dependency]) => dependency.takes === "nothing").map(([name, dependency]) => [name, dependency.output]))) }), candidates, constantsOf(decision.guards.map(guard => guard.condition)), { signedZero: sensitive || !!definition.protocol?.length || definition.ensures.some(clause => !!clause.holds) });
    let failed: ConstructionProof | undefined;
    for (const candidate of calls ? [] : domain.values) {
      const { input, deps } = candidate as { input: unknown; deps: unknown };
      if (tagOf(definition.input, input) !== tag) continue;
      try {
        const scope = withDeps(input, Object.keys(definition.dependencies).length ? deps : undefined);
        const execution = (compiled && written === decision.expression ? compiled(scope) : interpret(written, scope)) as { result: unknown; effects: readonly unknown[] };
        const result = definition.result.parse(execution.result);
        if (!result.success) throw new Error(result.issues.map(issue => `${issue.path}: ${issue.message}`).join("; "));
        const effects = execution.effects ?? [];
        if (!Array.isArray(effects)) throw new Error("Effects must be an array");
        for (const effect of effects) {
          const parsed = definition.effects.parse(effect);
          if (!parsed.success) throw new Error(parsed.issues[0]!.message);
        }
        const broken = brokenEnsures(definition, input, result.value);
        if (broken) throw new Error(`Ensures ${broken.name} does not hold`);
        const calls = effects.map(effect => tagOf(definition.effects, effect) ?? "");
        const unkept = definition.protocol?.find(rule => !rule.kept(calls, { input, value: result.value }));
        if (unkept) throw new Error(`Protocol ${unkept.name} does not hold`);
      } catch (error) {
        failed = { ...base, status: error instanceof EvaluationLimit ? "undetermined" : "refuted", reason: error instanceof Error ? error.message : String(error), ...(error instanceof EvaluationLimit ? {} : { counterexample: Object.keys(definition.dependencies).length ? { input, deps } : input }) };
        break;
      }
    }
    if (failed) { decisions.push(failed); continue; }
    if (!calls && domain.exhaustive) { decisions.push({ ...base, status: "verified", reason: "Every valid input was checked, including intermediate constructions" }); continue; }
    if (sensitive) {
      decisions.push({ ...base, status: "undetermined", reason: "The symbolic search does not distinguish signed zero in root guards" });
      continue;
    }
    const scope = feasibilityScope(definition, tag);
    const budget = { remaining: ways };
    // Whether every way through `template` constructs what `checks` asks of it: the answer and the
    // effects with their schemas, and the clauses named.
    const provesPaths = (template: unknown, checks: PathChecks, pathScope: AnySchema): boolean => {
      for (const path of modelPaths(template)) {
        if (--budget.remaining < 0) return false;
        if (feasibilityOf({ steps: availableSteps(path.steps, pathScope) }, pathScope, undefined, candidates).kind === "infeasible") continue;
        const prepared = prepareExpression(path.value, definition, tag, pathScope, path.steps, candidates, budget);
        if (!prepared) return false;
        const execution = prepared.value as { result?: unknown; effects?: unknown };
        const answered = execution.effects === undefined && definition.effects.variantTags.length === 0 ? [] : execution.effects;
        const prove = (schema: AnySchema, value: unknown): boolean => provesValue(schema, value, prepared.scope, path.steps, candidates);
        if (checks.answer !== undefined && (!intermediates(prepared.value, prove) || !prove(checks.answer, execution.result) || !Array.isArray(answered) || !answered.every(effect => prove(definition.effects, effect)))) return false;
        for (const clause of checks.clauses) {
          const resultTag = isVariantsSchema(definition.result) ? tagOf(definition.result, execution.result) : undefined;
          if (clause.cases && resultTag !== undefined && !clause.cases.includes(resultTag)) continue;
          const rule = substitute(clause.rule, { input: positionTerm([], "value"), value: execution.result });
          if (!rule || (clause.holds && mayCompareSignedZero(rule)) || !provesRule(rule, prepared.scope, path.steps, candidates)) return false;
        }
        if (checks.protocol !== undefined && checks.protocol.length > 0) {
          // A call whose kind cannot be read off the path is one the protocol cannot be proved of.
          const invoked = Array.isArray(answered) ? answered.map(effect => tagOf(definition.effects, effect)) : undefined;
          if (invoked === undefined || invoked.some(call => call === undefined)) return false;
          const calls = invoked as string[];
          if (brokenProtocol(checks.protocol.filter(rule => rule.kind !== "only"), calls) !== undefined) return false;
          for (const rule of checks.protocol) {
            if (rule.kind !== "only" || !calls.includes(rule.effect)) continue;
            if (mayCompareSignedZero(rule.rule)) return false;
            const condition = substitute(rule.rule, { input: positionTerm([], "value"), value: execution.result });
            if (!condition || !provesRule(condition, prepared.scope, path.steps, candidates)) return false;
          }
        }
      }
      return true;
    };
    const remaining = budget.remaining;
    // A protocol reads the effects of a whole way, which a part of the answer does not hold.
    const factored = definition.protocol?.length ? undefined : partedProof(written, definition, scope, provesPaths);
    // The paths a factored proof that fell back spent are not the full proof's to lose, nor are those it ran out of: the full proof may fit within them.
    const exhausted = factored === false && budget.remaining < 0;
    if (factored === undefined || exhausted) budget.remaining = remaining;
    const proven = (exhausted ? undefined : factored) ?? provesPaths(written, { answer: definition.result, clauses: definition.ensures, protocol: definition.protocol ?? [] }, scope);
    decisions.push({ ...base, status: proven ? "verified" : "undetermined", reason: proven ? "Every construction and postcondition follows from the input, path conditions, and dependency contracts" : budget.remaining < 0 ? `Proof exceeds ${ways} paths` : "Universal construction safety could not be proved from the available contracts and conditions" });
  }
  return summarize(decisions);
}
// A function has no expression to prove over, so it is run: on every input its case takes where they can all be listed, which is a proof by exhaustion, and otherwise
// only on those listed, which can refute but never verify. What it is held to is what `perform` holds it to (the answer's schema, the clauses, the protocol), by `perform` itself.
function ranOnEveryInput(implementation: AnyImplementation, tag: string, decision: Extract<AnyImplementation["cases"][string], { readonly kind: "callback" }>, candidates: number): ConstructionProof {
  const definition = implementation.behavior;
  const base = { decision: decision.id };
  const called = Object.entries(definition.dependencies).filter(([, dependency]) => dependency.takes !== "nothing").map(([name]) => name);
  if (called.length > 0) return { ...base, status: "undetermined", reason: `A function is run on values only, and ${called.join(", ")} must be called: use model() to make the decision inspectable` };
  const valued = Object.keys(definition.dependencies).length > 0;
  const domain = domainOf(object({ input: definition.input, deps: object(Object.fromEntries(Object.entries(definition.dependencies).map(([name, dependency]) => [name, dependency.output]))) }), candidates, [], { signedZero: true });
  // The answer a promise stands for cannot be told by running it, and a rejection left alone would end the process as unhandled.
  let promised = false;
  const watched = { ...implementation, cases: { ...implementation.cases, [tag]: { ...decision, run: (input: never, deps: never) => {
    const answer = decision.run(input, deps);
    if (isPromiseLike(answer)) { promised = true; Promise.resolve(answer).catch(() => undefined); }
    return answer;
  } } } } as AnyImplementation;
  const undecided = { ...base, status: "undetermined" as const, reason: "A function that answers a promise cannot be run to its answer here: use perform, which awaits it" };
  for (const candidate of domain.values) {
    const { input, deps } = candidate as { input: unknown; deps: unknown };
    if (tagOf(definition.input, input) !== tag) continue;
    try {
      performExecutionSync(watched, input as never, (valued ? deps : undefined) as never);
    } catch (error) {
      if (promised) return undecided;
      return { ...base, status: "refuted", reason: error instanceof Error ? error.message : String(error), counterexample: valued ? { input, deps } : input };
    }
    if (promised) return undecided;
  }
  return domain.exhaustive
    ? { ...base, status: "verified", reason: "Every valid input was run" }
    : { ...base, status: "undetermined", reason: `The inputs of ${definition.name} cannot all be listed within ${candidates} candidates, and a function has nothing to prove the rest from` };
}
function containsCalls(value: unknown): boolean {
  return nodeOf(value)?.kind === "call" || childrenOf(value).some(containsCalls);
}
function prepareExpression(template: unknown, definition: AnyBehavior, tag: string, originalScope: AnySchema, steps: readonly Step[], limit: number, budget: { remaining: number }): { value: unknown; scope: AnySchema } | undefined {
  let scope = originalScope as ObjectSchema<ObjectShape>;
  let index = 0;
  let valid = true;
  const conditional: { root: string; cases: readonly string[]; rule: Rule; output: AnyVariantsSchema }[] = [];
  const usable = () => availableSteps(steps, scope);
  const prove = (schema: AnySchema, value: unknown) => intermediates(value, (inner, child) => provesValue(inner, child, scope, usable(), limit)) && provesValue(schema, value, scope, usable(), limit);
  function fresh(schema: AnySchema): ReturnType<typeof positionTerm> {
    let name: string;
    do { name = `#call${index++}`; } while (Object.hasOwn(scope.shape, name));
    scope = { ...scope, shape: { ...scope.shape, [name]: schema } };
    return positionTerm([name], "value");
  }
  function activate(): void {
    for (const item of conditional) {
      const selected = selectedTag(item.output, [item.root], usable());
      if (selected !== undefined && item.cases.includes(selected) && !scope.invariants.includes(item.rule)) scope = { ...scope, invariants: [...scope.invariants, item.rule] };
    }
  }
  function lower(value: unknown): unknown {
    if (!valid) return undefined;
    const position = isTerm(value) ? positionData(value) : undefined;
    if (position?.path.length === 0 && position.measure === "value") {
      return taggedFields(definition.input.discriminant, tag, Object.fromEntries(Object.keys(definition.input.variants[tag]!.shape).map(key => [key, positionTerm([key], "value")])));
    }
    const original = nodeOf(value);
    if (original?.kind === "bind") {
      const bound = lower(original.value);
      if (!prove(original.schema, bound)) { valid = false; return undefined; }
      const source = isTerm(bound) ? positionData(bound) : undefined;
      const aliases = Object.fromEntries(Object.keys(scope.shape).map(key => [key, positionTerm([key], "value")]));
      if (source?.path.length === 1) aliases[source.path[0]!] = positionTerm([original.name], "value");
      const assumptions = source?.path.length === 1 ? scope.invariants.filter(rule => rootsRead(rule).has(source.path[0])).flatMap(rule => { const copy = substitute(rule, aliases); return copy ? [copy] : []; }) : [];
      scope = { ...scope, shape: { ...scope.shape, [original.name]: selectedCase(original.schema, [original.name], steps) }, invariants: [...scope.invariants, ...assumptions] };
      if (source?.path.length === 1) for (const item of [...conditional]) {
        if (item.root !== source.path[0]) continue;
        const rule = substitute(item.rule, aliases);
        if (rule) conditional.push({ ...item, root: original.name, rule });
      }
      activate();
      return lower(original.body);
    }
    if (original?.kind === "map" || original?.kind === "fold") {
      const values = lower(original.values);
      if (!prove(array(original.element), values)) { valid = false; return undefined; }
      if (original.kind === "fold" && !prove(original.output, lower(original.initial))) { valid = false; return undefined; }
      const bodyScope = { ...scope, shape: { ...scope.shape, [original.name]: original.element, ...(original.kind === "fold" ? { [original.accumulator]: original.output } : {}) } };
      for (const path of modelPaths(original.body)) {
        if (--budget.remaining < 0) { valid = false; return undefined; }
        const bodySteps = [...usable(), ...path.steps];
        if (feasibilityOf({ steps: availableSteps(bodySteps, bodyScope) }, bodyScope, undefined, limit).kind === "infeasible") continue;
        const prepared = prepareExpression(path.value, definition, tag, bodyScope, bodySteps, limit, budget);
        if (!prepared || !intermediates(prepared.value, (schema, child) => provesValue(schema, child, prepared.scope, bodySteps, limit)) || !provesValue(original.output, prepared.value, prepared.scope, bodySteps, limit)) { valid = false; return undefined; }
      }
      return fresh(original.kind === "map" ? array(original.output) : original.output);
    }
    const children = childrenOf(value);
    const lowered = children.length ? replaceChildren(value, children.map(lower)) : value;
    const node = nodeOf(lowered);
    if (node?.kind !== "call") return lowered;
    const name = dependencyName(node.dependency);
    const declared = Object.hasOwn(definition.dependencies, name) ? definition.dependencies[name] : undefined;
    if (declared?.takes !== "input" || !prove(declared.input, node.input)) {
      valid = false;
      return undefined;
    }
    const result = fresh(declared.output);
    const resultName = positionData(result)!.path[0]!;
    for (const clause of declared.injected?.behavior.ensures ?? []) {
      const rule = substitute(clause.rule, { input: node.input, value: result });
      if (!rule) continue;
      if (clause.cases === undefined) scope = { ...scope, invariants: [...scope.invariants, rule] };
      else if (isVariantsSchema(declared.output)) conditional.push({ root: resultName, cases: clause.cases, rule, output: declared.output });
    }
    return result;
  }
  const value = lower(template);
  return valid ? { value, scope } : undefined;
}
function availableSteps(steps: readonly Step[], scope: AnySchema): readonly Step[] {
  return steps.filter(step => localRoots(step.distinction).every(name => schemaAtPath(scope, [name]) !== undefined));
}
function selectedCase(schema: AnySchema, path: readonly string[], steps: readonly Step[]): AnySchema {
  if (!isVariantsSchema(schema)) return schema;
  const selected = selectedTag(schema, path, steps);
  return selected === undefined ? schema : taggedCase(schema, selected);
}
export function selectedTag(schema: AnyVariantsSchema, path: readonly string[], steps: readonly Step[]): string | undefined {
  let candidates = schema.variantTags as readonly string[];
  for (const step of steps) {
    const rule = step.distinction;
    if (rule.kind !== "compare" || rule.operator !== "==" && rule.operator !== "!=") continue;
    for (const [left, right] of [[rule.left, rule.right], [rule.right, rule.left]]) {
      const position = isTerm(left) ? positionData(left) : undefined;
      if (position?.measure !== "value" || position.path.length !== path.length + 1 || !path.every((key, index) => key === position.path[index]) || position.path.at(-1) !== schema.discriminant || typeof right !== "string") continue;
      const equal = (rule.operator === "==") === (step.outcome === true);
      candidates = candidates.filter(tag => (tag === right) === equal);
    }
  }
  return candidates.length === 1 ? candidates[0] : undefined;
}

function pipelineBoundary(first: AnyImplementation, second: AnyImplementation, limit: number): ConstructionProof {
  const source = first.behavior.result;
  const target = second.behavior.input;
  const departed = (first.behavior as { readonly departed?: readonly string[] }).departed ?? [];
  const verified = isVariantsSchema(source) && source.variantTags.every(tag => {
    if (departed.includes(tag) || !Object.hasOwn(target.variants, tag)) return true;
    const from = taggedCase(source, tag);
    const to = taggedCase(target, tag);
    if (includesSchema(to, from, limit)) return true;
    const domain = domainOf(from, limit);
    return domain.exhaustive && domain.values.every(value => target.parse(value).success);
  });
  return {
    decision: `${first.behavior.name} → ${second.behavior.name}`,
    status: verified ? "verified" : "undetermined",
    reason: verified ? "Every forwarded result satisfies the next stage's input" : "The next stage's input is not proved for every forwarded result",
  };
}
// A schema with one more rule on its value, whichever runtime built it: the method-based one refines, the root's has no such method and is wrapped.
function withRule(schema: Schema<unknown>, build: (value: never) => Rule): Schema<unknown> {
  const refine = (schema as Partial<Chain<unknown>>).refine;
  if (typeof refine === "function") return (refine as (this: unknown, ...args: unknown[]) => Schema<unknown>).call(schema, build);
  const added = build(selfTerm<never>() as never);
  return {
    ...schema,
    invariants: [...schema.invariants, added],
    parse: (value: unknown, path?: string) => {
      const result = schema.parse(value, path);
      return !result.success || holds(added, result.value) ? result : { success: false, issues: [{ path: path ?? "$", message: `Invariant violated: ${describeRule(added, path ?? "$")}` }] };
    },
  } as Schema<unknown>;
}
export function taggedCase(sum: AnyVariantsSchema, tag: string): ObjectSchema<ObjectShape> {
  const variant = sum.variants[tag] as ObjectSchema<ObjectShape>;
  const own = Object.hasOwn(variant.shape, sum.discriminant) ? variant.shape[sum.discriminant] : undefined;
  // The sum always carries its tag, so a discriminant a case declares as optional is read as present.
  const declared = own?.kind === "optional" ? presentSchema(own as OptionalSchema<unknown>) : own;
  const discriminant = declared ? withRule(declared, value => ({ kind: "compare", left: value, operator: "==", right: tag }) as Rule) : literal(tag);
  const schema = object({ ...variant.shape, [sum.discriminant]: discriminant });
  const invariants = [...variant.invariants, ...sum.invariants];
  try {
    return invariants.reduce((current, rule) => current.refine(() => rule), schema);
  } catch {
    // An invariant reading a field only another case declares was checked against the whole sum; declaring it again on this case would refuse the read.
    return { ...schema, invariants } as ObjectSchema<ObjectShape>;
  }
}
function summarize(decisions: readonly ConstructionProof[]): ProofReport {
  return { status: decisions.some(item => item.status === "refuted") ? "refuted" : decisions.every(item => item.status === "verified") ? "verified" : "undetermined", decisions };
}
function intermediates(value: unknown, prove: (schema: AnySchema, value: unknown) => boolean): boolean {
  const node = nodeOf(value);
  return (node?.kind !== "construct" || prove(node.schema, node.value)) && childrenOf(value).every(child => intermediates(child, prove));
}
// The scope with each sum field the steps settle to one case read as that case,
// so a field of the case is reached under a choice on its discriminant.
function narrowedBy(scope: AnySchema, steps: readonly Step[], path: readonly string[] = []): AnySchema {
  if (scope.kind !== "object") return scope;
  const { shape } = scope as ObjectSchema<ObjectShape>;
  let changed = false;
  const narrowed = Object.fromEntries(Object.entries(shape).map(([key, field]) => {
    const at = [...path, key];
    const selected = isVariantsSchema(field) ? selectedTag(field, at, steps) : undefined;
    const next = selected !== undefined ? narrowedBy(taggedCase(field as AnyVariantsSchema, selected), steps, at) : narrowedBy(field, steps, at);
    if (next !== field) changed = true;
    return [key, next];
  }));
  if (!changed) return scope;
  // The invariants were checked against the whole sum; declaring them again on the narrowed shape would refuse a read the case leaves out.
  return { ...scope, shape: narrowed } as AnySchema;
}
function provesValue(schema: AnySchema, original: unknown, unnarrowed: AnySchema, steps: readonly Step[], limit: number): boolean {
  const scope = narrowedBy(unnarrowed, steps);
  const node = nodeOf(original);
  const value = node?.kind === "construct" ? node.value : original;
  if (!containsSymbolic(value)) return schema.parse(value).success;
  if (provesNumeric(schema, original, scope, steps) || provesTemporal(schema, original, scope, steps)) return true;
  if (node?.kind === "operation" || node?.kind === "temporal") return false;
  if (schema.kind === "optional") return provesValue(presentSchema(schema as OptionalSchema<unknown>), value, scope, steps, limit);
  let held: ReadonlySet<string> = new Set();
  let invariants = schema.invariants;
  if (isTerm(value)) {
    const position = positionData(value);
    if (!position || mayBeAbsent(scope, position.path)) return false;
    const read = schemaAtPath(scope, position.path);
    // A sum the steps settled reads as its case; the target is held to that case.
    const settled = read !== undefined && isVariantsSchema(schema) && read.kind === "object" ? settledTag(schema, read) : undefined;
    const target = settled === undefined ? schema : taggedCase(schema as AnyVariantsSchema, settled);
    const source = read;
    if (!source || position.measure !== "value" || !sameShape(target, source, limit)) return false;
    invariants = target.invariants;
    // An invariant the source declares as well holds of the value read from it.
    held = new Set(source.invariants.map(identityOf));
  } else if (schema.kind === "object") {
    if (value === null || typeof value !== "object" || Array.isArray(value)) return false;
    const shape = (schema as ObjectSchema<ObjectShape>).shape;
    if (Object.keys(value).some(key => !Object.hasOwn(shape, key))) return false;
    if (!Object.entries(shape).every(([key, field]) => provesValue(field, (value as Record<string, unknown>)[key], scope, steps, limit))) return false;
  } else if (isVariantsSchema(schema)) {
    const tag = tagOf(schema, value);
    if (tag === undefined) return false;
    const { [schema.discriminant]: _, ...fields } = value as Record<string, unknown>;
    const shape = schema.variants[tag]!;
    if (!provesValue(shape, Object.hasOwn(shape.shape, schema.discriminant) ? value : fields, scope, steps, limit)) return false;
  } else if (schema.kind === "array") {
    if (!Array.isArray(value) || !value.every(item => provesValue((schema as ArraySchema<unknown>).element, item, scope, steps, limit))) return false;
  } else {
    if (containsSymbolic(value)) return false;
    return schema.parse(value).success;
  }
  return invariants.every(invariant => {
    if (held.has(identityOf(invariant))) return true;
    const rule = substitute(invariant, value);
    return rule !== undefined && provesRule(rule, scope, steps, limit);
  });
}
// The rendered text alone cannot tell the key "a.b" from the path a.b, so the paths read are part of the identity.
export function identityOf(rule: Rule): string {
  return `${describeRule(rule, "$")} ${JSON.stringify(pathsWithin(rule))} ${constantsWithin(rule).join(",")}`;
}
// The constants a rule compares with, each with the type that carries it: 1n and a rational one render alike but accept different values.
function constantsWithin(rule: Rule): readonly string[] {
  switch (rule.kind) {
    case "compare": return [rule.left, rule.right].filter(operand => !isTerm(operand)).map(value => `${typeof value}:${(value as { constructor?: { name?: string } } | null)?.constructor?.name ?? ""}:${String(value)}`);
    case "relation": return isTerm(rule.other) ? [] : [structuralOf(rule.other)];
    case "all":
    case "any": return constantsWithin(rule.each);
    case "and":
    case "or": return rule.rules.flatMap(constantsWithin);
    case "not": return constantsWithin(rule.rule);
  }
}
// A written value as it is told apart: a property holding undefined is not a
// property left out, and a bigint, a decimal and a rational are each their own.
function structuralOf(value: unknown): string {
  if (value === undefined) return "undefined";
  if (typeof value === "bigint") return `${value}n`;
  if (typeof value === "string") return JSON.stringify(value);
  if (value === null || typeof value !== "object") return `${typeof value}:${String(value)}`;
  if (isDecimal(value)) return `decimal:${value.toString()}`;
  if (Array.isArray(value)) return `[${value.map(structuralOf).join(",")}]`;
  const named = (value as { constructor?: { name?: string } }).constructor?.name;
  const fields = `{${Object.keys(value).sort().map(key => `${JSON.stringify(key)}:${structuralOf((value as Record<string, unknown>)[key])}`).join(",")}}`;
  // A named object reads as its constructor and text, and its own fields too,
  // so two that render alike but hold other fields are told apart.
  if (named !== undefined && named !== "Object") return `${named}:${String(value)}${fields}`;
  return fields;
}
// Every path the rule reads, those under a quantifier's element too, which pathsRead leaves out.
function pathsWithin(rule: Rule): readonly (readonly string[])[] {
  switch (rule.kind) {
    case "compare":
    case "relation": return termPaths(rule);
    case "all":
    case "any": return [positionOf(rule.of).path, ...pathsWithin(rule.each)];
    case "and":
    case "or": return rule.rules.flatMap(pathsWithin);
    case "not": return pathsWithin(rule.rule);
  }
}
function includesSchema(target: AnySchema, source: AnySchema, limit: number): boolean {
  if (source.kind === "optional") {
    if (source.parse(undefined).success && !target.parse(undefined).success) return false;
    return includesSchema(target, presentSchema(source as OptionalSchema<unknown>), limit);
  }
  if (target.kind === "optional") return includesSchema(presentSchema(target as OptionalSchema<unknown>), source, limit);
  if (source.kind === "literal" || source.kind === "enum") {
    const domain = domainOf(source, limit);
    if (domain.exhaustive) return domain.values.every(value => target.parse(value).success);
  }
  return provesValue(target, positionTerm(["value"], "value"), object({ value: source }), [], limit);
}
function settledTag(sum: AnyVariantsSchema, read: AnySchema): string | undefined {
  const discriminant = (read as ObjectSchema<ObjectShape>).shape[sum.discriminant];
  return sum.variantTags.find(tag => discriminant?.parse(tag).success && Object.hasOwn(sum.variants, tag) &&
    sum.variantTags.filter(other => discriminant.parse(other).success).length === 1);
}
function presentSchema(schema: OptionalSchema<unknown>): AnySchema {
  return schema.invariants.reduce((present, rule) => (present as Chain<unknown>).refine(() => rule), schema.schema);
}
function sameShape(target: AnySchema, source: AnySchema, limit: number): boolean {
  if (target === source) return true;
  if (target.kind !== source.kind) return false;
  if (target.kind === "array") return includesSchema((target as ArraySchema<unknown>).element, (source as ArraySchema<unknown>).element, limit);
  if (target.kind === "record") return includesSchema((target as RecordSchema<unknown>).value, (source as RecordSchema<unknown>).value, limit);
  if (target.kind === "object") {
    const to = (target as ObjectSchema<ObjectShape>).shape;
    const from = (source as ObjectSchema<ObjectShape>).shape;
    return Object.keys(from).every(key => Object.hasOwn(to, key)) && Object.entries(to).every(([key, field]) =>
      Object.hasOwn(from, key) ? includesSchema(field, from[key]!, limit) : field.parse(undefined).success);
  }
  if (isVariantsSchema(target) && isVariantsSchema(source)) return target.discriminant === source.discriminant && source.variantTags.every(tag =>
    Object.hasOwn(target.variants, tag) && includesSchema(target.variants[tag]!, source.variants[tag]!, limit));
  if (target.kind === "literal") return (target as LiteralSchema<any>).value === (source as LiteralSchema<any>).value;
  if (target.kind === "enum") return (source as EnumSchema<string>).values.every(value => (target as EnumSchema<string>).values.includes(value));
  if (target.kind === "decimal") {
    const [from, into] = [(source as DecimalSchema).scale, (target as DecimalSchema).scale];
    return into === undefined || (from !== undefined && from <= into);
  }
  if (["string", "number", "integer", "boolean", "instant", "date", "time", "datetime", "jsDate", "rawString", "int64", "rational"].includes(target.kind)) return true;
  return false;
}
function mayBeAbsent(schema: AnySchema, path: readonly string[]): boolean {
  if (schema.kind === "optional") return true;
  if (path.length === 0) return false;
  if (schema.kind !== "object") return true;
  const child = (schema as ObjectSchema<ObjectShape>).shape[path[0]!];
  return !child || mayBeAbsent(child, path.slice(1));
}
function containsSymbolic(value: unknown): boolean {
  return isTerm(value) || nodeOf(value) !== undefined || childrenOf(value).some(containsSymbolic);
}
// The symbolic ordering identifies the two signs of zero. A root equality
// with zero or another term needs concrete checking instead.
function mayCompareSignedZero(rule: Rule): boolean {
  switch (rule.kind) {
    case "compare": {
      if (rule.operator !== "==" && rule.operator !== "!=") return false;
      if (rule.left === 0 || rule.right === 0) return true;
      if (!isTerm(rule.left) || !isTerm(rule.right)) return false;
      const a = positionData(rule.left), b = positionData(rule.right);
      return !a || !b || a.measure !== b.measure || a.path.length !== b.path.length || a.path.some((key, i) => key !== b.path[i]);
    }
    case "and": case "or": return rule.rules.some(mayCompareSignedZero);
    case "not": return mayCompareSignedZero(rule.rule);
    case "all": case "any": return mayCompareSignedZero(rule.each);
    default: return false;
  }
}
function provesRule(rule: Rule, scope: AnySchema, steps: readonly Step[], limit: number): boolean {
  if (termPaths(rule).length === 0) return holds(rule, {});
  const facts = scopeFacts(scope);
  const known = withSteps(NO_FACTS, steps);
  if (known === undefined) return true;
  let remaining = limit;
  for (const outcome of outcomesOf(rule, known, true)) {
    if (--remaining < 0) return false;
    if (!outcome.result && feasibilityOf({ steps: [...facts, ...steps, ...outcome.steps] }, scope, undefined, limit).kind !== "infeasible") return false;
  }
  return true;
}
function scopeFacts(scope: AnySchema): Step[] {
  const facts: Step[] = [];
  const add = (rule: Rule, outcome = true): void => {
    if (rule.kind === "not") add(rule.rule, !outcome);
    else if (rule.kind === "and" && outcome || rule.kind === "or" && !outcome) rule.rules.forEach(part => add(part, outcome));
    else if (rule.kind === "compare" || rule.kind === "all" || rule.kind === "any") facts.push({ distinction: rule, outcome });
  };
  const visit = (schema: AnySchema, path: readonly string[], ancestors: ReadonlySet<AnySchema>): void => {
    if (ancestors.has(schema)) return;
    for (const invariant of schema.invariants.flatMap(conjuncts)) {
      const rule = substitute(invariant, positionTerm(path, "value"));
      if (rule) add(rule);
    }
    if (schema.kind === "object") {
      const parents = new Set([...ancestors, schema]);
      for (const [key, child] of Object.entries((schema as ObjectSchema<ObjectShape>).shape)) {
        if (child.kind !== "optional") visit(child, [...path, key], parents);
      }
    }
  };
  visit(scope, [], new Set());
  return facts;
}
function substitute(rule: Rule, template: unknown, bound: ReadonlySet<string> = new Set()): Rule | undefined {
  const missing = Symbol();
  function operand(value: unknown): unknown {
    if (!isTerm(value)) return value;
    const position = positionData(value);
    if (!position) return missing;
    if (position.path.length && bound.has(position.path[0]!)) return value;
    let resolved = template;
    for (let index = 0; index < position.path.length; index++) {
      if (isTerm(resolved)) {
        const source = positionData(resolved);
        return source && source.measure === "value" ? positionTerm([...source.path, ...position.path.slice(index)], position.measure) : missing;
      }
      const node = nodeOf(resolved);
      if (node?.kind === "construct") resolved = node.value;
      if (resolved === null || typeof resolved !== "object") return missing;
      resolved = (resolved as Record<string, unknown>)[position.path[index]!];
    }
    // A length, or a transformed value, is read off what the template holds, never taken for it.
    if (position.measure !== "value") {
      if (isTerm(resolved)) {
        const source = positionData(resolved);
        return source && source.measure === "value" ? positionTerm(source.path, position.measure) : missing;
      }
      return resolved !== undefined && resolved !== null && !containsSymbolic(resolved) ? measured(resolved, position.measure) : missing;
    }
    return nodeOf(resolved) ? missing : resolved;
  }
  if (rule.kind === "compare") {
    const left = operand(rule.left), right = operand(rule.right);
    return left === missing || right === missing || left === undefined || right === undefined ? undefined : { ...rule, left, right };
  }
  if (rule.kind === "all" || rule.kind === "any") {
    const of = operand(rule.of);
    if (!isTerm(of)) return undefined;
    const each = substitute(rule.each, template, new Set([...bound, rule.element]));
    return each ? { ...rule, of: of as typeof rule.of, each } : undefined;
  }
  if (rule.kind === "not") { const part = substitute(rule.rule, template, bound); return part ? { ...rule, rule: part } : undefined; }
  if (rule.kind === "and" || rule.kind === "or") {
    const parts = rule.rules.map(part => substitute(part, template, bound));
    return parts.every((part): part is Rule => part !== undefined) ? { ...rule, rules: parts } : undefined;
  }
  return undefined;
}

export interface DecisionTableCoverage {
  readonly variant: string;
  readonly rows: readonly {
    readonly row: number | "otherwise";
    readonly status: "reached" | "unreachable" | "undetermined";
    readonly input?: unknown;
  }[];
}

// Only a table returning the entire result is entered on every input of its
// case. Nested tables would need reachability data for the enclosing paths.
function tableCoverage(implementation: AnyImplementation, limit: number): DecisionTableCoverage[] {
  const definition = implementation.behavior;
  if (Object.keys(definition.dependencies).length || implementation.pipeline) return [];
  const tables: DecisionTableCoverage[] = [];
  for (const [variant, body] of Object.entries(implementation.cases)) {
    if (body.kind !== "model") continue;
    const first = nodeOf((body.runs as { result?: unknown } | undefined)?.result);
    if (first?.kind !== "choose" || !first.tableRows) continue;
    const conditions: Rule[] = [];
    let next = first as ReturnType<typeof nodeOf>;
    while (conditions.length < first.tableRows && next?.kind === "choose") {
      conditions.push(next.condition);
      next = nodeOf(next.no);
    }
    if (conditions.length !== first.tableRows) continue;
    const domain = domainOf(definition.input, limit, constantsOf(conditions), { signedZero: true });
    const witnesses = new Map<number, unknown>();
    for (const input of domain.values) {
      if (tagOf(definition.input, input) !== variant) continue;
      const selected = conditions.findIndex(rule => holds(rule, input));
      if (!witnesses.has(selected)) witnesses.set(selected, input);
    }
    tables.push({ variant, rows: [...conditions.keys(), -1].map(index => ({
      row: index < 0 ? "otherwise" : index + 1,
      status: witnesses.has(index) ? "reached" : domain.exhaustive ? "unreachable" : "undetermined",
      ...(witnesses.has(index) ? { input: witnesses.get(index) } : {}),
    })) });
  }
  return tables;
}
