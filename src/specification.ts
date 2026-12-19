import { placeholderForOf, placeholderOf } from "./placeholders.js";
import { answersOf, callsIn, childrenOf, fieldsTurnedOn, isIteration, iterationsOf, nodeOf, localRoots, localsOf, writtenArgument } from "./model.js";
import { rangeOf } from "./interval.js";
import { fractionOf } from "./exact.js";
import type { Rational } from "./exact.js";
import { selectedTag, taggedCase, verify } from "./proof.js";
import type { ProofReport } from "./proof.js";
import { constantsOf, domainOf } from "./domain.js";
import { pairCoverage, PAIR_LIMIT } from "./pairs.js";
import type { PairMeasure } from "./pairs.js";
import { deepEqual } from "./equal.js";
import type {
  AnyBehavior,
  AnyImplementation,
  BehaviorEffect,
  BehaviorInput,
  BehaviorResult,
  CaseOnly,
  Answered,
  Effectless,
  Execution,
  Implementation,
  Todo,
} from "./behavior.js";
import type { ArmTaken, ComparisonReached, ModelBody, WayTaken } from "./behavior.js";
import { refuseOlderKinds } from "./behavior.js";
import type { Step, Way } from "./ways.js";
import { UNLIMITED_WAYS, WAY_LIMIT, describeWay, eachWayOf, sameSteps } from "./ways.js";
import { changeOf } from "./changes.js";
import { isOutOfRoom } from "./exact.js";
import { foldsOf, runWalk, tells, tookSecond, walks as walkRewrites, walksOf } from "./rewrites.js";
import type { WalkCoverage, WalkRow } from "./rewrites.js";
import { stopsOf } from "./stops.js";
import type { StopCoverage, StopRow } from "./stops.js";
import type { ModelChange } from "./changes.js";
import type { FakeTable, ValueDependencies } from "./dependency.js";
import { answerFrom, fakeIssuesOf, fakeWarningsOf } from "./dependency.js";
import { answerSchema } from "./guard-scope.js";
import {
  comparisonsNotReadOf,
  ensuresBordersOf,
  invariantContradictionsOf,
  mayBeLeftOut,
  invariantPairBordersOf,
  guardBordersOf,
  guardPartitionsOf,
  feasibilityScope,
} from "./guard-borders.js";
import { brokenProtocol } from "./protocol.js";
import { taking } from "./errors.js";
import {
  SpecificationError,
  TodoDecision,
  brokenEnsures,
  comparisonsReached,
  isCaseOnly,
  isTodo,
  perform,
  runTraced,
  traceSync,
} from "./behavior.js";
import { isDecimal } from "./rule.js";
import { DEPS, localLabel, describeRule, describeTerm, differenceOf, holds, withDeps, isTerm, positionData, positionOf, positionTerm, termData, termPaths, pathsRead } from "./rule.js";
import type { Rule, Term } from "./rule.js";
import type { BorderPoint, PointRole } from "./border.js";
import { emptiedBy, normalize } from "./border.js";
import { FEASIBILITY_COMBINATION_LIMIT, feasibilityOf, finiteReach, keepingInvariants, keepingOrderings, refusedJointly, tooManyWays, unreached, witnessesOf } from "./feasibility.js";
import { readEnsures } from "./ensures.js";
import type { EnsuresReport } from "./ensures.js";
import type { Feasibility, Placement, Reached, Witness } from "./feasibility.js";
import type { GuardBorder, GuardPartition } from "./guard-borders.js";
import type { Beside } from "./beside.js";
import type { Parting } from "./beside.js";
import { allOnOneSide, computationOf, lineTheRowsAllow, partingsOf, spelled } from "./beside.js";
import type { DividedInstance, Position } from "./partition.js";
import { coordinatesIn, excludedCases, positionsOf, writeExactly } from "./partition.js";
import { isVariantsSchema, object, schemaAtPath, tagOf } from "./schema.js";
import type { AnySchema, AnyVariantsSchema, Tags } from "./schema.js";
import { taggedFields } from "./single-input.js";

interface RunOutcome {
  readonly actual: unknown;
  readonly failure: ExampleFailure | undefined;
  readonly error?: unknown;
}

// An answer as a failure message shows it: a behavior with no effects is written as its result alone.
function shown(definition: AnyBehavior, answer: unknown): string {
  const written = definition.effectless === true ? (answer as Execution<unknown, unknown>).result : answer;
  return JSON.stringify(written, (_, value) => typeof value === "bigint" ? `${value}n` : value);
}

async function runAndCompare<B extends AnyBehavior>(
  definition: B,
  name: string,
  given: BehaviorInput<B>,
  expected: Executed<B>,
  subject: (given: BehaviorInput<B>) => Execution<BehaviorResult<B>, BehaviorEffect<B>> | Promise<Execution<BehaviorResult<B>, BehaviorEffect<B>>>,
): Promise<RunOutcome> {
  try {
    const actual = await subject(given);
    return {
      actual,
      failure: answers(definition, expected as Expected<AnyBehavior>, actual)
        ? undefined
        : {
            name,
            message: `Expected ${shown(definition, expected)}, received ${shown(definition, actual)}`,
          },
    };
  } catch (error) {
    return {
      actual: undefined,
      failure: { name, message: error instanceof Error ? error.message : String(error) },
      error,
    };
  }
}

function answers(definition: AnyBehavior, expected: Expected<AnyBehavior>, actual: unknown): boolean {
  const canonicalEffects = (effects: readonly unknown[]) => effects.map(effect => {
    const parsed = definition.effects.parse(effect);
    return parsed.success ? parsed.value : effect;
  });
  const received = actual as Execution<unknown, unknown>;
  if (isCaseOnly(expected.result)) {
    return isVariantsSchema(definition.result) && tagOf(definition.result, received.result) === expected.result.case &&
      deepEqual(canonicalEffects(received.effects), canonicalEffects(expected.effects));
  }
  const result = definition.result.parse(received.result);
  const answer = definition.result.parse(expected.result);
  return result.success && answer.success && deepEqual(result.value, answer.value) &&
    deepEqual(canonicalEffects(received.effects), canonicalEffects(expected.effects));
}

export type BehaviorWith<B> = B extends { readonly dependencies: infer Requires }
  ? Partial<ValueDependencies<Requires>>
  : never;

export interface Example<B extends AnyBehavior> {
  readonly kind: "example";
  readonly name: string;
  readonly given: BehaviorInput<B>;
  readonly with?: BehaviorWith<B>;
  readonly expect: Executed<B> | Todo;
}

export interface ExampleSet<B extends AnyBehavior> {
  readonly kind: "example-set";
  readonly behavior: B;
  readonly rows: readonly Example<B>[];
}

export interface Specification<B extends AnyBehavior = AnyBehavior> {
  readonly kind: "specification";
  readonly name: string;
  readonly examples: ExampleSet<B>;
  readonly implementation: Implementation<B> | undefined;
  readonly fakes: readonly FakeTable[];
}

export interface ExampleFailure {
  readonly name: string;
  readonly message: string;
}

export interface PendingDecision {
  readonly variant: string;
  readonly reason: string;
}

export interface UnansweredExample {
  readonly name: string;
  readonly variant: string | undefined;
  readonly reason: string;
}

export interface ControlGap {
  readonly effect: string;
  readonly reason: string;
}

export interface AdequacyReport {
  readonly specification: string;
  readonly behavior: string;
  readonly input: Coverage;
  readonly result: Coverage;
  readonly effects: Coverage;
  readonly implementation: "present" | "missing";
  readonly unanswered: readonly UnansweredExample[];
  readonly pendingDecisions: readonly PendingDecision[];
  readonly controlGaps: readonly ControlGap[];
  readonly modelIssues: readonly string[];
  readonly incompleteness: readonly Incompleteness[];
  readonly ensures: EnsuresReport;
  readonly failures: readonly ExampleFailure[];
  readonly partitions: readonly PartitionCoverage[];
  readonly borders: readonly BorderCoverage[];
  readonly pairs: readonly PairCount[];
  readonly fakeIssues: readonly string[];
  readonly fakeWarnings: readonly string[];
  // The decisions left unmeasured for having more ways than the limit, each
  // with what to change in the model so that it is measured (Souther's
  // `toBeChangedFirst`).
  readonly toBeChangedFirst: readonly ModelChange[];
  // With `toTheEnd`, the decisions measured although they have more ways than
  // the limit `feasibility.ways` would have allowed.
  readonly measuredPastLimit: readonly PastLimit[];
  // Each fold a model writes put to Souther's two rewrites (ADR-0126): the
  // walk stopping after its first step, and every step handed the seed. A
  // rewrite no answered row tells apart is `not told`, which makes the report
  // not adequate.
  readonly walks: readonly WalkCoverage[];
  // Each step of a model a run may stop at, judged once (Souther 0.5.0's
  // `stops`): `may stop` with an input that stops there, which makes the
  // report not adequate, `never stops` where that is shown, and `not
  // resolved` otherwise, which is read as neither.
  readonly stops: readonly StopCoverage[];
  readonly evidence: {
    readonly input: readonly InputCaseEvidence[];
    readonly result: readonly ResultCaseEvidence[];
    readonly effects: readonly ResultCaseEvidence[];
  };
  readonly measures: {
    readonly arms: Measure;
    readonly rules: RulesMeasure;
    readonly comparisons: ComparisonsMeasure;
    readonly pairs: PairMeasure;
    readonly constructions: ProofReport;
  };
  readonly adequate: boolean;
  readonly verdict: Verdict;
  // The stages a light check left out; absent from a full one.
  readonly skipped?: readonly SkippedStage[];
}

export const SKIPPABLE_STAGES = ["disregards", "pairs", "ways", "walks", "constructions", "stops"] as const;
export type SkippedStage = (typeof SKIPPABLE_STAGES)[number];

export type Verdict = "satisfied" | "not_satisfied" | "undetermined";

export type CoverageStatus = "met" | "gap" | "answer owed" | "no row owed" | "undecided";

export interface Incompleteness {
  // `out of room`: the run had no room to write an answer the model defines
  // (ADR-0128), which says nothing about the model.
  readonly kind: "row not run" | "row did not come back" | "disregards not checked" | "out of room";
  readonly subject: string;
  readonly reason: string;
}

export interface ArmCoverage {
  readonly decision: string;
  readonly guard: string;
  readonly arm: string;
  readonly status: CoverageStatus;
  readonly reason?: string;
}

export type ComparisonsMeasure =
  | { readonly status: "complete" }
  | { readonly status: "partial"; readonly notRead: readonly string[] };

export interface RuleCoverage {
  readonly decision: string;
  readonly way: string;
  readonly status: CoverageStatus;
  readonly reason?: string;
}

export type RulesMeasure =
  | { readonly status: "complete"; readonly rules: readonly RuleCoverage[] }
  | {
      readonly status: "partial";
      readonly rules: readonly RuleCoverage[];
      readonly notRead: readonly string[];
    }
  | { readonly status: "unavailable"; readonly reason: "not applicable" }
  | {
      readonly status: "unavailable";
      readonly reason: "not measured";
      readonly notRead: readonly string[];
    };

export type Measure =
  | { readonly status: "complete"; readonly arms: readonly ArmCoverage[] }
  | {
      readonly status: "partial";
      readonly arms: readonly ArmCoverage[];
      readonly notRead: readonly string[];
    }
  | { readonly status: "unavailable"; readonly reason: "not applicable" }
  | {
      readonly status: "unavailable";
      readonly reason: "not measured";
      readonly notRead: readonly string[];
    };

export interface InputCaseEvidence {
  readonly case: string;
  readonly specified: boolean;
  readonly executed: boolean;
  readonly verified: boolean;
}

export interface ResultCaseEvidence {
  readonly case: string;
  readonly specified: boolean;
  readonly observed: boolean;
  readonly verified: boolean;
}

export interface PairCount {
  readonly positions: readonly [string, string];
  readonly reached: number;
  readonly total: number;
}

export interface BorderCoverage {
  readonly path: string;
  readonly rule: string;
  readonly points: readonly {
    readonly role: PointRole;
    readonly relation: string;
    readonly status: "met" | "gap" | "excluded" | "not named" | "no point" | "no row owed" | "undecided";
    readonly reason?: string;
  }[];
  // Present once every point a guard border over two or more positions owes is met.
  readonly beside?: Beside;
}

export type PartitionCoverage =
  | {
      readonly path: string;
      readonly kind: "divided";
      readonly covered: readonly string[];
      readonly missing: readonly string[];
      readonly excluded: readonly string[];
    }
  | { readonly path: string; readonly kind: "not-derivable" | "bounded" };

export interface Coverage {
  readonly covered: readonly string[];
  readonly missing: readonly string[];
  readonly excluded: readonly string[];
  readonly total: number;
}

export interface GeneratedExample {
  readonly name: string;
  readonly given: unknown;
  readonly with?: unknown;
  readonly reason: string;
  // A row that owes nothing: an input a called behavior's recorded rows were
  // written with, tried in its caller (Souther 0.5.0's suggested rows).
  readonly suggested?: true;
}

export type ConformanceSubject<B extends AnyBehavior> = (
  input: BehaviorInput<B>,
) => Answered<B> | Promise<Answered<B>>;

export interface ExampleRow<B extends AnyBehavior> {
  readonly given: BehaviorInput<B>;
  readonly with?: BehaviorWith<B>;
  readonly expect: Expected<B> | Todo;
}

// The answer a row states: the whole result, or only its case.
// Where the behavior declares no effects, the answer is written as the result itself.
export type Expected<B extends AnyBehavior> = B extends Effectless
  ? BehaviorResult<B> | CaseOnly<Tags<B["result"]>>
  : Execution<BehaviorResult<B> | CaseOnly<Tags<B["result"]>>, BehaviorEffect<B>>;

// The answer as a row keeps it, with its effects, whether or not the behavior declares any.
export type Executed<B extends AnyBehavior> = Execution<
  BehaviorResult<B> | CaseOnly<Tags<B["result"]>>,
  BehaviorEffect<B>
>;

export function example<B extends AnyBehavior>(
  _definition: B,
  row: NoInfer<ExampleRow<B>>,
): ExampleRow<B> {
  return row;
}

export function examples<B extends AnyBehavior>(
  behavior: B,
  table: NoInfer<Readonly<Record<string, ExampleRow<B>>>>,
): ExampleSet<B> {
  return {
    kind: "example-set",
    behavior,
    rows: Object.entries(table).map(([name, row]) => ({
      kind: "example" as const,
      name,
      ...row,
      // A result that happens to look like todo() (a case named todo with a reason) is a result where the schema takes it.
      expect: behavior.effectless === true && (!isTodo(row.expect) || behavior.result.parse(row.expect).success) ? { result: row.expect, effects: [] } : row.expect,
    })) as ExampleSet<B>["rows"],
  };
}

export function spec<B extends AnyBehavior>(name: string, options: {
  readonly examples: ExampleSet<B>;
  readonly implementation?: Implementation<B>;
  readonly fakes?: readonly FakeTable[];
}): Specification<B> {
  return {
    kind: "specification",
    name,
    examples: options.examples,
    implementation: options.implementation,
    fakes: options.fakes ?? [],
  };
}

export function isSpecification(value: unknown): value is Specification {
  return (
    typeof value === "object" &&
    value !== null &&
    (value as Readonly<Record<string, unknown>>).kind === "specification"
  );
}

export interface CheckOptions {
  // `light` leaves out the stages that search or prove (the disregards check,
  // pairs, arms and ways, fold rewrites, construction proofs, stops) and names
  // them in `skipped`, leaves the border points no row met undecided and never
  // answers `satisfied`.
  readonly level?: "light" | "full";
  readonly pairs?: { readonly obligations?: number; readonly candidates?: number };
  // How far the disregards check goes, a policy of the caller rather than of
  // the check: past either limit a row is not tried and is reported as such.
  readonly disregards?: {
    readonly combinations?: number;
    readonly candidates?: number;
  };
  // How many combinations of finite values feasibility tries against the
  // invariants relating them; past it a way or a point is left undecided.
  readonly feasibility?: {
    readonly combinations?: number;
    readonly ways?: number;
  };
  // Lifts the limit on the ways listed for the measurement (Souther's
  // `--to-the-end`): a decision with more ways than `feasibility.ways` is
  // measured as written instead of left to be changed first, and named in
  // `measuredPastLimit`. Only the caller's time limit stops it.
  readonly toTheEnd?: boolean;
  // Told each phase of the check as it enters it, for saying on stderr what a
  // long measurement is on.
  readonly progress?: (phase: string) => void;
}

const SPECIFICATION = "a specification (what spec returns)";
const EXAMPLE_SET = "an example set (what examples returns)";

export async function check(
  specification: Specification,
  options: CheckOptions = {},
): Promise<AdequacyReport> {
  taking("check", ["specification"], SPECIFICATION, specification);
  const limits = {
    combinations: positiveLimit("disregards.combinations", options.disregards?.combinations, DISREGARD_COMBINATION_LIMIT),
    candidates: positiveLimit("disregards.candidates", options.disregards?.candidates, DISREGARD_CANDIDATE_LIMIT),
  };
  const combinations = positiveLimit(
    "feasibility.combinations",
    options.feasibility?.combinations,
    FEASIBILITY_COMBINATION_LIMIT,
  );
  const definition = specification.examples.behavior;
  if (specification.implementation !== undefined) refuseOlderKinds(specification.implementation);
  const limitGiven = positiveLimit("feasibility.ways", options.feasibility?.ways, WAY_LIMIT);
  const wayLimit = options.toTheEnd === true ? UNLIMITED_WAYS : limitGiven;
  const light = options.level === "light";
  // A light check enters the first phase only: the others are skipped.
  let started = false;
  const progress = (phase: string) => {
    if (light && started) return;
    started = true;
    options.progress?.(`${definition.name}: ${phase}`);
  };
  progress("running the example rows");
  const walkRows: WalkRow[] = [];
  const stopRows: StopRow[] = [];
  const coveredInputs = new Set<string>();
  const coveredResults = new Set<string>();
  const coveredEffects = new Set<string>();
  const failures: ExampleFailure[] = [];
  const unansweredRows: UnansweredExample[] = [];
  const executedInputs = new Set<string>();
  const verifiedInputs = new Set<string>();
  const observedResults = new Set<string>();
  const verifiedResults = new Set<string>();
  const observedEffects = new Set<string>();
  const verifiedEffects = new Set<string>();
  const guardPartitions =
    specification.implementation === undefined
      ? []
      : guardPartitionsOf(specification.implementation);
  const positions = measuredPositionsOf(
    definition,
    new Set(guardPartitions.map(partition => trailKey(partition.segments))),
    guardReadSegmentsOf(specification.implementation),
    combinations,
  );
  const coveredClasses = positions.map(() => new Set<string>());
  const answeredGivens: unknown[] = [];
  const armsMet: ArmTaken[] = [];
  const armsOwed: ArmTaken[] = [];
  const reached: {
    readonly tag: string | undefined;
    readonly comparison: ComparisonReached;
    readonly given: unknown;
    readonly deps: unknown;
  }[] = [];
  const waysMet: WayTaken[] = [];
  const waysOwed: WayTaken[] = [];
  const fakeIssues = fakeIssuesOf(definition.dependencies, definition.name, specification.fakes);
  const tables = new Map(
    specification.fakes
      .filter(table => !fakeIssues.some(item => item.table.dependency === table.dependency))
      .map(table => [table.dependency, answerFrom(table)] as const),
  );
  const usableFakes = specification.fakes.filter(table => tables.has(table.dependency));
  const standIns = (row: Example<AnyBehavior>): unknown => ({
    ...Object.fromEntries(tables),
    ...(row.with ?? {}),
  });
  const incompleteness: Incompleteness[] = [];
  const externals = externalsIn(specification.implementation);
  const notRunFor = (row: Example<AnyBehavior>): boolean => {
    if (externals.length === 0) {
      return false;
    }
    incompleteness.push({
      kind: "row not run",
      subject: row.name,
      reason: `cannot run: external stage (${externals.join(", ")})`,
    });
    return true;
  };
  const unstoodFor = (row: Example<AnyBehavior>): string | undefined => {
    const written = (row.with ?? {}) as Readonly<Record<string, unknown>>;
    for (const [name, value] of Object.entries(written)) {
      const declared = definition.dependencies[name];
      if (declared === undefined) {
        return `with ${name} names no dependency of ${definition.name}`;
      }
      const parsed = declared.output.parse(value);
      if (!parsed.success) {
        return `with ${name} is not a value the dependency answers: ${parsed.issues[0]!.message}`;
      }
    }
    const missing = Object.keys(definition.dependencies).find(
      name => !(name in written) && !tables.has(name),
    );
    return missing === undefined ? undefined : `No stand-in for dependency ${missing}`;
  };
  const observe = (
    inputTag: string,
    actual: unknown,
  ): { readonly result: string | undefined; readonly effects: ReadonlySet<string> } => {
    executedInputs.add(inputTag);
    const execution = actual as Execution<unknown, unknown>;
    const result = isVariantsSchema(definition.result)
      ? tagOf(definition.result, execution.result)
      : undefined;
    if (result !== undefined) {
      observedResults.add(result);
    }
    const effects = new Set(
      execution.effects
        .map(effect => tagOf(definition.effects, effect))
        .filter((tag): tag is string => tag !== undefined),
    );
    for (const effect of effects) {
      observedEffects.add(effect);
    }
    return { result, effects };
  };

  for (const row of specification.examples.rows) {
    const inputValidation = definition.input.parse(row.given);
    const inputTag = tagOf(definition.input, row.given);
    if (!inputValidation.success) {
      failures.push({ name: row.name, message: "Example input is invalid" });
      continue;
    }

    if (isTodo(row.expect)) {
      unansweredRows.push({
        name: row.name,
        variant: inputTag,
        reason: row.expect.reason,
      });
      const implementation = specification.implementation;
      const decision =
        implementation === undefined || inputTag === undefined
          ? undefined
          : implementation.cases[inputTag];
      const unstoodOwed = unstoodFor(row);
      if (implementation !== undefined && notRunFor(row)) {
        continue;
      }
      if (implementation !== undefined && unstoodOwed !== undefined) {
        failures.push({ name: row.name, message: unstoodOwed });
        incompleteness.push({ kind: "row not run", subject: row.name, reason: unstoodOwed });
      } else if (
        implementation !== undefined &&
        (implementation.pipeline !== undefined ||
          (decision !== undefined && decision.kind !== "todo"))
      ) {
        try {
          const traced = await runTraced(implementation, row.given, standIns(row) as never);
          observe(inputTag!, traced.execution);
          armsOwed.push(...traced.arms);
          if (traced.way !== undefined) {
            waysOwed.push(traced.way);
          }
          waysOwed.push(...traced.iterations);
        } catch (error) {
          const open = openDecisionIn(implementation, error);
          if (open !== undefined) {
            incompleteness.push({ kind: "row not run", subject: row.name, reason: `decision pending (${open})` });
          } else if (isOutOfRoom(error)) {
            incompleteness.push({ kind: "out of room", subject: row.name, reason: (error as Error).message });
          } else {
            const message = error instanceof Error ? error.message : String(error);
            failures.push({ name: row.name, message });
            incompleteness.push({ kind: "row did not come back", subject: row.name, reason: message });
          }
        }
      }
      continue;
    }

    if (inputTag !== undefined) {
      coveredInputs.add(inputTag);
    }
    answeredGivens.push(row.given);
    positions.forEach((position, index) => {
      if (position.kind === "divided") {
        for (const found of position.classify(row.given)) {
          coveredClasses[index]!.add(found);
        }
      }
    });

    const caseOnly = isCaseOnly(row.expect.result) ? row.expect.result.case : undefined;
    const resultValid =
      caseOnly === undefined
        ? definition.result.parse(row.expect.result).success
        : isVariantsSchema(definition.result) && definition.result.variantTags.includes(caseOnly);
    if (!resultValid) {
      failures.push({ name: row.name, message: "Expected result is invalid" });
      continue;
    }

    // Not held where only the case is written: every clause reads the answer,
    // and nothing wrote the value it would be read against.
    const broken = caseOnly === undefined ? brokenEnsures(definition, row.given, row.expect.result) : undefined;
    if (broken !== undefined) {
      failures.push({
        name: row.name,
        message: `Example breaks ensures ${broken.name}: ${describeRule(broken.rule, "")}`,
      });
    }

    const expected = row.expect;
    const unkept = brokenProtocol(
      definition.protocol,
      expected.effects.map(effect => (isVariantsSchema(definition.effects) ? tagOf(definition.effects, effect) : undefined) ?? ""),
      rule => holds(rule, { input: row.given, value: expected.result }),
    );
    if (unkept !== undefined) failures.push({ name: row.name, message: `Example breaks protocol ${unkept.name}` });

    const resultTag =
      caseOnly ?? (isVariantsSchema(definition.result) ? tagOf(definition.result, row.expect.result) : undefined);
    if (resultTag !== undefined) {
      coveredResults.add(resultTag);
    }

    for (const effect of row.expect.effects) {
      const effectTag = tagOf(definition.effects, effect);
      if (effectTag !== undefined) {
        coveredEffects.add(effectTag);
      }
    }

    const implementation = specification.implementation;
    const unstood = unstoodFor(row);
    if (implementation !== undefined && notRunFor(row)) {
      continue;
    }
    if (implementation !== undefined && unstood !== undefined) {
      failures.push({ name: row.name, message: unstood });
      incompleteness.push({ kind: "row not run", subject: row.name, reason: unstood });
    } else if (implementation !== undefined) {
      stopRows.push({ given: row.given, deps: standIns(row) });
      const { actual, failure, error } = await runAndCompare(
        definition,
        row.name,
        row.given,
        row.expect,
        async input => {
          const traced = await runTraced(implementation, input, standIns(row) as never);
          armsMet.push(...traced.arms);
          reached.push(
            ...traced.comparisons.map(comparison => ({
              tag: tagOf(definition.input, input),
              comparison,
              given: input,
              deps: standIns(row),
            })),
          );
          if (traced.way !== undefined) {
            waysMet.push(traced.way);
          }
          waysMet.push(...traced.iterations);
          return traced.execution;
        },
      );
      if (actual !== undefined && inputTag !== undefined) {
        const observed = observe(inputTag, actual);
        if (observed.result !== undefined && observed.result === resultTag) {
          verifiedResults.add(observed.result);
        }
        for (const effect of row.expect.effects) {
          const effectTag = tagOf(definition.effects, effect);
          if (effectTag !== undefined && observed.effects.has(effectTag)) {
            verifiedEffects.add(effectTag);
          }
        }
        if (failure === undefined) {
          verifiedInputs.add(inputTag);
          walkRows.push({ name: row.name, given: row.given, deps: standIns(row), expected: row.expect });
          const disregard = light
            ? ({ kind: "held" } as const)
            : await disregardBroken(
                implementation,
                row,
                actual,
                standIns(row),
                limits,
              );
          if (disregard.kind === "broken") {
            failures.push(disregard.failure);
          } else if (disregard.kind === "not checked") {
            incompleteness.push(disregard.incompleteness);
          }
        }
      }
      const open = openDecisionIn(implementation, error);
      if (open !== undefined) {
        incompleteness.push({ kind: "row not run", subject: row.name, reason: `decision pending (${open})` });
      } else if (isOutOfRoom(error)) {
        incompleteness.push({ kind: "out of room", subject: row.name, reason: (error as Error).message });
      } else if (failure !== undefined) {
        failures.push(failure);
        if (actual === undefined) {
          incompleteness.push({
            kind: "row did not come back",
            subject: row.name,
            reason: failure.message,
          });
        }
      }
    }
  }

  const pendingDecisions = todoDecisionsIn(specification.implementation);

  const controlGaps =
    specification.implementation === undefined
      ? []
      : definition.effects.variantTags.flatMap(effect => {
          const control = specification.implementation?.controls[effect];
          if (control === undefined) {
            return [{ effect, reason: "control policy is missing" }];
          }
          return "kind" in control && control.kind === "todo"
            ? [{ effect, reason: control.reason }]
            : [];
        });

  const refusedInputs = excludedCases(definition.input);
  const input = coverage(definition.input.variantTags, coveredInputs, refusedInputs);
  const result = isVariantsSchema(definition.result)
    ? coverage(definition.result.variantTags, coveredResults)
    : coverage([], new Set());
  const effects = coverage(definition.effects.variantTags, coveredEffects);
  const pairGroups = new Map<string, GuardBorder[]>();
  for (const drawn of invariantPairBordersOf(definition)) {
    // One form however it is written: the same paths in different weights, as
    // x − y beside x + y, bound different coordinates.
    const weighed = differenceOf(drawn.comparison).parts;
    const entries = (drawn.reads ?? [])
      .map((segments, index) => ({
        at: JSON.stringify([segments, weighed[index]?.measure]),
        coefficient: weighed[index]?.coefficient ?? 0,
      }))
      .sort((left, right) => (left.at < right.at ? -1 : left.at > right.at ? 1 : 0));
    const sign = (entries[0]?.coefficient ?? 1) < 0 ? -1 : 1;
    const key = JSON.stringify(entries.map(entry => [entry.at, sign * entry.coefficient]));
    pairGroups.set(key, [...(pairGroups.get(key) ?? []), drawn]);
  }
  const modelIssues = [
    ...positionsOf(definition.input).map(position => ({ path: position.path, borders: position.borders })),
    ...[...pairGroups.values()]
      .filter(group => !(group[0]!.reads ?? []).some(segments => mayBeLeftOut(definition, segments)))
      .map(group => ({ path: group[0]!.path, borders: group.map(drawn => drawn.border) })),
  ].flatMap(({ path, borders }) => {
    const emptied = emptiedBy(borders);
    return emptied === undefined
      ? []
      : [`${path}: no value satisfies the invariants (${emptied.map(border => border.rule).join(", ")})`];
  }).concat(invariantContradictionsOf(definition));
  const partitions = positions.map((position, index): PartitionCoverage => {
    const drawn = guardPartitions.find(partition =>
      deepEqual(partition.segments, position.segments),
    );
    if (drawn !== undefined && position.kind !== "divided") {
      const values = answeredGivens.flatMap(given => position.valuesIn(given));
      const names = drawn.classes.map(item => item.name);
      const reached = new Set(
        drawn.classes
          .filter(item => values.some(value => value !== undefined && item.contains(value)))
          .map(item => item.name),
      );
      const { covered, missing } = coverage(names, reached);
      return {
        path: position.path,
        kind: "divided",
        covered,
        missing,
        excluded: drawn.excluded,
      };
    }
    if (position.kind !== "divided") {
      return { path: position.path, kind: position.kind };
    }
    const { covered, missing } = coverage(
      position.classes.filter(className => !position.excluded.includes(className)),
      coveredClasses[index]!,
    );
    return {
      path: position.path,
      kind: "divided",
      covered,
      missing,
      excluded: position.excluded,
    };
  });
  const borders: BorderCoverage[] = positions.flatMap(position =>
    position.borders.map((border): BorderCoverage => {
      const coordinates = answeredGivens.flatMap(given =>
        coordinatesIn(position, border.measure, given),
      );
      return {
        path: position.path,
        rule: border.rule,
        points: border.points.map(point => ({
          role: point.role,
          relation: point.relation,
          status:
            point.status !== "owed"
              ? point.status
              : coordinates.some(value => point.contains(value))
                ? "met"
                : "gap",
        })),
      };
    }),
  );
  const guardDrawn = specification.implementation === undefined ? [] : guardBordersOf(specification.implementation);
  const guardBorders = guardDrawn.map((drawn): BorderCoverage => {
    const reachedIt = reached.filter(
      item => item.comparison.rule === drawn.comparison && item.tag === drawn.origin?.tag,
    );
    const coordinates = reachedIt.map(item => drawn.coordinateOf(item.comparison));
    const points = drawn.border.points.map(point => {
      const base = { role: point.role, relation: point.relation };
      if (point.status !== "owed") {
        return { ...base, status: point.status };
      }
      if (coordinates.some(value => point.contains(value))) {
        return { ...base, status: "met" as const };
      }
      if (light) return { ...base, status: "undecided" as const, reason: "not searched at the light level" };
      return { ...base, ...unmetStatus(pointFeasibility(drawn, point, specification.implementation!, combinations, wayLimit, usableFakes)) };
    });
    const owed = drawn.border.points.flatMap((point, index) => (point.status === "owed" ? [points[index]!] : []));
    const due =
      drawn.form !== undefined &&
      owed.some(point => point.status === "met") &&
      owed.every(point => point.status === "met" || point.status === "no row owed");
    const beside = due ? besideOf(definition, specification.implementation!, drawn, reachedIt).beside : undefined;
    return {
      path: drawn.path,
      rule: drawn.border.rule,
      points,
      ...(beside === undefined ? {} : { beside }),
    };
  });
  borders.push(...toldOnce(guardBorders, guardDrawn));
  // Not met by reaching a comparison, as a guard border is: what an ensures
  // clause or an input invariant states holds of every input of the case.
  const writtenCoverage = (drawn: GuardBorder): BorderCoverage => {
    const coordinates = answeredGivens
      .filter(given => drawn.segments[0] === `@${tagOf(definition.input, given)}`)
      .map(given => drawn.coordinateOf({ rule: drawn.comparison, scope: given }));
    return {
      path: drawn.path,
      rule: drawn.border.rule,
      points: drawn.border.points.map(point => ({
        role: point.role,
        relation: point.relation,
        status:
          point.status !== "owed"
            ? point.status
            : coordinates.some(value => value !== undefined && point.contains(value))
              ? "met"
              : "gap",
      })),
    };
  };
  borders.push(
    ...[...ensuresBordersOf(definition), ...invariantPairBordersOf(definition)]
      .filter(drawn => !disregardsBorder(definition, drawn))
      .map(writtenCoverage),
  );
  const pairAnalysis = light
    ? { measure: { status: "partial", obligations: [], notRead: ["light level: pairs skipped"] } as PairMeasure }
    : pairCoverage(definition, specification.implementation, positions, guardPartitions, specification.examples.rows, {
        obligations: positiveLimit("pairs.obligations", options.pairs?.obligations, PAIR_LIMIT),
        candidates: positiveLimit("pairs.candidates", options.pairs?.candidates, combinations),
      });
  const pairGap = pairAnalysis.measure.obligations.some(pair => pair.status === "gap" || pair.status === "answer owed");
  const adequate =
    !pairGap &&
    fakeIssues.length === 0 &&
    specification.implementation !== undefined &&
    failures.length === 0 &&
    unansweredRows.length === 0 &&
    pendingDecisions.length === 0 &&
    controlGaps.length === 0 &&
    modelIssues.length === 0 &&
    input.missing.length === 0 &&
    result.missing.length === 0 &&
    effects.missing.length === 0 &&
    partitions.every(
      partition => partition.kind !== "divided" || partition.missing.length === 0,
    ) &&
    borders.every(border => border.points.every(point => point.status !== "gap")) &&
    borders.every(border => border.beside?.status !== "not told");

  // A light check measures neither, so the plans it would read stay unmade.
  progress("measuring branches and ways");
  const plans = light ? new Map<unknown, WayPlan>() : plansOf(specification.implementation, combinations, wayLimit);
  const toBeChangedFirst = light ? [] : changesFrom(specification.implementation, plans, wayLimit);
  const measuredPastLimit = light || options.toTheEnd !== true ? [] : pastLimitOf(specification.implementation, plans, limitGiven);
  progress("checking fold rewrites");
  const walks = light ? [] : walksOf(specification.implementation, walkRows, (expected, actual) => answers(definition, expected as Expected<AnyBehavior>, actual), given => tagOf(definition.input, given));
  const notMeasured: Measure & RulesMeasure = { status: "unavailable", reason: "not measured", notRead: [definition.name] };
  const arms = light && specification.implementation !== undefined ? notMeasured : measureArms(specification.implementation, armsMet, armsOwed, combinations, plans, usableFakes);
  const rulesMeasure = light && specification.implementation !== undefined ? notMeasured : measureRules(specification.implementation, waysMet, waysOwed, combinations, plans, usableFakes);
  const lines = [
    ...(arms.status === "unavailable" ? [] : arms.arms),
    ...(rulesMeasure.status === "unavailable" ? [] : rulesMeasure.rules),
  ];
  const armGap = lines.some(line => line.status === "gap" || line.status === "answer owed");
  const armUndecided =
    lines.some(line => line.status === "undecided") ||
    borders.some(
      border => border.points.some(point => point.status === "undecided") || border.beside?.status === "undecided",
    );
  const unreadComparisons =
    specification.implementation === undefined
      ? []
      : comparisonsNotReadOf(specification.implementation);
  const comparisons: ComparisonsMeasure =
    unreadComparisons.length === 0
      ? { status: "complete" }
      : { status: "partial", notRead: unreadComparisons };
  progress("proving constructions");
  const constructions: ProofReport = specification.implementation === undefined || light ? { status: "undetermined", decisions: [] } : verify(specification.implementation, { candidates: combinations, ways: wayLimit });
  progress("checking stops");
  const stops = light ? [] : stopsOf(specification.implementation, stopRows, { candidates: combinations, proof: constructions });
  const found: Verdict =
    !adequate || armGap || constructions.status === "refuted" || walks.some(walk => walk.status === "not told") || stops.some(stop => stop.status === "may stop")
      ? "not_satisfied"
      : constructions.status !== "verified" || comparisons.status === "partial" ||
          pairAnalysis.measure.status === "partial" ||
          armUndecided ||
          walks.some(walk => walk.status === "undecided") ||
          stops.some(stop => stop.status === "not resolved") ||
          externals.length > 0 ||
          incompleteness.some(item => item.kind === "disregards not checked" || item.kind === "out of room")
        ? "undetermined"
        : arms.status === "complete" ||
          (arms.status === "unavailable" && arms.reason === "not applicable")
        ? "satisfied"
        : "undetermined";
  // What was left out may hold a gap, so no light run certifies a build.
  const verdict: Verdict = light && found === "satisfied" ? "undetermined" : found;

  return {
    specification: specification.name,
    behavior: definition.name,
    input,
    result,
    effects,
    implementation:
      specification.implementation === undefined ? "missing" : "present",
    unanswered: unansweredRows,
    pendingDecisions,
    controlGaps,
    modelIssues,
    incompleteness,
    ensures: readEnsures(definition),
    failures,
    partitions,
    borders,
    pairs: countPairs(pairablesOf(positions, guardPartitions), answeredGivens),
    fakeIssues: fakeIssues.map(item => item.issue),
    fakeWarnings: fakeWarningsOf(definition.dependencies, specification.fakes),
    toBeChangedFirst,
    measuredPastLimit,
    walks,
    stops,
    evidence: {
      input: definition.input.variantTags.filter(tag => !refusedInputs.includes(tag)).map(tag => ({
        case: tag,
        specified: coveredInputs.has(tag),
        executed: executedInputs.has(tag),
        verified: verifiedInputs.has(tag),
      })),
      result: isVariantsSchema(definition.result)
        ? definition.result.variantTags.map(tag => ({
            case: tag,
            specified: coveredResults.has(tag),
            observed: observedResults.has(tag),
            verified: verifiedResults.has(tag),
          }))
        : [],
      effects: definition.effects.variantTags.map(tag => ({
        case: tag,
        specified: coveredEffects.has(tag),
        observed: observedEffects.has(tag),
        verified: verifiedEffects.has(tag),
      })),
    },
    measures: { arms, rules: rulesMeasure, comparisons, pairs: pairAnalysis.measure, constructions },
    adequate: verdict === "satisfied",
    verdict,
    ...(light ? { skipped: SKIPPABLE_STAGES } : {}),
  };
}

// What to change in the model before measuring it: the decisions `check`
// would leave unmeasured for having more ways than the limit, each with where
// its ways multiply and which part, declared as a behavior of its own, leaves
// the rest within the limit. Read off the shape of the model, without running
// a row, so it can be said before the measurement and is not changed by it.
export function modelChanges(specification: Specification, options: CheckOptions = {}): readonly ModelChange[] {
  taking("modelChanges", ["specification"], SPECIFICATION, specification);
  const combinations = positiveLimit("feasibility.combinations", options.feasibility?.combinations, FEASIBILITY_COMBINATION_LIMIT);
  const limitGiven = positiveLimit("feasibility.ways", options.feasibility?.ways, WAY_LIMIT);
  const wayLimit = options.toTheEnd === true ? UNLIMITED_WAYS : limitGiven;
  if (specification.implementation !== undefined) refuseOlderKinds(specification.implementation);
  return changesFrom(specification.implementation, plansOf(specification.implementation, combinations, wayLimit), wayLimit);
}

function changesFrom(
  implementation: AnyImplementation | undefined,
  plans: ReadonlyMap<unknown, WayPlan>,
  wayLimit: number,
): readonly ModelChange[] {
  if (implementation === undefined || implementation.pipeline !== undefined || implementation.external !== undefined) return [];
  return decisionsWithCases(implementation).flatMap(([decision]) => {
    if (decision.kind !== "model" || plans.get(decision)?.kind !== "too many") return [];
    const change = changeOf(decision as ModelBody<unknown, unknown, unknown>, wayLimit);
    return change === undefined ? [] : [change];
  });
}

export interface PastLimit {
  readonly decision: string;
  readonly ways: number;
  readonly limit: number;
}

function pastLimitOf(
  implementation: AnyImplementation | undefined,
  plans: ReadonlyMap<unknown, WayPlan>,
  limit: number,
): readonly PastLimit[] {
  if (implementation === undefined || implementation.pipeline !== undefined || implementation.external !== undefined) return [];
  return decisionsWithCases(implementation).flatMap(([decision]) => {
    const plan = plans.get(decision);
    return decision.kind === "model" && plan?.kind === "ways" && plan.ways.length > limit ? [{ decision: decision.id, ways: plan.ways.length, limit }] : [];
  });
}

export interface GenerationReport {
  readonly rows: readonly GeneratedExample[];
  readonly notComposed: readonly string[];
}

export interface GenerationOptions {
  readonly pairs?: { readonly obligations?: number; readonly candidates?: number };
  // The specification's fakes: rows are traced with them, and a way or a point
  // turning on a dependency's answer is composed by asking what a fake row asks.
  readonly fakes?: readonly FakeTable[];
  readonly ways?: boolean;
  // How many combinations of finite values are tried against the invariants
  // relating them, and how many ways are listed, as in CheckOptions.
  readonly feasibility?: {
    readonly combinations?: number;
    readonly ways?: number;
  };
  // Told each phase as it enters it, as CheckOptions.progress is.
  readonly progress?: (phase: string) => void;
}

export function generate(
  target: AnyBehavior | ExampleSet<AnyBehavior>,
  implementation?: AnyImplementation,
  options: GenerationOptions = {},
): GenerationReport {
  taking("generate", ["behavior", "example-set"], "a behavior or an example set (what behavior or examples returns), and the implementation after it", target);
  if (implementation !== undefined) taking("generate", ["implementation"], "an implementation (what implement returns) as its second argument", implementation);
  const combinations = positiveLimit(
    "feasibility.combinations",
    options.feasibility?.combinations,
    FEASIBILITY_COMBINATION_LIMIT,
  );
  const definition = target.kind === "behavior" ? target : target.behavior;
  if (implementation !== undefined) refuseOlderKinds(implementation);
  const wayLimit = positiveLimit("feasibility.ways", options.feasibility?.ways, WAY_LIMIT);
  options.progress?.(`${definition.name}: composing rows`);
  const rows =
    target.kind === "behavior" ? [] : target.rows.filter(row => definition.input.parse(row.given).success);
  const existing = new Set(
    rows
      .map(row => tagOf(definition.input, row.given))
      .filter((tag): tag is string => tag !== undefined),
  );

  const answeredRows = rows.filter(row => !isTodo(row.expect));
  const origins = answeredRows.map(row => row.given);
  const standIns = Object.fromEntries(
    Object.entries(definition.dependencies)
      .filter(([, declared]) => declared.takes === "nothing")
      .map(([name, declared]) => [name, placeholderOf(declared.output, name)]),
  );
  // Stand-ins a search ran a row it found with, which the row is offered with.
  const searchedStandIns = new Map<unknown, unknown>();
  const withFrom = (origin: unknown): { readonly with?: unknown } => {
    const searchedWith = searchedStandIns.get(origin);
    if (searchedWith !== undefined) return { with: searchedWith };
    const written = answeredRows.find(row => row.given === origin)?.with as
      | Readonly<Record<string, unknown>>
      | undefined;
    const standing = { ...standIns, ...written };
    return Object.keys(standing).length === 0 && written === undefined ? {} : { with: standing };
  };
  const originFor = (position: Position): unknown =>
    origins.find(given => position.valuesIn(given).length > 0) ??
    placeholderOf(definition.input);

  const fakeTables = new Map(
    (options.fakes ?? [])
      .filter(table => table.behavior === definition.name)
      .filter(table => !fakeIssuesOf(definition.dependencies, definition.name, options.fakes ?? []).some(item => item.table.dependency === table.dependency))
      .map(table => [table.dependency, table] as const),
  );
  const usableFakes = [...fakeTables.values()];
  const answering = Object.fromEntries([...fakeTables].map(([name, table]) => [name, answerFrom(table)]));
  const tracedWith = (stand: unknown): unknown => ({ ...answering, ...(stand as object | undefined) });
  // A row asking each dependency what one of its fake rows asks: the call's
  // argument written into the input where the argument reads the input.
  const askingFakes = (tag: string, decision: unknown, origins: readonly unknown[], reaches: (given: unknown) => boolean): unknown => {
    const expression = (decision as { readonly expression?: unknown }).expression;
    if (expression === undefined) return undefined;
    for (const call of callsIn(expression)) {
      const table = fakeTables.get(call.dependency);
      for (const [asked] of table?.rows ?? []) {
        for (const origin of origins) {
          const given = writtenArgument(origin, call.input, asked);
          if (given !== undefined && tagOf(definition.input, given) === tag && definition.input.parse(given).success && reaches(given)) {
            return given;
          }
        }
      }
    }
    const calls = callsIn(expression);
    for (const origin of origins) {
      for (const given of askingTogether(origin, calls, dependency => (fakeTables.get(dependency)?.rows ?? []).map(([asked]) => asked))) {
        if (tagOf(definition.input, given) === tag && definition.input.parse(given).success && reaches(given)) return given;
      }
    }
    return undefined;
  };
  // What a point or a way that turns on a dependency's answer still needs: a
  // fake row answering there, asked by an input the row can write.
  const askedOf = (locals: readonly string[]): string => {
    const called = [...new Set(locals.map(localLabel).filter(label => label.endsWith("()")))];
    return called.length === 0 ? "" : ` — no fake row where ${called.join(", ")} answers so`;
  };
  const generated: GeneratedExample[] = [];
  const notComposed: string[] = [];
  // A row moved from `from` that breaks an invariant relating finite positions
  // is offered with the other positions chosen again to keep it.
  const offer = (row: GeneratedExample, from?: unknown): void => {
    const parsed = definition.input.parse(row.given);
    if (parsed.success) {
      generated.push(row);
      return;
    }
    const tag = tagOf(definition.input, row.given);
    const scope = tag === undefined ? undefined : feasibilityScope(definition, tag);
    const finite =
      from === undefined || scope === undefined ? undefined : keepingInvariants(scope, from, row.given, combinations);
    const kept =
      finite === undefined || definition.input.parse(finite).success
        ? finite
        : keepingOrderings(scope!, from, finite);
    if (kept !== undefined && definition.input.parse(kept).success) {
      generated.push({ ...row, given: kept });
    } else {
      notComposed.push(`${row.name}: ${parsed.issues[0]!.message}`);
    }
  };
  const guardDivided = new Set(
    (implementation === undefined ? [] : guardPartitionsOf(implementation)).map(
      partition => trailKey(partition.segments),
    ),
  );
  const guardRead = guardReadSegmentsOf(implementation);
  const refused = excludedCases(definition.input);
  for (const tag of definition.input.variantTags.filter(
    tag => !existing.has(tag) && !refused.includes(tag),
  )) {
    const given = placeholderForOf(definition.input, tag);
    offer(
      { name: `${definition.name}: ${tag}`, given, reason: `a human must decide the expected result of ${tag}`, ...withFrom(given) },
      given,
    );
  }

  for (const position of measuredPositionsOf(definition, guardDivided, guardRead, combinations)) {
    if (position.kind !== "divided") {
      continue;
    }
    for (const className of position.classes) {
      if (position.excluded.includes(className)) {
        continue;
      }
      const standsIn = [...rows, ...generated].some(row =>
        position.classify(row.given).includes(className),
      );
      if (!standsIn) {
        const origin = originFor(position);
        offer({
          name: `${definition.name}: ${position.path} = ${className}`,
          given: position.place(origin, className),
          reason: `a human must decide the expected result for ${position.path} at ${className}`,
          ...withFrom(origin),
        }, origin);
      }
    }
  }

  for (const position of measuredPositionsOf(definition, guardDivided, guardRead, combinations)) {
    for (const border of position.borders) {
      for (const point of border.points) {
        if (point.status !== "owed" || point.witness === undefined) {
          continue;
        }
        const standsAt = [...rows, ...generated].some(row =>
          coordinatesIn(position, border.measure, row.given).some(value => point.contains(value)),
        );
        if (!standsAt) {
          const origin = originFor(position);
          const given = writeExactly(position, origin, border.measure, point.witness);
          if (given === undefined) {
            notComposed.push(`${position.path} ${point.role} (${point.relation})`);
            continue;
          }
          offer({
            name: `${definition.name}: ${position.path} ${point.role} (${point.relation})`,
            given,
            reason: `a human must decide the expected result at the ${point.role} point (${point.relation}) of ${position.path}`,
            ...withFrom(origin),
          }, origin);
        }
      }
    }
  }

  const positionsByPath = new Map(
    positionsOf(definition.input, { containers: true }).map(position => [trailKey(position.segments), position] as const),
  );
  for (const drawn of implementation === undefined ? [] : guardPartitionsOf(implementation)) {
    const position = positionsByPath.get(trailKey(drawn.segments));
    if (position === undefined) {
      continue;
    }
    for (const item of drawn.classes) {
      const standsIn = [...rows, ...generated].some(row =>
        position.valuesIn(row.given).some(value => value !== undefined && item.contains(value)),
      );
      if (!standsIn && item.witness === undefined) {
        // Owed all the same: no law refutes it, though no value was found (ADR-0130).
        notComposed.push(`${drawn.path} = ${item.name}: no value the schema accepts was found`);
      } else if (!standsIn) {
        const origin = originFor(position);
        offer({
          name: `${definition.name}: ${drawn.path} = ${item.name}`,
          given: position.write(origin, "value", item.witness),
          reason: `a human must decide the expected result for ${drawn.path} at ${item.name}`,
          ...withFrom(origin),
        }, origin);
      }
    }
  }

  const toldComputations = new Set<string>();
  const untold: { readonly computation: string; readonly drawn: GuardBorder; readonly found: { readonly beside: { readonly status: "not told"; readonly another: string }; readonly given?: unknown; readonly deps?: unknown } }[] = [];
  for (const drawn of implementation === undefined ? [] : guardBordersOf(implementation)) {
    const reachedBy = (given: unknown, deps: unknown) =>
      tagOf(definition.input, given) === drawn.origin?.tag
        ? comparisonsReached(implementation!, given, tracedWith(deps)).filter(item => item.rule === drawn.comparison)
        : [];
    const searchNotes = new Map<BorderPoint, string>();
    for (const point of drawn.border.points) {
      if (point.status !== "owed" || point.witness === undefined) {
        continue;
      }
      const standsAt = [...rows, ...generated].some(row =>
        reachedBy(row.given, row.with).some(item => point.contains(drawn.coordinateOf(item))),
      );
      if (standsAt || unmetStatus(pointFeasibility(drawn, point, implementation!, combinations, wayLimit, usableFakes)).status === "no row owed") {
        continue;
      }
      const origin =
        origins.find(given => reachedBy(given, withFrom(given).with).length > 0) ??
        placeholderOf(definition.input);
      const candidates = sidesOf(drawn)
        .map(side => drawn.compose(origin, point.witness, withFrom(origin).with, side))
        .filter(candidate => candidate !== undefined);
      // A row the input takes stands at the point only once the guards before
      // the comparison let it through, which moving another part may not.
      const reaches = (candidate: unknown) =>
        reachedBy(candidate, withFrom(origin).with).some(item => point.contains(drawn.coordinateOf(item)));
      // A comparison on a value the model computes cannot be written, but an input the search ran may reach it at the point.
      const searchedPoint = (): unknown => {
        if (drawn.origin === undefined || (drawn.origin.decision as { readonly expression?: unknown }).expression === undefined) return undefined;
        const hit = searchedWays(implementation!, drawn.origin.tag, drawn.origin.decision, combinations, usableFakes).witnessed
          .find(item => item.comparison.rule === drawn.comparison && point.contains(drawn.coordinateOf(item.comparison)) && definition.input.parse(item.given).success);
        if (hit !== undefined) {
          if (hit.with !== undefined) searchedStandIns.set(hit.given, hit.with);
          return hit.given;
        }
        // None reached the point: step from the runs nearest to it, one
        // numeric field at a time, toward it (Souther 0.5.0's rows beside the
        // nearest ones), and say what was tried where that reaches it neither.
        const tried = searchedWays(implementation!, drawn.origin.tag, drawn.origin.decision, combinations, usableFakes).witnessed
          .filter(item => item.comparison.rule === drawn.comparison && definition.input.parse(item.given).success);
        const stepped = besideTheNearest(definition, drawn, point, tried, (given, deps) => reachedBy(given, deps).map(item => drawn.coordinateOf(item)));
        if (stepped.given !== undefined) {
          if (stepped.with !== undefined) searchedStandIns.set(stepped.given, stepped.with);
          return stepped.given;
        }
        searchNotes.set(point, stepped.tried);
        return undefined;
      };
      const given =
        candidates.find(candidate => definition.input.parse(candidate).success && reaches(candidate)) ??
        askingFakes(drawn.origin?.tag ?? "", drawn.origin?.decision, [
          ...origins.filter(candidate => tagOf(definition.input, candidate) === drawn.origin?.tag),
          ...(drawn.origin === undefined ? [] : [placeholderForOf(definition.input, drawn.origin.tag)]),
        ], reaches) ??
        searchedPoint() ??
        candidates.find(candidate => !definition.input.parse(candidate).success) ??
        candidates.find(candidate => definition.input.parse(candidate).success);
      if (given === undefined) {
        const note = searchNotes.get(point);
        notComposed.push(`${drawn.path} ${point.role} (${point.relation})${askedOf(drawn.segments.flatMap(segment => segment.startsWith(".#local:") ? [segment.slice(1)] : []))}${note === undefined ? "" : ` — ${note}`}`);
      } else {
        offer({
          name: `${definition.name}: ${drawn.path} ${point.role} (${point.relation})`,
          given,
          reason: `a human must decide the expected result at the ${point.role} point (${point.relation}) of ${drawn.path}`,
          ...withFrom(searchedStandIns.has(given) ? given : origin),
        }, origin);
      }
    }
    if (drawn.form === undefined) {
      continue;
    }
    const items = rows.flatMap(row =>
      reachedBy(row.given, row.with).map(comparison => ({ comparison, given: row.given, deps: row.with })),
    );
    const owed = drawn.border.points.filter(point => point.status === "owed");
    const standsAt = (point: BorderPoint) => items.some(item => point.contains(drawn.coordinateOf(item.comparison)));
    const due =
      owed.some(standsAt) &&
      owed.every(
        point =>
          standsAt(point) || unmetStatus(pointFeasibility(drawn, point, implementation!, combinations, wayLimit, usableFakes)).status === "no row owed",
      );
    const found = due ? besideOf(definition, implementation!, drawn, items) : undefined;
    const computation = computationOf(drawn.origin?.tag, drawn.form.parts);
    if (found?.beside.status === "told") toldComputations.add(computation);
    if (found?.beside.status !== "not told") {
      continue;
    }
    untold.push({ computation, drawn, found: found as typeof found & { readonly beside: { readonly status: "not told"; readonly another: string } } });
  }
  // A computation cut at several places owes its weights once (ADR-0124): no
  // row is offered beside a border whose computation another border tells.
  for (const { computation, drawn, found } of untold) {
    if (toldComputations.has(computation)) continue;
    const label = `${drawn.path} line beside (${found.beside.another})`;
    if (found.given === undefined) {
      notComposed.push(label);
    } else {
      offer({
        name: `${definition.name}: ${label}`,
        given: found.given,
        reason: `a human must decide the expected result of the row telling ${drawn.path} from ${found.beside.another}`,
        ...(found.deps === undefined ? withFrom(found.given) : { with: { ...standIns, ...(found.deps as object) } }),
      });
    }
  }

  for (const drawn of invariantPairBordersOf(definition).filter(drawn => !disregardsBorder(definition, drawn))) {
    const under = (given: unknown) => drawn.segments[0] === `@${tagOf(definition.input, given)}`;
    for (const point of drawn.border.points) {
      if (point.status !== "owed" || point.witness === undefined) {
        continue;
      }
      const standsAt = [...rows, ...generated].some(
        row => under(row.given) && point.contains(drawn.coordinateOf({ rule: drawn.comparison, scope: row.given })),
      );
      if (standsAt) {
        continue;
      }
      const origin =
        origins.find(under) ?? placeholderForOf(definition.input, drawn.segments[0]!.slice(1));
      const candidates = sidesOf(drawn)
        .map(side => drawn.compose(origin, point.witness, withFrom(origin).with, side))
        .filter(candidate => candidate !== undefined);
      const given = candidates.find(candidate => definition.input.parse(candidate).success) ?? candidates[0];
      if (given === undefined) {
        notComposed.push(`${drawn.path} ${point.role} (${point.relation})`);
      } else {
        offer({
          name: `${definition.name}: ${drawn.path} ${point.role} (${point.relation})`,
          given,
          reason: `a human must decide the expected result at the ${point.role} point (${point.relation}) of ${drawn.path}`,
          ...withFrom(origin),
        }, origin);
      }
    }
  }

  const plans = plansOf(implementation, combinations, wayLimit);
  for (const [tag, decision] of Object.entries(implementation?.cases ?? {})) {
    if (decision.kind !== "model") {
      continue;
    }
    const wayOf = (given: unknown, deps: unknown) => traceSync(implementation!, given, tracedWith(deps)).way;
    const takes = (given: unknown, deps: unknown, way: Way) => {
      if (way.within !== undefined) {
        return traceSync(implementation!, given, tracedWith(deps)).iterations.some(taken => taken.within === way.within && sameSteps(taken.steps, way.steps));
      }
      const taken = wayOf(given, deps);
      return taken !== undefined && sameSteps(taken.steps, way.steps);
    };
    const { discriminant } = definition.input;
    // Not a lookup by the term's own trail: a term steps through an optional
    // without naming it, so that trail finds whether the field is left out.
    const at = (path: readonly string[]) => {
      const wanted = trailKey([`@${tag}`, ...path.map(key => `.${key}`)]);
      return [...positionsByPath.values()]
        .filter(position => trailKey(position.segments.filter(step => step !== "?")) === wanted)
        .sort((left, right) => right.segments.length - left.segments.length)[0];
    };
    const leftOut = (path: readonly string[]) =>
      positionsByPath.get(trailKey([`@${tag}`, ...path.map(key => `.${key}`)]));
    const placed = (origin: unknown, witnessed: readonly Witness[]): unknown => {
      let given: unknown = origin;
      for (const { path, value } of witnessed) {
        if (path.length === 1 && path[0] === discriminant) {
          continue;
        }
        const position = value === undefined ? leftOut(path) : (at(path) ?? at(path.slice(0, -1)));
        if (position?.kind !== "divided") {
          return undefined;
        }
        given = position.place(given, value === undefined ? "absent" : String(value));
      }
      return given;
    };
    const origins_ = [
      ...origins.filter(given => tagOf(definition.input, given) === tag),
      placeholderForOf(definition.input, tag),
    ];
    const plan = plans.get(decision);
    if (plan?.kind === "too many") {
      notComposed.push(`${decision.id}: not composed (${tooManyWays(wayLimit)})`);
      continue;
    }
    const candidates =
      plan?.kind === "finite"
        ? plan.reached.filter(item => item.tag === tag)
        : (plan?.ways ?? []).map(way => ({ way, witness: undefined }));
    for (const { way, witness } of candidates) {
      if ([...rows, ...generated].some(row => takes(row.given, row.with, way))) {
        continue;
      }
      if (
        witness === undefined &&
        wayFeasibility(way, implementation!, tag, decision, combinations, usableFakes).kind === "infeasible"
      ) {
        continue;
      }
      const taken = (candidate: { readonly given: unknown; readonly origin: unknown } | undefined) =>
        candidate !== undefined && takes(candidate.given, withFrom(candidate.origin).with, way)
          ? candidate
          : undefined;
      const throughFakes = askingFakes(tag, decision, origins_, given => takes(given, withFrom(given).with, way));
      const composed =
        (throughFakes === undefined ? undefined : { given: throughFakes, origin: throughFakes }) ??
        (way.within === undefined ? undefined : composeElement(way)) ??
        taken(searched(way)) ??
        taken(composeForWay(way, tag)) ??
        (options.ways !== true
          ? undefined
          : witness === undefined
            ? taken(composeFromWitnesses(way))
            : composeFromReach(way, witness));
      if (composed !== undefined) {
        offer({
          name: `${definition.name}: ${decision.id} ${describeWay(way)}`,
          given: composed.given,
          reason: `a human must decide the expected result of the way of ${decision.id} (${describeWay(way)})`,
          ...withFrom(composed.origin),
        });
      } else {
        notComposed.push(`${decision.id}: ${describeWay(way)}${askedOf(way.steps.flatMap(step => localRoots(step.distinction)))}`);
      }
    }

    // A way one element takes through an iteration's body: a row whose array
    // holds that one element, taken from what the rows hold or moved into each
    // class of the element's positions.
    function composeElement(way: Way): { readonly given: unknown; readonly origin: unknown } | undefined {
      const values = isIteration(way.within) ? way.within.values : undefined;
      const position = isTerm(values) ? positionData(values) : undefined;
      if (position === undefined || position.measure !== "value" || position.path.some(key => key.startsWith("#"))) return undefined;
      const read = (given: unknown) => position.path.reduce<unknown>((at, key) => (at !== null && typeof at === "object" ? (at as Record<string, unknown>)[key] : undefined), given);
      const held = [...rows, ...generated].flatMap(row => {
        const array = read(row.given);
        return Array.isArray(array) ? array : [];
      });
      const trail = [`@${tag}`, ...position.path.map(key => `.${key}`), "[]"];
      const moved = [...positionsByPath.values()].filter(at => at.kind === "divided" && trailKey(at.segments.slice(0, trail.length)) === trailKey(trail));
      for (const origin of origins_) {
        const candidates = [
          ...held.map(element => writtenArgument(origin, values, [element])),
          ...moved.flatMap(at => at.kind === "divided" ? at.classes.map(name => at.place(writtenArgument(origin, values, held.slice(0, 1)) ?? origin, name)) : []),
        ];
        for (const given of candidates) {
          if (given !== undefined && definition.input.parse(given).success && takes(given, withFrom(origin).with, way)) return { given, origin };
        }
      }
      return undefined;
    }

    // A way through a value the model computes, from an input the search found
    // taking it.
    function searched(way: Way): { readonly given: unknown; readonly origin: unknown } | undefined {
      if (opaqueRead(way, decision).length === 0) return undefined;
      const factored = factoredWitness(way, implementation!, tag, decision, combinations)?.given;
      const found = searchedWitness(way, implementation!, tag, decision, combinations, usableFakes)
        ?? (factored === undefined ? undefined : { given: factored });
      if (found === undefined) return undefined;
      if (found.with !== undefined) searchedStandIns.set(found.given, found.with);
      return { given: found.given, origin: found.given };
    }

    function composeFromReach(
      way: Way,
      witness: ReadonlyMap<string, unknown>,
    ): { readonly given: unknown; readonly origin: unknown } | undefined {
      const witnessed = [...witness].map(([key, value]) => ({ path: JSON.parse(key) as string[], value }));
      for (const origin of origins_) {
        const given = placed(origin, witnessed);
        if (given !== undefined && definition.input.parse(given).success && takes(given, withFrom(origin).with, way)) {
          return { given, origin };
        }
      }
      return undefined;
    }

    function composeFromWitnesses(way: Way): { readonly given: unknown; readonly origin: unknown } | undefined {
      for (const origin of origins_) {
        const witnesses = witnessesOf(way, scopeOf(implementation!, tag, decision as { readonly expression?: unknown }), { discriminant, tag }, combinations);
        if (witnesses === undefined) {
          break;
        }
        for (const witnessed of witnesses) {
          const given = placed(origin, witnessed);
          if (given !== undefined && definition.input.parse(given).success && takes(given, withFrom(origin).with, way)) {
            return { given, origin };
          }
        }
      }
      const searched = domainOf(definition.input, combinations, constantsOf(decision.kind === "model" ? decision.guards.map(guard => guard.condition) : []));
      for (const given of searched.values) {
        if (takes(given, withFrom(given).with, way)) return { given, origin: given };
      }
      return undefined;
    }

    function composeForWay(
      way: Way,
      caseTag: string,
    ): { readonly given: unknown; readonly origin: unknown } | undefined {
      const last = way.steps[way.steps.length - 1];
      if (last === undefined || last.distinction.kind !== "match") {
        return undefined;
      }
      const matched = last.distinction;
      const keys = positionOf(matched.on).path;
      // A match on an enum selects the position itself; one on a sum field's
      // discriminant selects the field holding it.
      const at = (path: readonly string[]) =>
        positionsByPath.get(trailKey([`@${caseTag}`, ...path.map(key => `.${key}`)]));
      const position = at(keys) ?? at(keys.slice(0, -1));
      const origin = origins.find(given =>
        wayOf(given, withFrom(given).with)?.steps.some(step => step.distinction === matched),
      );
      return position?.kind === "divided" && origin !== undefined
        ? { given: position.place(origin, String(last.outcome)), origin }
        : undefined;
    }
  }

  const pairs = pairCoverage(definition, implementation,
    measuredPositionsOf(definition, guardDivided, guardRead, combinations),
    implementation === undefined ? [] : guardPartitionsOf(implementation),
    [...rows, ...generated.map(row => ({ ...row, kind: "example" as const, expect: { kind: "todo" as const, reason: row.reason } }))] as readonly Example<AnyBehavior>[],
    { obligations: positiveLimit("pairs.obligations", options.pairs?.obligations, PAIR_LIMIT), candidates: positiveLimit("pairs.candidates", options.pairs?.candidates, combinations) });
  for (const { obligation, given } of pairs.witnesses) {
    if (generated.some(row => deepEqual(row.given, given))) continue;
    offer({ name: `${definition.name}: ${obligation.positions[0]} = ${obligation.classes[0]} × ${obligation.positions[1]} = ${obligation.classes[1]}`, given,
      reason: "a human must decide the expected result of the combination", ...withFrom(given) });
  }
  notComposed.push(...pairs.measure.notRead, ...pairs.measure.obligations.filter(pair => pair.status === "undecided").map(pair => `${pair.positions.join(" × ")}: ${pair.classes.join(" × ")} (${pair.reason})`));
  if (implementation !== undefined) {
    const walked = walkRowsFor(definition, implementation, answeredRows, row => tracedWith(withFrom(row.given).with), rows, generated);
    for (const { origin, ...row } of walked.rows) offer({ ...row, ...withFrom(origin) });
    notComposed.push(...walked.notComposed);
    for (const { origin, ...row } of suggestedRowsFor(definition, implementation, rows, [...rows.map(row => row.given), ...generated.map(row => row.given)])) {
      generated.push({ ...row, ...withFrom(origin) });
    }
  }
  return { rows: generated, notComposed };
}

// The inputs a called behavior's recorded rows were written with, asked in
// its caller: each call of a dependency declared with its examples
// (`dependency(checkStockExamples)`) has the argument a recorded row asks
// written into a row of the case that makes the call. Such a row owes nothing
// and is marked so; it is offered where no row asks it yet.
function suggestedRowsFor(
  definition: AnyBehavior,
  implementation: AnyImplementation,
  rows: readonly Example<AnyBehavior>[],
  taken: readonly unknown[],
): readonly (GeneratedExample & { readonly origin: unknown })[] {
  const suggested: (GeneratedExample & { readonly origin: unknown })[] = [];
  const seen = [...taken];
  for (const [decision, tags] of decisionsWithCases(implementation)) {
    const expression = decision.kind === "model" ? decision.expression : undefined;
    if (expression === undefined) continue;
    const origins = rows.filter(row => tags.includes(tagOf(definition.input, row.given) ?? ""));
    for (const call of callsIn(expression)) {
      const declared = definition.dependencies[call.dependency] as { readonly injected?: { readonly rows: readonly { readonly name: string; readonly given: unknown }[] } } | undefined;
      for (const recorded of declared?.injected?.rows ?? []) {
        for (const origin of origins) {
          const given = writtenArgument(origin.given, call.input, recorded.given);
          if (given === undefined || !definition.input.parse(given).success || seen.some(other => deepEqual(other, given))) continue;
          seen.push(given);
          suggested.push({
            name: `${definition.name}: ask ${call.dependency}() the input of recorded row "${recorded.name}" with ${describeArgument(call.input)}`,
            given,
            reason: "suggested input (no obligation is unmet)",
            suggested: true,
            origin: origin.given,
          });
          break;
        }
      }
    }
  }
  return suggested;
}

// A row of two or more elements for each fold whose rewrites (ADR-0126) no
// answered row tells apart: the list a fold walks, where it is an input field,
// grown by an element the rows hold, put last and then first, and the row kept
// that tells the most rewrites apart from what the model answers on it.
function walkRowsFor(
  definition: AnyBehavior,
  implementation: AnyImplementation,
  answeredRows: readonly Example<AnyBehavior>[],
  depsOf: (row: Example<AnyBehavior>) => unknown,
  rows: readonly Example<AnyBehavior>[],
  generated: readonly GeneratedExample[],
): { readonly rows: readonly (GeneratedExample & { readonly origin: unknown })[]; readonly notComposed: readonly string[] } {
  const offered: (GeneratedExample & { readonly origin: unknown })[] = [];
  const notComposed: string[] = [];
  const tagOfGiven = (given: unknown) => tagOf(definition.input, given);
  for (const fold of foldsOf(implementation)) {
    if (fold.single) continue;
    const ofCase = answeredRows.filter(row => fold.tags.includes(tagOfGiven(row.given) ?? ""));
    const open = walkRewrites.filter(walk => !ofCase.some(row => {
      const deps = depsOf(row);
      const plain = runWalk(implementation, row.given, deps);
      if (plain.pending || plain.error !== undefined || !answers(definition, row.expect as Expected<AnyBehavior>, plain.actual) || !tookSecond(plain, fold.node)) return false;
      return tells(implementation, fold, walk, row.given, deps, actual => answers(definition, row.expect as Expected<AnyBehavior>, actual)) === true;
    }));
    if (open.length === 0) continue;
    const label = `${fold.decision.id}: ${fold.label}`;
    if (fold.over === undefined) {
      notComposed.push(`${label}: the walked list is not an input field, so no row walking two or more elements is composed`);
      continue;
    }
    const path = fold.over;
    const read = (given: unknown) => path.reduce<unknown>((value, key) => (value !== null && typeof value === "object" ? (value as Record<string, unknown>)[key] : undefined), given);
    const origins = [...ofCase, ...rows.filter(row => isTodo(row.expect) && fold.tags.includes(tagOfGiven(row.given) ?? ""))];
    const pool: unknown[] = [];
    for (const row of rows) {
      const list = read(row.given);
      if (Array.isArray(list)) for (const element of list) if (!pool.some(other => deepEqual(other, element))) pool.push(element);
    }
    let best: { given: unknown; origin: Example<AnyBehavior>; told: number } | undefined;
    search: for (const origin of origins) {
      const held = read(origin.given);
      if (!Array.isArray(held)) continue;
      const list: readonly unknown[] = held;
      // Made one at a time, in the order a list of two is reached, and no more
      // than 64 from each origin: a long list grows into long candidates.
      function* grown(): Generator<unknown[]> {
        if (list.length === 0) {
          for (const first of pool) for (const second of pool) yield [first, second];
          return;
        }
        for (const element of pool) {
          yield [...list, element];
          yield [element, ...list];
        }
      }
      let made = 0;
      for (const candidate of grown()) {
        if (++made > 64) break;
        const given = writtenAt(origin.given, path, candidate);
        if (!definition.input.parse(given).success) continue;
        const deps = depsOf(origin);
        const plain = runWalk(implementation, given, deps);
        if (plain.pending || plain.error !== undefined || !tookSecond(plain, fold.node)) continue;
        const told = open.filter(walk => tells(implementation, fold, walk, given, deps, actual => answers(definition, plain.actual as Expected<AnyBehavior>, actual)) === true).length;
        if (told > (best?.told ?? 0)) best = { given, origin, told };
        if (told === open.length) break search;
      }
    }
    if (best === undefined) {
      notComposed.push(`${label}: no row with two or more elements tells the rewrites (${open.join(", ")}) apart`);
      continue;
    }
    if ([...generated, ...offered].some(row => deepEqual(row.given, best!.given))) continue;
    offered.push({
      name: `${label} walked with two or more elements`,
      given: best.given,
      reason: "a human must decide the expected result of the row checking that each step of the fold reads the answer of the step before",
      origin: best.origin.given,
    });
  }
  return { rows: offered, notComposed };
}

// The input a call's argument reads, as the report writes it, so two calls
// of one dependency asking one recorded row are named apart.
function describeArgument(argument: unknown): string {
  const read: string[] = [];
  const walk = (value: unknown) => {
    if (isTerm(value)) read.push(describeTerm(value));
    else if (value !== null && typeof value === "object") for (const child of Object.values(value)) walk(child);
  };
  walk(argument);
  return read.length === 0 ? "constant" : read.join(", ");
}

function writtenAt(given: unknown, path: readonly string[], value: unknown): unknown {
  if (path.length === 0) return value;
  const [key, ...rest] = path;
  const record = (given ?? {}) as Record<string, unknown>;
  return { ...record, [key!]: writtenAt(record[key!], rest, value) };
}

export interface TestOutcome {
  readonly failures: readonly ExampleFailure[];
  readonly skipped: readonly { readonly name: string; readonly reason: string }[];
}

export type RowEvaluation<B extends AnyBehavior> =
  | { readonly name: string; readonly status: "passed"; readonly actual: Answered<B> }
  | { readonly name: string; readonly status: "failed"; readonly message: string; readonly actual?: unknown }
  | { readonly name: string; readonly status: "skipped"; readonly reason: string };

export async function evaluate<B extends AnyBehavior>(
  exampleSet: ExampleSet<B>,
  name: string,
  subject: NoInfer<ConformanceSubject<B>>,
): Promise<RowEvaluation<B>> {
  taking("evaluate", ["example-set"], EXAMPLE_SET, exampleSet);
  const row = exampleSet.rows.find(row => row.name === name);
  if (row === undefined) {
    throw new SpecificationError(`No example named ${name} in ${exampleSet.behavior.name}`);
  }
  return evaluateRow(exampleSet.behavior, row, subject);
}

async function evaluateRow<B extends AnyBehavior>(
  definition: B,
  row: Example<B>,
  subject: ConformanceSubject<B>,
): Promise<RowEvaluation<B>> {
  const name = row.name;
  if (isTodo(row.expect)) {
    return { name, status: "skipped", reason: row.expect.reason };
  }
  let actual: unknown;
  try {
    const input = definition.input.parse(row.given);
    if (!input.success) {
      throw new SpecificationError(`Example input is invalid: ${input.issues[0]!.message}`);
    }
    const expected = row.expect;
    assertExecution(definition, expected, true);
    if (!isCaseOnly(expected.result)) {
      assertEnsures(definition, row.given, expected.result, "Example");
    }
    const outcome = await runAndCompare(definition, name, input.value as BehaviorInput<B>, expected, async given => {
      const answered = await subject(given);
      actual = definition.effectless === true ? { result: answered, effects: [] } : answered;
      assertExecution(definition, actual, false);
      assertEnsures(definition, row.given, actual.result, "Answer");
      return actual as Execution<BehaviorResult<B>, BehaviorEffect<B>>;
    });
    if (outcome.failure !== undefined) {
      return { name, status: "failed", message: outcome.failure.message, ...(actual === undefined ? {} : { actual: definition.effectless === true ? (actual as Execution<unknown, unknown>).result : actual }) };
    }
    return { name, status: "passed", actual: (definition.effectless === true ? (actual as Execution<unknown, unknown>).result : actual) as Answered<B> };
  } catch (error) {
    return { name, status: "failed", message: error instanceof Error ? error.message : String(error) };
  }
}

function assertExecution(
  definition: AnyBehavior,
  execution: unknown,
  expected: boolean,
): asserts execution is Execution<unknown, unknown> {
  if (typeof execution !== "object" || execution === null ||
      !("result" in execution) || !("effects" in execution) || !Array.isArray(execution.effects)) {
    throw new SpecificationError(`${expected ? "Expected execution" : "Execution"} is invalid: expected result and an effects array`);
  }
  if (expected && isCaseOnly(execution.result)) {
    if (!isVariantsSchema(definition.result) || !definition.result.variantTags.includes(execution.result.case)) {
      throw new SpecificationError("Expected result is invalid: unknown case");
    }
  } else {
    const result = definition.result.parse(execution.result);
    if (!result.success) {
      throw new SpecificationError(`${expected ? "Expected result" : "Result"} is invalid: ${result.issues[0]!.message}`);
    }
  }
  for (const [index, effect] of execution.effects.entries()) {
    const parsed = definition.effects.parse(effect, `$.effects[${index}]`);
    if (!parsed.success) {
      throw new SpecificationError(`${expected ? "Expected effect" : `Effect ${index}`} is invalid: ${parsed.issues[0]!.message}`);
    }
  }
}

function assertEnsures(definition: AnyBehavior, input: unknown, result: unknown, source: string): void {
  const broken = brokenEnsures(definition, input, result);
  if (broken !== undefined) {
    throw new SpecificationError(`${source} breaks ensures ${broken.name}: ${describeRule(broken.rule, "")}`);
  }
}

export async function test<B extends AnyBehavior>(
  exampleSet: ExampleSet<B>,
  subject: NoInfer<ConformanceSubject<B>>,
): Promise<TestOutcome> {
  taking("test", ["example-set"], EXAMPLE_SET, exampleSet);
  const failures: ExampleFailure[] = [];
  const skipped: { name: string; reason: string }[] = [];
  for (const row of exampleSet.rows) {
    const outcome = await evaluateRow(exampleSet.behavior, row, subject);
    if (outcome.status === "failed") {
      failures.push({ name: outcome.name, message: outcome.message });
    } else if (outcome.status === "skipped") {
      skipped.push({ name: outcome.name, reason: outcome.reason });
    }
  }
  return { failures, skipped };
}

interface Pairable {
  readonly path: string;
  readonly classes: readonly string[];
  classify(given: unknown): readonly string[];
}

function pairablesOf(
  positions: readonly Position[],
  guardPartitions: readonly GuardPartition[],
): Pairable[] {
  return positions.flatMap((position): Pairable[] => {
    if (position.kind === "divided") {
      return [
        {
          path: position.path,
          classes: position.classes.filter(name => !position.excluded.includes(name)),
          classify: given => position.classify(given),
        },
      ];
    }
    const drawn = guardPartitions.find(partition =>
      deepEqual(partition.segments, position.segments),
    );
    if (drawn === undefined) {
      return [];
    }
    return [
      {
        path: position.path,
        classes: drawn.classes.map(item => item.name),
        classify: given =>
          position
            .valuesIn(given)
            .flatMap(value =>
              value === undefined
                ? []
                : drawn.classes.filter(item => item.contains(value)).map(item => item.name),
            ),
      },
    ];
  });
}

function countPairs(pairables: readonly Pairable[], givens: readonly unknown[]): PairCount[] {
  const pairs: PairCount[] = [];
  pairables.forEach((left, index) => {
    for (const right of pairables.slice(index + 1)) {
      if (!combine(left.path, right.path)) {
        continue;
      }
      const reached = new Set(
        givens.flatMap(given =>
          left
            .classify(given)
            .flatMap(first => right.classify(given).map(second => `${first}\u0000${second}`)),
        ),
      );
      pairs.push({
        positions: [left.path, right.path],
        reached: reached.size,
        total: left.classes.length * right.classes.length,
      });
    }
  });
  return pairs;
}

function combine(left: string, right: string): boolean {
  if (right.startsWith(`${left}@`) || left.startsWith(`${right}@`)) {
    return false;
  }
  const narrowings = (path: string) =>
    [...path.matchAll(/@([^.@\[\]{}?]+)/g)].map(found => ({
      before: path.slice(0, found.index),
      tag: found[1],
    }));
  const rightNarrowings = narrowings(right);
  return narrowings(left).every(narrowing =>
    rightNarrowings.every(
      other => other.before !== narrowing.before || other.tag === narrowing.tag,
    ),
  );
}

function measureRules(
  implementation: Implementation<AnyBehavior> | undefined,
  met: readonly WayTaken[],
  owed: readonly WayTaken[],
  combinations: number,
  plans: ReadonlyMap<unknown, WayPlan>,
  fakes?: readonly FakeTable[],
): RulesMeasure {
  if (implementation === undefined || implementation.pipeline !== undefined) {
    return { status: "unavailable", reason: "not applicable" };
  }
  if (implementation.external !== undefined) {
    return { status: "unavailable", reason: "not measured", notRead: [implementation.behavior.name] };
  }
  const decided = decisionsWithCases(implementation);
  const notRead = decided.flatMap(([decision]) =>
    decision.kind === "callback" || (decision.kind === "model" && plans.get(decision)?.kind === "too many")
      ? [decision.id]
      : [],
  );
  const took = (taken: readonly WayTaken[], decision: string, way: Way) =>
    taken.some(item => item.decision === decision && item.within === way.within && sameSteps(item.steps, way.steps));
  const rules = decided.flatMap(([decision, tags]) => {
    const plan = plans.get(decision);
    if (decision.kind !== "model" || plan === undefined || plan.kind === "too many") {
      return [];
    }
    const ways = plan.kind === "finite" ? plan.reached.map(item => item.way) : plan.ways;
    return ways.map((way): RuleCoverage => {
      const base = { decision: decision.id, way: describeWay(way) };
      if (took(met, decision.id, way)) {
        return { ...base, status: "met" };
      }
      if (took(owed, decision.id, way)) {
        return { ...base, status: "answer owed" };
      }
      return plan.kind === "finite"
        ? { ...base, status: "gap" }
        : {
            ...base,
            ...unmetStatus(tags.map(tag => wayFeasibility(way, implementation, tag, decision, combinations, fakes))),
          };
    });
  });
  if (notRead.length === 0) {
    return { status: "complete", rules };
  }
  return rules.length === 0
    ? { status: "unavailable", reason: "not measured", notRead }
    : { status: "partial", rules, notRead };
}

function measureArms(
  implementation: Implementation<AnyBehavior> | undefined,
  met: readonly ArmTaken[],
  owed: readonly ArmTaken[],
  combinations: number,
  plans: ReadonlyMap<unknown, WayPlan>,
  fakes?: readonly FakeTable[],
): Measure {
  if (implementation === undefined || implementation.pipeline !== undefined) {
    return { status: "unavailable", reason: "not applicable" };
  }
  if (implementation.external !== undefined) {
    return { status: "unavailable", reason: "not measured", notRead: [implementation.behavior.name] };
  }
  const decided = decisionsWithCases(implementation);
  const notRead = decided.flatMap(([decision]) =>
    decision.kind === "callback" || (decision.kind === "model" && plans.get(decision)?.kind === "too many")
      ? [decision.id]
      : [],
  );
  const took = (taken: readonly ArmTaken[], decision: string, guard: number, arm: string) =>
    taken.some(item => item.decision === decision && item.guard === guard && item.arm === arm);
  const arms = decided.flatMap(([decision, tags]) => {
    const plan = plans.get(decision);
    if (decision.kind !== "model" || plan === undefined || plan.kind === "too many") {
      return [];
    }
    const ways =
      plan.kind === "finite"
        ? plan.reached.map(({ way }) => ({ way, feasibility: { kind: "feasible" } as Feasibility }))
        : tags.flatMap(tag =>
            plan.ways.map(way => ({
              way,
              feasibility: wayFeasibility(way, implementation, tag, decision, combinations, fakes),
            })),
          );
    const through = (index: number, arm: string) =>
      ways.filter(({ way }) =>
        decision.expression !== undefined
          ? way.choices?.some(choice => choice.condition === decision.guards[index]?.condition && choice.outcome === (arm === "holds"))
          : index === decision.guards.length
          ? way.exit === "case" && way.steps[way.steps.length - 1]?.outcome === arm
          : arm === "else"
            ? way.exit === index
            : typeof way.exit !== "number" || way.exit > index,
      );
    const statusOf = (index: number, arm: string): Pick<ArmCoverage, "status" | "reason"> =>
      took(met, decision.id, index, arm)
        ? { status: "met" }
        : took(owed, decision.id, index, arm)
          ? { status: "answer owed" }
          : plan.kind === "finite" && through(index, arm).length === 0
            ? { status: "no row owed", reason: unreached }
            : unmetStatus(through(index, arm).map(item => item.feasibility));
    const guarded = decision.guards.flatMap((candidate, index) =>
      (["holds", "else"] as const).map(
        (arm): ArmCoverage => ({
          decision: decision.id,
          guard: describeRule(candidate.condition),
          arm,
          ...statusOf(index, arm),
        }),
      ),
    );
    const { otherwise } = decision;
    const matched =
      typeof otherwise === "function"
        ? []
        : Object.keys(otherwise.cases).map(
            (arm): ArmCoverage => ({
              decision: decision.id,
              guard: `match ${describeTerm(otherwise.on)}`,
              arm,
              ...statusOf(decision.guards.length, arm),
            }),
          );
    return [...guarded, ...matched];
  });
  if (notRead.length === 0) {
    return { status: "complete", arms };
  }
  return arms.length === 0
    ? { status: "unavailable", reason: "not measured", notRead }
    : { status: "partial", arms, notRead };
}

// Not one entry per case: $default hands one decision to several cases, and
// listing it per case would owe each of its arms once for every case it decides.
function decisionsWithCases(
  implementation: AnyImplementation,
): readonly (readonly [AnyImplementation["cases"][string], readonly string[]])[] {
  const grouped = new Map<AnyImplementation["cases"][string], string[]>();
  for (const [tag, decision] of Object.entries(implementation.cases)) {
    grouped.set(decision, [...(grouped.get(decision) ?? []), tag]);
  }
  return [...grouped];
}

function stagesOf(implementation: AnyImplementation): AnyImplementation[] {
  return implementation.pipeline === undefined
    ? [implementation]
    : implementation.pipeline.flatMap(stagesOf);
}

function todoDecisionsIn(implementation: AnyImplementation | undefined): PendingDecision[] {
  if (implementation === undefined) {
    return [];
  }
  const composed = implementation.pipeline !== undefined;
  return stagesOf(implementation).flatMap(stage =>
    Object.entries(stage.cases).flatMap(([variant, decision]) =>
      decision.kind === "todo"
        ? [{ variant: composed ? `${stage.behavior.name}: ${variant}` : variant, reason: decision.reason }]
        : [],
    ),
  );
}

function openDecisionIn(
  implementation: AnyImplementation,
  error: unknown,
): string | undefined {
  if (!(error instanceof TodoDecision)) {
    return undefined;
  }
  return implementation.pipeline === undefined
    ? error.variant
    : `${error.behavior}: ${error.variant}`;
}

export function externalsIn(implementation: AnyImplementation | undefined): string[] {
  if (implementation === undefined) {
    return [];
  }
  if (implementation.external !== undefined) {
    return [`${implementation.behavior.name}: ${implementation.external.reason}`];
  }
  return implementation.pipeline === undefined
    ? []
    : implementation.pipeline.flatMap(stage => externalsIn(stage));
}

// Inputs of a case run through a decision. `taken` keeps, for each way (or, through
// an iteration, each way one element takes), the first input that takes it with
// the fakes answering the function dependencies and the value dependencies'
// stand-ins it was run with: a row generate can offer. `possible` and `reached`
// are what any input takes and reaches when a dependency may give any answer its
// contract allows (its output schema and its ensures of the argument), and
// `exhaustive` says those runs were every input, stand-in and answer there is,
// so a way none of them takes, or a point none reaches, is one nothing does.
interface Searched {
  readonly taken: readonly { readonly way: WayTaken; readonly given: unknown; readonly with?: unknown }[];
  readonly possible: readonly WayTaken[];
  readonly reached: readonly ComparisonReached[];
  // The comparisons the runs of `taken` reached, each with the input and stand-ins it was run with: a row generate can offer at a border point.
  readonly witnessed: readonly { readonly comparison: ComparisonReached; readonly given: unknown; readonly with?: unknown }[];
  readonly exhaustive: boolean;
}
const searches = new WeakMap<object, Map<string, Searched>>();
const tableIds = new WeakMap<object, number>();
let tableCount = 0;
const IMPOSSIBLE = Symbol("an answer the dependency's contract refuses");
function searchedWays(
  implementation: Implementation<AnyBehavior>,
  tag: string,
  decision: unknown,
  combinations: number,
  fakes: readonly FakeTable[] = [],
): Searched {
  const definition = implementation.behavior;
  // Keyed by the tables themselves, not the array holding them, which every check builds anew.
  if (!tableIds.has(definition)) tableIds.set(definition, ++tableCount);
  const key = `${tableIds.get(definition)}\u0000${tag}\u0000${combinations}\u0000${fakes.map(table => {
    if (!tableIds.has(table)) tableIds.set(table, ++tableCount);
    return tableIds.get(table);
  }).join(",")}`;
  const cached = searches.get(decision as object)?.get(key);
  if (cached !== undefined) return cached;
  const answering = Object.fromEntries(fakes.map(table => [table.dependency, answerFrom(table)]));
  const rules = Object.values(implementation.cases).flatMap(item => item.kind === "model" ? item.guards.map(guard => guard.condition) : []);
  const values = Object.entries(definition.dependencies).filter(([, declared]) => declared.takes === "nothing");
  const expression = (decision as { readonly expression?: unknown }).expression;
  // Only the fields the ways turn on are tried, the rest held at a placeholder,
  // where no invariant of the case relates the two.
  const variant = definition.input.variants[tag] as AnySchema & { readonly shape: Readonly<Record<string, AnySchema>> };
  const turned = expression === undefined ? undefined : fieldsTurnedOn(expression, argumentMatters(definition, variant.shape));
  const caseRules = [...variant.invariants, ...definition.input.invariants];
  const projected = turned !== undefined && caseRules.every(rule => pathsRead(rule).every(path => path.length > 0 && turned.has(path[0]!)))
    ? object(Object.fromEntries(Object.entries(variant.shape).filter(([key]) => turned.has(key)))) as AnySchema
    : undefined;
  const placeholder = placeholderForOf(definition.input, tag) as Record<string, unknown>;
  const inputSchema = projected ?? definition.input as AnySchema;
  const schema = values.length === 0
    ? inputSchema
    : object({ input: inputSchema, deps: object(Object.fromEntries(values.map(([name, declared]) => [name, declared.output as AnySchema]))) }) as AnySchema;
  const raw = domainOf(schema, combinations, constantsOf(rules));
  const filled = (input: unknown) => (projected === undefined ? input : { ...placeholder, ...(input as object), ...taggedFields(definition.input.discriminant, tag, {}) });
  const domain = {
    exhaustive: raw.exhaustive,
    values: raw.values.map(value => (values.length === 0 ? filled(value) : { ...(value as object), input: filled((value as { input: unknown }).input) })),
  };
  const calls = expression === undefined ? [] : callsIn(expression);
  const inputOf = (candidate: unknown) => (values.length === 0 ? candidate : (candidate as { input: unknown }).input);
  const standOf = (candidate: unknown) => (values.length === 0 ? undefined : (candidate as { deps: object }).deps);
  // Each input also asks every call what a fake row asks, where the argument
  // reads the input, so an answer a fake gives is reached.
  const asking = (candidate: unknown): readonly unknown[] => calls.flatMap(call =>
    (fakes.find(table => table.dependency === call.dependency)?.rows ?? []).flatMap(([asked]) => {
      const written = writtenArgument(inputOf(candidate), call.input, asked);
      return written === undefined ? [] : [values.length === 0 ? written : { ...(candidate as object), input: written }];
    }));
  const askingMore = (candidate: unknown): readonly unknown[] =>
    askingTogether(inputOf(candidate), calls, dependency => (fakes.find(table => table.dependency === dependency)?.rows ?? []).map(([asked]) => asked))
      .map(written => (values.length === 0 ? written : { ...(candidate as object), input: written }));
  const candidates = [...domain.values, ...domain.values.flatMap(asking), ...(calls.length < 2 ? [] : domain.values.flatMap(askingMore))].filter(candidate => tagOf(definition.input, inputOf(candidate)) === tag);
  const taken: { way: WayTaken; given: unknown; with?: unknown }[] = [];
  const witnessed: { comparison: ComparisonReached; given: unknown; with?: unknown }[] = [];
  const possible: WayTaken[] = [];
  const reached: ComparisonReached[] = [];
  const note = (ways: WayTaken[], way: WayTaken) => {
    if (!ways.some(item => item.within === way.within && sameSteps(item.steps, way.steps))) ways.push(way);
  };
  for (const candidate of candidates) {
    const traced = traceSync(implementation, inputOf(candidate), { ...answering, ...standOf(candidate) });
    // A run that fails took the way it failed on: a row there shows the failure.
    if (traced.ended !== true && traced.error === undefined) continue;
    for (const comparison of traced.comparisons) {
      witnessed.push({ comparison, given: inputOf(candidate), ...(standOf(candidate) === undefined ? {} : { with: standOf(candidate) }) });
    }
    for (const way of [...(traced.way === undefined ? [] : [traced.way]), ...traced.iterations]) {
      if (!taken.some(item => item.way.within === way.within && sameSteps(item.way.steps, way.steps))) {
        taken.push({ way, given: inputOf(candidate), ...(standOf(candidate) === undefined ? {} : { with: standOf(candidate) }) });
      }
    }
  }
  // Every answer the contract allows: one answer for each dependency called, so
  // the runs are every answer only where each is called at one place, not in an
  // iteration.
  const called = [...new Set(calls.map(call => call.dependency))];
  const answers = called.map(name => {
    const declared = Object.hasOwn(definition.dependencies, name) ? definition.dependencies[name] : undefined;
    const bound = expression === undefined ? undefined : answersOf(expression).find(answer => answer.dependency === name)?.schema;
    if (declared?.takes !== "input") return { values: [], exhaustive: false };
    return domainOf(bound === undefined ? declared.output as AnySchema : answerSchema(declared.output as AnySchema, bound as AnySchema), combinations);
  });
  const once = called.every(name => calls.filter(call => call.dependency === name).length === 1) &&
    (expression === undefined || iterationsOf(expression).every(iteration => callsIn(iteration.body).length === 0));
  let exhaustive = domain.exhaustive && answers.every(answer => answer.exhaustive) && once;
  let budget = combinations;
  const assignments = function* (index: number, chosen: readonly unknown[]): Generator<readonly unknown[]> {
    if (index === answers.length) { yield chosen; return; }
    for (const value of answers[index]!.values) yield* assignments(index + 1, [...chosen, value]);
  };
  search: for (const candidate of domain.values.filter(value => tagOf(definition.input, inputOf(value)) === tag)) {
    for (const assignment of assignments(0, [])) {
      if (--budget < 0) { exhaustive = false; break search; }
      const answer = Object.fromEntries(called.map((name, index) => [name, (argument: unknown) => {
        const declared = definition.dependencies[name]!;
        const injected = declared.takes === "input" ? declared.injected?.behavior : undefined;
        if (injected !== undefined && brokenEnsures(injected as AnyBehavior, argument, assignment[index]) !== undefined) throw IMPOSSIBLE;
        return assignment[index];
      }]));
      const traced = traceSync(implementation, inputOf(candidate), { ...answer, ...standOf(candidate) });
      if (traced.error === IMPOSSIBLE) continue;
      // A run answering a promise was not followed to its end.
      if (traced.ended !== true && traced.error === undefined) { exhaustive = false; continue; }
      for (const way of [...(traced.way === undefined ? [] : [traced.way]), ...traced.iterations]) note(possible, way);
      reached.push(...traced.comparisons);
    }
  }
  for (const item of taken) note(possible, item.way);
  const searched = { taken, possible, reached, witnessed, exhaustive };
  const byTag = searches.get(decision as object) ?? new Map<string, Searched>();
  byTag.set(key, searched);
  searches.set(decision as object, byTag);
  return searched;
}

function searchedWitness(
  way: Way,
  implementation: Implementation<AnyBehavior>,
  tag: string,
  decision: unknown,
  combinations: number,
  fakes?: readonly FakeTable[],
): { readonly given: unknown; readonly with?: unknown } | undefined {
  return searchedWays(implementation, tag, decision, combinations, fakes).taken
    .find(item => item.way.within === way.within && sameSteps(item.way.steps, way.steps));
}

// Inputs written so two or more calls are each asked what one of their fake
// rows asks, the later written over the earlier where they share a field, so a
// way that turns on several dependencies' answers is reached. Asking one call
// is left to the callers; the rows stop at ASKED_TOGETHER_LIMIT.
const ASKED_TOGETHER_LIMIT = 256;
function askingTogether(input: unknown, calls: readonly { readonly dependency: string; readonly input: unknown }[], askedBy: (dependency: string) => readonly unknown[]): readonly unknown[] {
  const found: unknown[] = [];
  let level: readonly { readonly value: unknown; readonly after: number }[] = [{ value: input, after: -1 }];
  for (let size = 1; size <= calls.length && found.length < ASKED_TOGETHER_LIMIT; size++) {
    const next: { value: unknown; after: number }[] = [];
    grow: for (const { value, after } of level) {
      for (let index = after + 1; index < calls.length; index++) {
        for (const asked of askedBy(calls[index]!.dependency)) {
          if (next.length >= ASKED_TOGETHER_LIMIT) break grow;
          const written = writtenArgument(value, calls[index]!.input, asked);
          if (written !== undefined) next.push({ value: written, after: index });
        }
      }
    }
    if (size >= 2) for (const item of next) if (found.length < ASKED_TOGETHER_LIMIT) found.push(item.value);
    level = next;
  }
  return found;
}

// A way through the body of an iteration over a field is taken only by an input
// whose array holds an element, so the way also asks for one.
function withEntry(way: Way, entered: readonly Step[] = []): Way {
  const values = isIteration(way.within) ? way.within.values : undefined;
  const position = isTerm(values) ? positionData(values) : undefined;
  if (position === undefined || position.measure !== "value") return entered.length === 0 ? way : { ...way, steps: [...way.steps, ...entered] };
  const holdsOne: Rule = { kind: "compare", operator: ">=", left: positionTerm(position.path, "length"), right: 1 };
  return { ...way, steps: [...way.steps, ...entered, { distinction: holdsOne, outcome: true }] };
}

// Whether some row could take a way: a way reading a value the model computes
// (`localsOf`'s opaque locals) is settled by running the case's inputs through
// the decision, as far as they are few enough to try.
function wayFeasibility(
  way: Way,
  implementation: Implementation<AnyBehavior>,
  tag: string,
  decision: unknown,
  combinations: number,
  fakes?: readonly FakeTable[],
): Feasibility {
  const settled = way.steps.find(step =>
    step.distinction.kind !== "match" && termPaths(step.distinction).length === 0 && holds(step.distinction, {}) !== step.outcome);
  if (settled !== undefined) return { kind: "infeasible", reason: "a condition that reads no value cannot come out this way" };
  // An iteration entered several ways is reachable where any of them is.
  const entries = (way.entered ?? [[]]).map(entered => {
    const entering = withEntry(way, entered);
    return feasibilityOf(entering, scopeOf(implementation, tag, decision as { readonly expression?: unknown }, entering), undefined, combinations);
  });
  const found = entries.find(item => item.kind === "feasible") ?? entries.find(item => item.kind === "undecided") ?? entries[0]!;
  if (found.kind === "feasible" && way.entryUnlisted === true) return { kind: "undecided", reason: "too many ways into the iteration to check them all" };
  const expression = (decision as { readonly expression?: unknown }).expression;
  if (found.kind !== "feasible" || expression === undefined) return found;
  const read = opaqueRead(way, decision);
  if (read.length === 0) return found;
  const outside = outsideRange(way, implementation, tag, decision);
  if (outside !== undefined) return { kind: "infeasible", reason: outside };
  const searched = searchedWays(implementation, tag, decision, combinations, fakes);
  if (searched.possible.some(item => item.within === way.within && sameSteps(item.steps, way.steps))) return found;
  if (searched.exhaustive) {
    return { kind: "infeasible", reason: "every input value was tried and none takes this way" };
  }
  const factored = factoredSearch(way, implementation, tag, decision, combinations);
  if (factored === "found") return found;
  if (factored === "none") return { kind: "infeasible", reason: "every factor pair whose product is the constant was tried and none takes this way" };
  return { kind: "undecided", reason: `${[...new Set(read.map(localLabel))].join(", ")} is computed by the model, and no input tried takes this way` };
}

// Whether what a dependency is asked may change what a way takes: unless its
// ensures say nothing of the argument and it takes every value the input field
// asked of it may hold.
function argumentMatters(definition: AnyBehavior, shape: Readonly<Record<string, AnySchema>>): (dependency: string, argument: unknown) => boolean {
  const plain = new Set(["string", "boolean", "number", "integer"]);
  return (name, argument) => {
    const declared = Object.hasOwn(definition.dependencies, name) ? definition.dependencies[name] : undefined;
    if (declared?.takes !== "input" || (declared.injected?.behavior.ensures.length ?? 0) > 0) return true;
    const position = isTerm(argument) ? positionData(argument) : undefined;
    if (position === undefined || position.measure !== "value" || position.path.length !== 1 || !Object.hasOwn(shape, position.path[0]!)) return true;
    const field = shape[position.path[0]!]!, taken = declared.input as AnySchema;
    return !(plain.has(field.kind) && field.kind === taken.kind && field.invariants.length === 0 && taken.invariants.length === 0);
  };
}

// What a bind holds, by its local's name.
function boundValueOf(template: unknown, name: string): unknown {
  const node = nodeOf(template);
  if (node?.kind === "bind" && node.name === name) return node.value;
  for (const child of childrenOf(template)) {
    const found = boundValueOf(child, name);
    if (found !== undefined) return found;
  }
  return undefined;
}

// A step comparing a computed sum, difference or product with a constant, where
// the bounds of what it reads leave it no value that takes the step's outcome
// (two inputs of at least 2 never multiply to less than 4): why, or undefined.
function outsideRange(way: Way, implementation: Implementation<AnyBehavior>, tag: string, decision: unknown): string | undefined {
  const expression = (decision as { readonly expression?: unknown }).expression;
  if (expression === undefined) return undefined;
  const scope = scopeOf(implementation, tag, decision as { readonly expression?: unknown }, way);
  for (const step of way.steps) {
    const rule = step.distinction;
    if (rule.kind !== "compare" || typeof step.outcome !== "boolean") continue;
    const [term, constant, operator] = isTerm(rule.left) && !isTerm(rule.right)
      ? [rule.left, rule.right, rule.operator]
      : isTerm(rule.right) && !isTerm(rule.left) ? [rule.right, rule.left, mirroredOperator(rule.operator)] : [undefined, undefined, rule.operator];
    const position = term === undefined ? undefined : positionData(term as Term<unknown>);
    if (position === undefined || position.measure !== "value" || position.path.length !== 1) continue;
    const value = boundValueOf(expression, position.path[0]!);
    if (value === undefined) continue;
    const range = rangeOf(value, scope, way.steps.filter(other => other !== step) as never);
    let bound: Rational;
    try { bound = fractionOf(constant as number); } catch { continue; }
    if (range === undefined) continue;
    const meets = (holdsIt: boolean) => {
      const wanted = holdsIt ? operator : negated[operator];
      const { low, high } = range;
      switch (wanted) {
        case "<": return low.comparedTo(bound) < 0;
        case "<=": return low.comparedTo(bound) <= 0;
        case ">": return high.comparedTo(bound) > 0;
        case ">=": return high.comparedTo(bound) >= 0;
        case "==": return low.comparedTo(bound) <= 0 && high.comparedTo(bound) >= 0;
        case "!=": return !(low.comparedTo(bound) === 0 && high.comparedTo(bound) === 0);
      }
    };
    if (!meets(step.outcome)) {
      return `cannot come out this way within the range ${localLabel(position.path[0]!)} can take (${String(range.low)} to ${String(range.high)})`;
    }
  }
  return undefined;
}

const negated: Readonly<Record<string, "<" | "<=" | ">" | ">=" | "==" | "!=">> = { "<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "==" };
function mirroredOperator(operator: "<" | "<=" | ">" | ">=" | "==" | "!="): "<" | "<=" | ">" | ">=" | "==" | "!=" {
  return ({ "<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!=" } as const)[operator];
}

// A way whose step holds that a product of two integer inputs equals a whole
// number N other than 0 is taken only by inputs whose two factors are a
// divisor pair of N. Those pairs, with every value of the other fields the ways
// turn on, are every input that could take it: "found" where one does, "none"
// where none does and the rest were all tried, undefined where it cannot tell.
const FACTOR_LIMIT = 10 ** 12;
function factoredSearch(way: Way, implementation: Implementation<AnyBehavior>, tag: string, decision: unknown, combinations: number): "found" | "none" | undefined {
  const found = factoredWitness(way, implementation, tag, decision, combinations);
  return found === undefined ? undefined : found.given !== undefined ? "found" : found.exhaustive ? "none" : undefined;
}
function factoredWitness(way: Way, implementation: Implementation<AnyBehavior>, tag: string, decision: unknown, combinations: number): { readonly given?: unknown; readonly exhaustive: boolean } | undefined {
  const expression = (decision as { readonly expression?: unknown }).expression;
  const definition = implementation.behavior;
  if (expression === undefined || Object.keys(definition.dependencies).length > 0) return undefined;
  for (const step of way.steps) {
    const rule = step.distinction;
    if (rule.kind !== "compare" || step.outcome !== (rule.operator === "==") || (rule.operator !== "==" && rule.operator !== "!=")) continue;
    const [term, constant] = isTerm(rule.left) ? [rule.left, rule.right] : [rule.right, rule.left];
    const position = isTerm(term) ? positionData(term as Term<unknown>) : undefined;
    if (position === undefined || position.measure !== "value" || position.path.length !== 1 || typeof constant !== "number" || !Number.isSafeInteger(constant) || constant === 0 || Math.abs(constant) > FACTOR_LIMIT) continue;
    const product = nodeOf(boundValueOf(expression, position.path[0]!));
    if (product?.kind !== "operation" || product.operator !== "multiply") continue;
    const [first, second] = [product.left, product.right].map(side => (isTerm(side) ? positionData(side as Term<unknown>) : undefined));
    const variant = definition.input.variants[tag] as AnySchema & { readonly shape: Readonly<Record<string, AnySchema>> };
    if (first === undefined || second === undefined || first.path.length !== 1 || second.path.length !== 1 || first.path[0] === second.path[0]) continue;
    if ([first, second].some(side => side.measure !== "value" || variant.shape[side.path[0]!]?.kind !== "integer")) continue;
    const divisors: number[] = [];
    for (let d = 1; d * d <= Math.abs(constant); d++) {
      if (constant % d === 0) divisors.push(d, -d, constant / d, -constant / d);
    }
    const pairs = [...new Set(divisors)].map(d => [d, constant / d] as const);
    const turned = fieldsTurnedOn(expression, argumentMatters(definition, variant.shape));
    const others = Object.fromEntries(Object.entries(variant.shape).filter(([key]) => (turned === undefined || turned.has(key)) && key !== first.path[0] && key !== second.path[0]));
    const caseRules = [...variant.invariants, ...definition.input.invariants];
    const separate = turned !== undefined && caseRules.every(rule => pathsRead(rule).every(path => path.length > 0 && turned.has(path[0]!)));
    const rest = domainOf(object(others) as AnySchema, combinations);
    const placeholder = placeholderForOf(definition.input, tag) as Record<string, unknown>;
    let tried = 0;
    let refused = false;
    for (const [a, b] of pairs) {
      for (const other of rest.values) {
        if (++tried > combinations) return { exhaustive: false };
        const given = { ...placeholder, ...(other as object), [first.path[0]!]: a, [second.path[0]!]: b, ...taggedFields(definition.input.discriminant, tag, {}) };
        if (!definition.input.parse(given).success) {
          // A pair a factor's own bounds refuse is no input. One they take, in an input refused for what else it holds, may be refused only by the placeholder: the search then proves nothing.
          if (variant.shape[first.path[0]!]!.parse(a).success && variant.shape[second.path[0]!]!.parse(b).success) refused = true;
          continue;
        }
        const traced = traceSync(implementation, given);
        if ([...(traced.way === undefined ? [] : [traced.way]), ...traced.iterations].some(taken => taken.within === way.within && sameSteps(taken.steps, way.steps))) return { given, exhaustive: true };
      }
    }
    return { exhaustive: rest.exhaustive && separate && !refused };
  }
  return undefined;
}

// The values a way reads that the model computes and no expression of the input
// stands for.
function opaqueRead(way: Way, decision: unknown): readonly string[] {
  const expression = (decision as { readonly expression?: unknown }).expression;
  if (expression === undefined) return [];
  const opaque = new Set(localsOf(expression).filter(local => local.opaque).map(local => local.name));
  return way.steps.flatMap(step => step.distinction.kind === "match" ? [] : localRoots(step.distinction)).filter(name => opaque.has(name));
}

function unmetStatus(
  feasibilities: readonly Feasibility[],
): { readonly status: "gap" | "no row owed" | "undecided"; readonly reason?: string } {
  if (feasibilities.length === 0 || feasibilities.some(item => item.kind === "feasible")) {
    return { status: "gap" };
  }
  const undecided = feasibilities.find(item => item.kind === "undecided");
  if (undecided !== undefined) {
    return { status: "undecided", reason: undecided.reason };
  }
  return { status: "no row owed", reason: (feasibilities[0] as { readonly reason: string }).reason };
}

// The rows beside the runs nearest to a point on a computed value: from each
// of the three runs whose value came nearest, one numeric field of the input
// is moved by one, two, ten or a hundred either way, and the move that brings
// the value nearest is kept, until the point is reached or no move brings it
// nearer. Where none reaches it, what was tried is said: that is no proof the
// point is unreachable.
function besideTheNearest(
  definition: AnyBehavior,
  drawn: GuardBorder,
  point: BorderPoint,
  runs: readonly { readonly given: unknown; readonly with?: unknown }[],
  coordinates: (given: unknown, deps: unknown) => readonly unknown[],
): { readonly given?: unknown; readonly with?: unknown; readonly tried: string } {
  const target = numeric(point.witness);
  if (target === undefined || runs.length === 0) return { tried: `tried ${runs.length} runs; none reached the point` };
  const distance = (given: unknown, deps: unknown): number | undefined => {
    const values = coordinates(given, deps).map(numeric).filter((value): value is number => value !== undefined);
    return values.length === 0 ? undefined : Math.min(...values.map(value => Math.abs(value - target)));
  };
  const variant = definition.input.variants[drawn.origin?.tag ?? ""] as { readonly shape?: Readonly<Record<string, AnySchema>> } | undefined;
  // Every integer, number and int64 leaf of the case, nested objects included.
  const fields: (readonly string[])[] = [];
  const numericLeaves = (schema: AnySchema | undefined, path: readonly string[]) => {
    if (schema === undefined) return;
    if (schema.kind === "integer" || schema.kind === "number" || schema.kind === "int64") fields.push(path);
    else if (schema.kind === "object") for (const [key, field] of Object.entries((schema as unknown as { readonly shape: Readonly<Record<string, AnySchema>> }).shape)) numericLeaves(field, [...path, key]);
  };
  numericLeaves(variant as AnySchema | undefined, []);
  const readAt = (given: unknown, path: readonly string[]) => path.reduce<unknown>((value, key) => (value !== null && typeof value === "object" ? (value as Record<string, unknown>)[key] : undefined), given);
  const scored = runs
    .map(run => ({ ...run, distance: distance(run.given, run.with) }))
    .filter((run): run is typeof run & { distance: number } => run.distance !== undefined)
    .sort((a, b) => a.distance - b.distance);
  let nearest = scored[0]?.distance;
  let steps = 0;
  for (const start of scored.slice(0, 3)) {
    let current = start;
    for (let round = 0; round < 64 && current.distance > 0; round++) {
      let best: typeof current | undefined;
      for (const field of fields) {
        for (const by of [1, -1, 2, -2, 10, -10, 100, -100]) {
          const value = readAt(current.given, field);
          if (typeof value !== "number" && typeof value !== "bigint") continue;
          const given = writtenAt(current.given, field, typeof value === "bigint" ? value + BigInt(by) : value + by);
          if (!definition.input.parse(given).success) continue;
          steps++;
          if (coordinates(given, current.with).some(reached => point.contains(reached))) {
            return { given, ...(current.with === undefined ? {} : { with: current.with }), tried: "" };
          }
          const moved = distance(given, current.with);
          if (moved !== undefined && moved < (best?.distance ?? current.distance)) best = { ...current, given, distance: moved };
        }
      }
      if (best === undefined) break;
      current = best;
      nearest = Math.min(nearest ?? current.distance, current.distance);
    }
    if (current.distance === 0 && coordinates(current.given, current.with).some(value => point.contains(value))) {
      return { given: current.given, ...(current.with === undefined ? {} : { with: current.with }), tried: "" };
    }
  }
  return { tried: `tried ${runs.length} runs and ${steps} neighbouring rows from the nearest; none reached the point${nearest === undefined ? "" : ` (the nearest difference was ${nearest})`}` };
}

function numeric(value: unknown): number | undefined {
  if (typeof value === "number") return value;
  if (typeof value === "bigint") return Number(value);
  if (isDecimal(value)) return value.toNumber();
  return undefined;
}

// A computation cut at several places owes its weights once (ADR-0124): a
// border of it the rows tell from the lines beside it tells the computation's
// weights, so another border of the same computation is told through it.
function toldOnce(borders: readonly BorderCoverage[], drawn: readonly GuardBorder[]): readonly BorderCoverage[] {
  const keyOf = (index: number) => {
    const form = drawn[index]!.form;
    return form === undefined ? undefined : computationOf(drawn[index]!.origin?.tag, form.parts);
  };
  const told = new Map<string, string>();
  borders.forEach((border, index) => {
    const key = keyOf(index);
    if (key !== undefined && border.beside?.status === "told" && border.beside.through === undefined && !told.has(key)) told.set(key, border.rule);
  });
  return borders.map((border, index) => {
    const key = keyOf(index);
    const through = key === undefined ? undefined : told.get(key);
    return through !== undefined && border.beside?.status === "not told" ? { ...border, beside: { status: "told", through } } : border;
  });
}

function besideOf(
  definition: AnyBehavior,
  implementation: Implementation<AnyBehavior>,
  drawn: GuardBorder,
  reachedIt: readonly { readonly comparison: ComparisonReached; readonly given: unknown; readonly deps: unknown }[],
): { readonly beside: Beside; readonly given?: unknown; readonly deps?: unknown } {
  const parts = [...drawn.form!.parts].sort((left, right) =>
    left.path < right.path ? -1 : left.path > right.path ? 1 : 0,
  );
  const rows = reachedIt.filter(item => drawn.coordinateOf(item.comparison) !== undefined).flatMap(item => {
    const values = parts.map(part => part.valueOf(item.comparison.scope));
    return values.every(value => value !== undefined)
      ? [{ values, kept: holds(drawn.comparison, item.comparison.scope), given: item.given, deps: item.deps }]
      : [];
  });
  const kept = rows.filter(row => row.kept).map(row => row.values);
  if (kept.length === 0) {
    return { beside: { status: "undecided", reason: allOnOneSide } };
  }
  const keptBelow = drawn.comparison.operator === "<" || drawn.comparison.operator === "<=";
  const line = lineTheRowsAllow(
    parts.map(part => part.coefficient),
    keptBelow,
    kept,
    rows.filter(row => !row.kept).map(row => row.values),
  );
  if (line === undefined) {
    return { beside: { status: "told" } };
  }
  const others = (drawn.origin?.decision.guards ?? []).filter(guard => !mentions(guard.condition, drawn.comparison));
  const shown = partingsOf(parts.map(part => part.coefficient), line, keptBelow, rows)
    .flatMap(parting => {
      const given = parts.reduce<unknown>(
        (written, part, index) => (written === undefined ? undefined : part.write(written, parting.values[index]!)),
        rows[parting.from]!.given,
      );
      const deps = rows[parting.from]!.deps;
      // Writing one part can move another that reads the same field, as
      // `length($.code)` and `length(trim($.code))` both read $.code, so the
      // row is kept only where it reaches the comparison at the parting itself.
      const reaches =
        given !== undefined &&
        definition.input.parse(given).success &&
        comparisonsReached(implementation, given, deps).some(
          item =>
            item.rule === drawn.comparison &&
            drawn.coordinateOf(item) !== undefined &&
            parts.every((part, index) => part.valueOf(item.scope) === parting.values[index]),
        );
      if (!reaches) {
        return [];
      }
      const visible = others.every(guard => holds(guard.condition, withDeps(given, deps)));
      return [{ parting, given, rank: [visible ? 0 : 1, Math.abs(parting.steps)] as const }];
    })
    .reduce<{ parting: Parting; given: unknown; rank: readonly [number, number] } | undefined>(
      (best, candidate) =>
        best === undefined ||
        candidate.rank[0] < best.rank[0] ||
        (candidate.rank[0] === best.rank[0] && candidate.rank[1] < best.rank[1])
          ? candidate
          : best,
      undefined,
    );
  const another = spelled(parts.map(part => part.path), line);
  return shown === undefined
    ? { beside: { status: "not told", another } }
    : {
        beside: {
          status: "not told",
          another,
          input: parts.map((part, index) => `${part.path} = ${shown.parting.values[index]}`).join(", "),
        },
        given: shown.given,
        deps: rows[shown.parting.from]!.deps,
      };
}

function sidesOf(drawn: GuardBorder): readonly number[] {
  return Array.from({ length: drawn.sides ?? 2 }, (_, side) => side);
}

function mentions(rule: Rule, target: Rule): boolean {
  if (rule === target) {
    return true;
  }
  switch (rule.kind) {
    case "and":
    case "or":
      return rule.rules.some(part => mentions(part, target));
    case "not":
      return mentions(rule.rule, target);
    case "all":
    case "any":
      return mentions(rule.each, target);
    default:
      return false;
  }
}

// Whether some row could stand at a guard border point. A comparison reading a
// value the model computes is settled by the search's runs: one reaching it at
// the point makes it feasible, and runs of every input and answer none of which
// do make it infeasible.
function pointFeasibility(
  drawn: GuardBorder,
  point: BorderPoint,
  implementation: Implementation<AnyBehavior>,
  combinations: number,
  wayLimit: number,
  fakes: readonly FakeTable[],
): readonly Feasibility[] {
  const origin = drawn.origin;
  const expression = (origin?.decision as { readonly expression?: unknown } | undefined)?.expression;
  if (origin === undefined || expression === undefined) return reachOf(drawn, point, combinations, wayLimit);
  const opaque = new Set(localsOf(expression).filter(local => local.opaque).map(local => local.name));
  const read = localRoots(drawn.comparison).filter(name => opaque.has(name));
  if (read.length === 0) return reachOf(drawn, point, combinations, wayLimit);
  const searched = searchedWays(implementation, origin.tag, origin.decision, combinations, fakes);
  if ([...searched.reached, ...searched.witnessed.map(item => item.comparison)].some(item => item.rule === drawn.comparison && point.contains(drawn.coordinateOf(item)))) return [{ kind: "feasible" }];
  if (searched.exhaustive) return [{ kind: "infeasible", reason: "every input and dependency answer was tried and none reaches this point" }];
  return [{ kind: "undecided", reason: `${[...new Set(read.map(localLabel))].join(", ")} is computed by the model, and no input tried reaches this point` }];
}

function reachOf(
  drawn: GuardBorder,
  point: BorderPoint,
  combinations: number,
  wayLimit: number,
): readonly Feasibility[] {
  const normalized = normalize(drawn.comparison);
  const { left, right } = drawn.comparison;
  if (drawn.origin === undefined || point.region === undefined) {
    return [{ kind: "feasible" }];
  }
  const { decision, scope } = drawn.origin;
  let placement: Placement;
  if (normalized !== undefined) {
    const term = (isTerm(left) ? left : right) as Term<unknown>;
    placement = { path: positionOf(term).path, measure: normalized.measure, ...point.region };
  } else if (
    isTerm(left) &&
    isTerm(right) &&
    positionData(left as Term<unknown>) !== undefined &&
    positionData(right as Term<unknown>) !== undefined
  ) {
    const side = (term: Term<unknown>) => ({ path: positionOf(term).path, measure: positionOf(term).measure });
    placement = { between: [side(left as Term<unknown>), side(right as Term<unknown>)], ...point.region };
  } else if ([left, right].some(operand => isTerm(operand))) {
    placement = { form: differenceOf(drawn.comparison), ...point.region };
  } else {
    return [{ kind: "feasible" }];
  }
  const prefixes: (readonly Way["steps"][number][])[] = [];
  let unlisted = false;
  let followed = 0;
  for (const way of eachWayOf(decision, wayLimit >= UNLIMITED_WAYS ? Infinity : WAY_LIMIT)) {
    followed += 1;
    if (followed > wayLimit) {
      return [{ kind: "undecided", reason: tooManyWays(wayLimit) }];
    }
    const index = way.steps.findIndex(step => step.distinction === drawn.comparison);
    if (index !== -1) {
      // A comparison in an iteration's body is reached only through the iteration, entered and over an array that holds an element.
      for (const entered of way.entered ?? [[]]) {
        prefixes.push([...way.steps.slice(0, index), ...withEntry(way, entered).steps.slice(way.steps.length)]);
        if (way.entryUnlisted === true) unlisted = true;
      }
    }
  }
  // A row at the border is of the case it is drawn under.
  const inCases: readonly Step[] = (drawn.cases ?? []).map(item => ({
    distinction: { kind: "compare", operator: "==", left: positionTerm([...item.at, item.discriminant], "value"), right: item.tag } as Step["distinction"],
    outcome: true,
  }));
  return prefixes.length === 0
    ? [{ kind: "feasible" }]
    : prefixes.map(steps => feasibilityOf({ steps: [...steps, ...inCases] }, scope, placement, combinations))
      .map((found): Feasibility => unlisted && found.kind === "feasible" ? { kind: "undecided", reason: "too many ways into the iteration to check them all" } : found);
}

function scopeOf(
  implementation: Implementation<AnyBehavior>,
  tag: string,
  decision?: { readonly expression?: unknown },
  way?: Way,
): AnySchema {
  const scope = feasibilityScope(implementation.behavior, tag, decision, way?.steps ?? []);
  return way === undefined ? scope : settledBy(scope, way.steps);
}

// The scope with each sum field the way settles to one case read as that case,
// so a field of the case is read with the kind it has there.
function settledBy(scope: AnySchema, steps: Way["steps"], path: readonly string[] = []): AnySchema {
  if (scope.kind !== "object") return scope;
  const { shape } = scope as unknown as { readonly shape: Readonly<Record<string, AnySchema>> };
  let changed = false;
  const settled = Object.fromEntries(Object.entries(shape).map(([key, field]: [string, AnySchema]) => {
    const at = [...path, key];
    const tag = isVariantsSchema(field) ? selectedTag(field, at, steps) : undefined;
    const next = tag === undefined ? settledBy(field, steps, at) : settledBy(taggedCase(field as AnyVariantsSchema, tag), steps, at);
    if (next !== field) changed = true;
    return [key, next];
  }));
  return changed ? ({ ...scope, shape: settled } as AnySchema) : scope;
}

function coverage(
  all: readonly string[],
  covered: ReadonlySet<string>,
  excluded: readonly string[] = [],
): Coverage {
  const counted = all.filter(value => !excluded.includes(value));
  return {
    covered: counted.filter(value => covered.has(value)),
    missing: counted.filter(value => !covered.has(value)),
    excluded: all.filter(value => excluded.includes(value)),
    total: counted.length,
  };
}

function disregardsBorder(definition: AnyBehavior, drawn: GuardBorder): boolean {
  return [drawn.segments, ...(drawn.reads ?? [])].some(segments => isDisregarded(definition, { segments }));
}

function isDisregarded(definition: AnyBehavior, position: Pick<Position, "segments">): boolean {
  return Object.entries(definition.disregards).some(([tag, paths]) =>
    paths.some(keys => isUnder(position, [`@${tag}`, ...keys.map(key => `.${key}`)])),
  );
}

// A term steps through an optional or a nested case without naming it, so the
// markers for those are left out before its keys are compared with a position's.
// Positions are keyed by their segments, not their rendered path, since a key
// holding "." renders the same as the nested path it spells.
function trailKey(segments: readonly string[]): string {
  return JSON.stringify(segments);
}

function isUnder(position: Pick<Position, "segments">, prefix: readonly string[]): boolean {
  const named = namedSegments(position);
  return prefix.every((segment, index) => named[index] === segment);
}

// An element name maps to its trail, or to undefined when the quantifier ranges
// over something other than the input, such as a value dependency.
function segmentsRead(
  rule: Rule,
  root: readonly string[],
  elements: ReadonlyMap<string, readonly string[] | undefined>,
): (readonly string[])[] {
  const trailsOf = (term: unknown): (readonly string[])[] =>
    isTerm(term)
      ? termPaths({ kind: "compare", operator: "==", left: term, right: 0 }).flatMap(path => {
          const trail = trailAt(path);
          return trail === undefined ? [] : [trail];
        })
      : [];
  const trailOf = (term: unknown): readonly string[] | undefined =>
    isTerm(term) ? trailAt(positionOf(term as Term<unknown>).path) : undefined;
  const trailAt = (path: readonly string[]): readonly string[] | undefined => {
    const [head, ...rest] = path;
    if (head === undefined || head === DEPS) {
      return undefined;
    }
    if (elements.has(head)) {
      const base = elements.get(head);
      return base === undefined ? undefined : [...base, ...rest.map(key => `.${key}`)];
    }
    return [...root, `.${head}`, ...rest.map(key => `.${key}`)];
  };
  switch (rule.kind) {
    case "compare":
      return [rule.left, rule.right].flatMap(trailsOf);
    case "relation":
      return [rule.subject, rule.other].flatMap(trailsOf);
    case "all":
    case "any": {
      const of = trailOf(rule.of);
      const inner = segmentsRead(
        rule.each,
        root,
        new Map([...elements, [rule.element, of === undefined ? undefined : [...of, "[]"]]]),
      );
      return of === undefined ? inner : [of, ...inner];
    }
    case "and":
    case "or":
      return rule.rules.flatMap(inner => segmentsRead(inner, root, elements));
    case "not":
      return segmentsRead(rule.rule, root, elements);
  }
}

function guardReadSegmentsOf(implementation: AnyImplementation | undefined): readonly (readonly string[])[] {
  if (implementation === undefined) {
    return [];
  }
  return Object.entries(implementation.cases).flatMap(([tag, decision]) => {
    if (decision.kind !== "model") {
      return [];
    }
    const root = [`@${tag}`];
    const matched =
      typeof decision.otherwise === "function"
        ? []
        : [[...root, ...positionOf(decision.otherwise.on).path.map(key => `.${key}`)]];
    return [...decision.guards.flatMap(item => segmentsRead(item.condition, root, new Map())), ...matched];
  });
}

function namedSegments(position: Pick<Position, "segments">): readonly string[] {
  const [inputCase, ...rest] = position.segments;
  return [inputCase!, ...rest.filter(segment => segment !== "?" && !segment.startsWith("@"))];
}

// A disregarded position a guard reads is kept rather than dropped, since the
// guard's classes are attached to it; only what its type and invariants owe goes.
function measuredPositionsOf(
  definition: AnyBehavior,
  guardDivided: ReadonlySet<string> = new Set(),
  guardRead: readonly (readonly string[])[] = [],
  combinations: number = FEASIBILITY_COMBINATION_LIMIT,
): readonly Position[] {
  return withDividedContainers(definition.input, guardDivided).map(position => withJointExclusions(definition, position, combinations)).flatMap((position): Position[] => {
    if (!isDisregarded(definition, position)) {
      return [position];
    }
    const named = namedSegments(position);
    if (guardRead.some(trail => named.every((segment, index) => trail[index] === segment))) {
      return [{ ...position, borders: [] }];
    }
    if (!guardDivided.has(trailKey(position.segments))) {
      return [];
    }
    return [
      position.kind === "divided"
        ? { ...position, classes: [], excluded: [], borders: [] }
        : { ...position, borders: [] },
    ];
  });
}

// The positions of an input, with a record or an array a guard's relation
// divides as a container (ADR-0129), which is no position otherwise.
function withDividedContainers(input: AnyVariantsSchema, guardDivided: ReadonlySet<string>): readonly Position[] {
  const plain = positionsOf(input);
  const known = new Set(plain.map(position => trailKey(position.segments)));
  const containers = positionsOf(input, { containers: true }).filter(position => !known.has(trailKey(position.segments)) && guardDivided.has(trailKey(position.segments)));
  return [...plain, ...containers];
}

const DISREGARD_COMBINATION_LIMIT = 255;
// Not the combinations alone: moves are tried before a combination is known to
// be one the input can hold, so the candidates tried that way are bounded too.
const DISREGARD_CANDIDATE_LIMIT = 4096;

export function positiveLimit(name: string, given: number | undefined, fallback: number): number {
  if (given === undefined) {
    return fallback;
  }
  if (!Number.isSafeInteger(given) || given <= 0) {
    throw new SpecificationError(`${name} must be a positive integer, but was ${given}`);
  }
  return given;
}

interface DisregardMove {
  readonly label: string;
  apply(given: unknown): unknown;
  reached(varied: unknown): boolean;
}

type DisregardCheck =
  | { readonly kind: "held" }
  | { readonly kind: "broken"; readonly failure: ExampleFailure }
  | { readonly kind: "not checked"; readonly incompleteness: Incompleteness };

async function disregardBroken(
  implementation: AnyImplementation,
  row: Example<AnyBehavior>,
  answered: unknown,
  standIns: unknown,
  limits: { readonly combinations: number; readonly candidates: number },
): Promise<DisregardCheck> {
  const definition = implementation.behavior;
  const tag = tagOf(definition.input, row.given);
  const kept = positionsOf(definition.input).filter(
    position => isUnder(position, [`@${tag}`]) && !isDisregarded(definition, position),
  );
  const readKept = (given: unknown) =>
    kept.map(position => [
      position.kind === "divided" ? position.classify(given) : [],
      position.borders.map(border => coordinatesIn(position, border.measure, given)),
    ]);
  const keptOriginally = readKept(row.given);
  const axes = positionsOf(definition.input).flatMap(position => {
    if (!isUnder(position, [`@${tag}`]) || !isDisregarded(definition, position)) {
      return [];
    }
    return position.instancesIn(row.given).flatMap(instance => {
      const classes = position.kind === "divided" ? position : undefined;
      const located = instance as DividedInstance;
      const classified = (given: unknown) => (classes === undefined ? [] : located.classify(given));
      const taken = classified(row.given);
      const coordinates = (given: unknown) =>
        position.borders.map(border => coordinatesIn(instance, border.measure, given));
      const original = coordinates(row.given);
      const classMoves: DisregardMove[] =
        classes === undefined
          ? []
          : classes.classes
              .filter(className => !taken.includes(className) && !classes.excluded.includes(className))
              .map(className => ({
                label: className,
                apply: given => located.place(given, className),
                reached: varied => located.classify(varied).includes(className),
              }));
      const pointMoves: DisregardMove[] = position.borders.flatMap((border, index) =>
        border.points.flatMap(point =>
          point.status !== "owed" ||
          point.witness === undefined ||
          original[index]!.some(value => point.contains(value))
            ? []
            : [
                {
                  label: `${point.role} (${point.relation})`,
                  apply: (given: unknown) => instance.write(given, border.measure, point.witness),
                  reached: (varied: unknown) =>
                    coordinatesIn(instance, border.measure, varied).some(value => point.contains(value)),
                },
              ],
        ),
      );
      const moves = [...classMoves, ...pointMoves];
      return moves.length === 0
        ? []
        : [
            {
              path: instance.path,
              moves,
              unmoved: (varied: unknown) =>
                (deepEqual(classified(varied), taken) &&
                  deepEqual(coordinates(varied), original)) ||
                (classified(varied).length === 0 && coordinates(varied).every(values => values.length === 0)),
            },
          ];
    });
  });
  const candidates = axes.reduce((total, axis) => total * (axis.moves.length + 1), 1) - 1;
  if (candidates > limits.candidates) {
    return {
      kind: "not checked",
      incompleteness: {
        kind: "disregards not checked",
        subject: row.name,
        reason: `${candidates} candidate disregards combinations exceed the limit of ${limits.candidates}, so they were not counted`,
      },
    };
  }
  const combinations = axes
    .reduce<(DisregardMove | undefined)[][]>(
      (partial, axis) => partial.flatMap(choice => [undefined, ...axis.moves].map(move => [...choice, move])),
      [[]],
    )
    .filter(choice => choice.some(move => move !== undefined))
    .flatMap(choice => {
      const varied = choice.reduce<unknown>((given, move) => (move === undefined ? given : move.apply(given)), row.given);
      const holds = axes.every((axis, index) => {
        const move = choice[index];
        return move === undefined ? axis.unmoved(varied) : move.reached(varied);
      });
      return holds &&
        deepEqual(readKept(varied), keptOriginally) &&
        definition.input.parse(varied).success
        ? [{ choice, varied }]
        : [];
    })
    .sort((left, right) => {
      const moved = (choice: readonly (DisregardMove | undefined)[]) =>
        choice.flatMap((move, index) => (move === undefined ? [] : [index]));
      const [a, b] = [moved(left.choice), moved(right.choice)];
      const first = a.findIndex((index, at) => index !== b[at]);
      return a.length - b.length || (first === -1 ? 0 : a[first]! - b[first]!);
    });
  if (combinations.length > limits.combinations) {
    return {
      kind: "not checked",
      incompleteness: {
        kind: "disregards not checked",
        subject: row.name,
        reason: `${combinations.length} disregards combinations exceed the limit of ${limits.combinations}, so they were not checked`,
      },
    };
  }
  for (const { choice, varied } of combinations) {
    const outcome = await runTraced(implementation, varied as never, standIns as never).then(
      (traced): { readonly text: string; readonly error?: string } | undefined =>
        deepEqual(traced.execution, answered) ? undefined : { text: "its answer changed" },
      (error: unknown) => ({ text: "it threw", error: error instanceof Error ? error.message : String(error) }),
    );
    if (outcome !== undefined) {
      const moved = axes.flatMap((axis, index) => {
        const move = choice[index];
        return move === undefined ? [] : [{ path: axis.path, label: move.label }];
      });
      return {
        kind: "broken",
        failure: {
          name: row.name,
          message: `${definition.name} disregards ${moved.map(item => item.path).join(", ")}, but ${outcome.text} when ${moved
            .map(item => `${item.path} was ${item.label}`)
            .join(" and ")}${outcome.error === undefined ? "" : `: ${outcome.error}`}`,
        },
      };
    }
  }
  return { kind: "held" };
}

// A class of a boolean, an enum or a sum field that no combination of values
// the invariants relating finite positions keep can take is excluded, like
// one a rule on the position alone refuses.
function withJointExclusions(definition: AnyBehavior, position: Position, combinations: number): Position {
  if (position.kind !== "divided") {
    return position;
  }
  const refused = position.classes.filter(className => {
    if (position.excluded.includes(className)) {
      return true;
    }
    const at = finiteCoordinateOf(definition, position, className);
    return at !== undefined && refusedJointly(at.scope, at.path, at.value, combinations);
  });
  return refused.length === position.excluded.length ? position : { ...position, excluded: refused };
}

// Where a class of a boolean, an enum or a sum field directly under an input
// case sits for the joint invariant search: the case's scope, the field's keys
// in it and the value the class stands for.
export function finiteCoordinateOf(
  definition: AnyBehavior,
  position: Position,
  className: string,
): { readonly tag: string; readonly scope: AnySchema; readonly path: readonly string[]; readonly value: unknown } | undefined {
  const [head, ...rest] = position.segments;
  if (head === undefined || rest.length === 0 || !rest.every(step => step.startsWith("."))) {
    return undefined;
  }
  const tag = head.slice(1);
  const scope = feasibilityScope(definition, tag);
  const keys = rest.map(step => step.slice(1));
  const field = schemaAtPath(scope, keys);
  switch (field?.kind) {
    case "boolean":
      return { tag, scope, path: keys, value: className === "true" };
    case "enum":
      return { tag, scope, path: keys, value: className };
    case "variants":
      return { tag, scope, path: [...keys, (field as AnyVariantsSchema).discriminant], value: className };
    default:
      return undefined;
  }
}

// How a decision's ways are measured: by the combinations of the finite values
// it reads where every value it reads is finite and they are few enough, by
// its ways where there are no more of them than the limit, and not at all
// otherwise.
type WayPlan =
  | { readonly kind: "finite"; readonly reached: readonly (Reached & { readonly tag: string })[] }
  | { readonly kind: "ways"; readonly ways: readonly Way[] }
  | { readonly kind: "too many" };

// Planned once per implementation and limits: what to change is read off the
// plans before the measurement and the measurement reads the same plans, so
// `modelChanges` followed by `check` plans each decision once.
const planned = new WeakMap<object, Map<string, ReadonlyMap<unknown, WayPlan>>>();
function plansOf(
  implementation: Implementation<AnyBehavior> | undefined,
  combinations: number,
  wayLimit: number,
): ReadonlyMap<unknown, WayPlan> {
  if (implementation === undefined) return new Map();
  const key = `${combinations}:${wayLimit}`;
  const cached = planned.get(implementation)?.get(key);
  if (cached !== undefined) return cached;
  const made = planFor(implementation, combinations, wayLimit);
  const byLimits = planned.get(implementation) ?? new Map<string, ReadonlyMap<unknown, WayPlan>>();
  byLimits.set(key, made);
  planned.set(implementation, byLimits);
  return made;
}

function planFor(
  implementation: Implementation<AnyBehavior> | undefined,
  combinations: number,
  wayLimit: number,
): ReadonlyMap<unknown, WayPlan> {
  const plans = new Map<unknown, WayPlan>();
  for (const [decision, tags] of implementation === undefined ? [] : decisionsWithCases(implementation)) {
    if (decision.kind !== "model") {
      continue;
    }
    const reaches = tags.map(tag => ({
      tag,
      reached: decision.expression !== undefined ? undefined : finiteReach(decision, scopeOf(implementation!, tag), combinations, [[implementation!.behavior.input.discriminant]]),
    }));
    if (reaches.every(item => item.reached !== undefined)) {
      const reached = new Map<string, Reached & { readonly tag: string }>();
      for (const { tag, reached: each } of reaches) {
        for (const item of each!) {
          const key = describeWay(item.way);
          if (!reached.has(key)) {
            reached.set(key, { ...item, tag });
          }
        }
      }
      plans.set(decision, { kind: "finite", reached: [...reached.values()] });
      continue;
    }
    const ways: Way[] = [];
    for (const way of eachWayOf(decision, wayLimit >= UNLIMITED_WAYS ? Infinity : WAY_LIMIT)) {
      ways.push(way);
      if (ways.length > wayLimit) {
        break;
      }
    }
    plans.set(decision, ways.length > wayLimit ? { kind: "too many" } : { kind: "ways", ways });
  }
  return plans;
}
