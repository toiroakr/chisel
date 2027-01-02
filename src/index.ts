export { decision, decide, table, otherwise, always } from "./decision.js";
export { InvalidInputError } from "./errors.js";
import "./decimal.js";
import "./kinds/temporal.js";
import "./kinds/rational.js";
import "./checks.js";
import { installEvaluators } from "./model.js";

installEvaluators();
export type {} from "temporal-spec/global";

export {
  array,
  boolean,
  date,
  decimal,
  datetime,
  instant,
  int,
  enumOf as enum,
  literal,
  isVariantsSchema,
  number,
  object,
  record,
  jsDate,
  rawString,
  string,
  time,
  variants,
  tagOf,
} from "./schema.js";
export type {
  AnySchema,
  AnyVariantsSchema,
  ArraySchema,
  Infer,
  SchemaTerms,
  InferShape,
  DateSchema,
  DateTimeSchema,
  EnumSchema,
  DecimalSchema,
  InstantSchema,
  IntSchema,
  ObjectSchema,
  OptionalSchema,
  RecordSchema,
  Schema,
  TimeSchema,
  VariantsSchema,
  VariantValue,
  Tags,
  ValidationIssue,
  ValidationResult,
  VariantOf,
} from "./schema.js";

export type { Comparable, Condition, InvariantRule, Operand, Operator, Rule, Term, TermOf } from "./rule.js";
export { and, or, not, implies, iff, ite, cond, select } from "./combinators.js";
export { is, oneOf } from "./is.js";
export type { Facts, Is, Not, OneOf, Pattern } from "./is.js";
export { fields, at } from "./fields.js";
export { among } from "./among.js";
export { set } from "./set.js";
export type { SetOperand, SetOperations, SetSchema, SetTemplate, SetValue } from "./set.js";
export { compareWith, compareWithAsync, inputsOf } from "./compare.js";
export type { CompareOptions, CompareAsyncOptions, ComparisonReport, InputsOptions, Mismatch } from "./compare.js";
export { valuesOf } from "./domain.js";
export type { ValuesOptions } from "./domain.js";
export type { LooseTerm } from "./fields.js";
export type { Truth } from "./combinators.js";

export type { Beside } from "./beside.js";
export { formatTypeScriptValue } from "./codegen.js";

export { dependency, fake, FakeMiss } from "./dependency.js";
export type {
  AnyDependency,
  FakeTable,
  FunctionDependency,
  FunctionDependencyNames,
  DeclaredDependencies,
  Resolved,
  Supplied,
  ValueDependencies,
  ValueDependency,
} from "./dependency.js";

export type { Border, BorderPoint, PointRole, PointStatus } from "./border.js";

export { positionsOf } from "./partition.js";
export type {
  DividedPosition,
  Position,
  UndividedPosition,
} from "./partition.js";

export {
  action,
  behavior,
  caseOf,
  external,
  implement,
  isBehavior,
  match,
  isCaseOnly,
  isTodo,
  todo,
  perform,
  performExecution,
  performExecutionSync,
  performSync,
  SpecificationError,
  TodoDecision,
} from "./behavior.js";
export type {
  AnyBehavior,
  AnyImplementation,
  Behavior,
  BehaviorDeps,
  SuppliedDeps,
  BehaviorEffect,
  BehaviorInput,
  BehaviorResult,
  CaseOnly,
  CasesWithDefault,
  ControlPolicy,
  ControlTable,
  Callback,
  Disregards,
  EnsuresBuilder,
  EnsuresClause,
  Execution,
  Answered,
  Effectless,
  ModelAnswer,
  NoEffects,
  Guard,
  Implementation,
  ImplementationCases,
  Match,
  Otherwise,
  Todo,
  ModelBody,
} from "./behavior.js";

export {
  spec,
  check,
  example,
  examples,
  evaluate,
  generate,
  isSpecification,
  modelChanges,
  test,
} from "./specification.js";
export type { ModelChange, ModelChangePart } from "./changes.js";
export type {
  AdequacyReport,
  PastLimit,
  CheckOptions,
  ArmCoverage,
  BehaviorWith,
  BorderCoverage,
  ComparisonsMeasure,
  ConformanceSubject,
  CoverageStatus,
  ControlGap,
  Coverage,
  Example,
  ExampleFailure,
  ExampleRow,
  ExampleSet,
  Expected,
  GeneratedExample,
  Incompleteness,
  GenerationOptions,
  GenerationReport,
  InputCaseEvidence,
  Measure,
  PairCount,
  PartitionCoverage,
  PendingDecision,
  ResultCaseEvidence,
  RuleCoverage,
  RulesMeasure,
  Specification,
  TestOutcome,
  RowEvaluation,
  UnansweredExample,
  Verdict,
} from "./specification.js";
export type { EnsuresClassification, EnsuresReading, EnsuresReport } from "./ensures.js";
export { FEASIBILITY_COMBINATION_LIMIT } from "./feasibility.js";
export { WAY_LIMIT } from "./ways.js";
export { reportDocument, reportSchemaVersion } from "./report-json.js";
export type { ReportSource, Weakening } from "./report-json.js";
export { compose, isComposition } from "./composition.js";

export { explore, invariant, transition, world } from "./world.js";
export type { Draw, ExploredStep, ExploreReport, ExploreReportFields, Invariant, LawNotes, Operation, Transition, World } from "./world.js";
export { machine, effect, isMachine, runMachine, decideMachine, driveMachine } from "./machine.js";
export { mutant, mutationSite, site } from "./mutation-site.js";
export type { Site } from "./mutation-site.js";
export type { DrivenExecution, Effect, EffectFailure, EffectToPerform, Machine, MachineCommand, MachineDecision, MachineExecution, MachineStep, PerformedEffect, WrittenUpdate } from "./machine.js";
export type { Composition } from "./composition.js";

export { decode, encode } from "./codec.js";
export type { JsonValue } from "./codec.js";

export { PAIR_LIMIT } from "./pairs.js";
export type { PairObligation, PairMeasure } from "./pairs.js";

export { model, bind, matchValue, map, fold, step, call, choose, construct, concat, append, arithmetic, quotient, round, divide, plus, minus, between } from "./model.js";
export type { StepValue } from "./model.js";
export { OutOfRoom } from "./exact.js";
export type { Rounding } from "./exact.js";
export type { CalendarUnit, ClockUnit, Overflow } from "./temporal.js";
export type { Chosen, Expression, Template } from "./model.js";

export { verify } from "./proof.js";
export { checkProtocol } from "./conformance.js";
export type { EffectApi, ProtocolFailure, ProtocolOptions, ProtocolReport } from "./conformance.js";
export type { ProtocolRule } from "./protocol.js";
export type { ConstructionProof, DecisionTableCoverage, MutantProof, ProofReport, VerifyOptions } from "./proof.js";

export { Rational, INT64_MIN, INT64_MAX } from "./exact.js";
export { int64, rational } from "./schema.js";
export type { Int64Schema, RationalSchema } from "./schema.js";

export { data } from "./data.js";
export type { DataSchema, Named } from "./data.js";
export { analyzeContract, checkContract, diffContracts, mutateContract } from "./contracts.js";
export type { ContractDiff, ContractFinding, ContractMutation, ContractOptions, ContractRow } from "./contracts.js";
