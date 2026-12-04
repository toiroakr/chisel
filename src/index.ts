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
  Decision,
  Disregards,
  EnsuresBuilder,
  EnsuresClause,
  Execution,
  Guard,
  Implementation,
  ImplementationCases,
  Match,
  Otherwise,
  Todo,
  RulesDecision,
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
export type { Draw, ExploredStep, ExploreReport, Invariant, Operation, Transition, World } from "./world.js";
export { machine, effect, isMachine, runMachine, driveMachine } from "./machine.js";
export type { DrivenExecution, Effect, EffectFailure, EffectToPerform, Machine, MachineCommand, MachineExecution, MachineStep, PerformedEffect } from "./machine.js";
export { specifyMachine, isMachineSpecification, checkMachine, reach } from "./machine-check.js";
export { simulateMachine } from "./simulate.js";
export type { SimulationReport } from "./simulate.js";
export { checkInterleavings } from "./interleave.js";
export type { InterleavingReport, InterleavingStep, InterleavingTrace } from "./interleave.js";
export type { MachineSpecification, MachineReport, MachineTrace, Reach } from "./machine-check.js";
export { replayMachine } from "./replay.js";
export type { MachineSubject, MachineReplayReport, ReplayFault, ReplayStep } from "./replay.js";
export { toTla, checkMachineTla, checkInterleavingsTla, proveMachine } from "./tla.js";
export type { TlaModule, InductiveProof } from "./tla.js";
export type { Composition } from "./composition.js";

export { decode, encode } from "./codec.js";
export type { JsonValue } from "./codec.js";

export { PAIR_LIMIT } from "./pairs.js";
export type { PairObligation, PairMeasure } from "./pairs.js";

export { model, bind, matchValue, map, fold, step, call, choose, construct, concat, arithmetic, quotient, round, divide, plus, minus, between } from "./model.js";
export type { StepValue } from "./model.js";
export { OutOfRoom } from "./exact.js";
export type { Rounding } from "./exact.js";
export type { CalendarUnit, ClockUnit, Overflow } from "./temporal.js";
export type { Expression, Template } from "./model.js";

export { verify } from "./proof.js";
export { checkProtocol } from "./conformance.js";
export type { EffectApi, ProtocolFailure, ProtocolOptions, ProtocolReport } from "./conformance.js";
export type { ProtocolRule } from "./protocol.js";
export type { ConstructionProof, ProofReport } from "./proof.js";

export { Rational, INT64_MIN, INT64_MAX } from "./exact.js";
export { int64, rational } from "./schema.js";
export type { Int64Schema, RationalSchema } from "./schema.js";

export { data } from "./data.js";
export type { DataSchema, Named } from "./data.js";
