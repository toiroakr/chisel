import { check as checkTla, formatValue } from "./manyan-check.js";
import { withStarts } from "./initial.js";
import { SpecificationError } from "./behavior.js";
import { domainOf, integralBounds } from "./domain.js";
import { deepEqual } from "./equal.js";
import { childrenOf, interpret, nodeOf } from "./model.js";
import { answersOf, builtinOf, dividedOf, hearing } from "./builtin.js";
import type { Divided } from "./builtin.js";
import { externalWrites, type ExternalWrite } from "./external.js";
import { isEffectRecord, positiveLimit } from "./machine.js";
import { compareText } from "./text.js";
import { listedStates, validateFiniteInduction, validateTranslation, VALIDATION_PAIR_LIMIT } from "./tla-validate.js";
import type { TranslationMismatch, TranslationValidation } from "./tla-validate.js";
import { checks, refusedBy } from "./world.js";
import { EvaluationLimit } from "./exact.js";
import { replayTla, type TlaTraceStep } from "./tla-itf.js";
import { checkMachine, isPlain, notesOfLaw } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import type { LawNotes } from "./world.js";
import { inductionCounterexample } from "./induction.js";
import type { InductionCounterexample } from "./induction.js";
import type { LeanMachineOptions, LeanMachineProof } from "./lean-machine.js";
import { boolean, int, schemaAtPath, string } from "./schema.js";
import type { AnySchema, AnyVariantsSchema, ArraySchema, EnumSchema, LiteralSchema, ObjectSchema, ObjectShape, OptionalSchema } from "./schema.js";
import { isDecimal, isTerm, partsOfMeasure, pathsOf, termData } from "./rule.js";
import { CARRIED, carriedRange, carriedUnits, instantUnit, refusedCalendar } from "./temporal-units.js";
import { digitsOf, holdsDecimal, lowerDecimals, unitsAt } from "./tla-decimal.js";
import type { AtTermData, Rule, TermData } from "./rule.js";
import { refuseUnread } from "./machine-refine.js";

export interface TlaModule {
  readonly name: string;
  readonly source: string;
  readonly config: string;
  readonly states: number;
  readonly commands: number;
  // What `checkMachineTla` checks apart from the invariants: the config of one run per declared goal, and of the stuck-state check.
  readonly goals?: {
    readonly reaches: readonly { readonly name: string; readonly config?: string; readonly refused?: string }[];
    readonly refusedStuck?: string;
    readonly stuck?: { readonly config: string; readonly quiet: string };
  };
}

type Names = ReadonlyMap<string, string>;

// Compiles the executable expression itself. No sampled transition table is
// substituted for it: Manyan evaluates Step and the invariant independently.
// What one command can do when each of its effects may fail: the state it ends in and the
// commands it emits, for the run in which every effect succeeds and for the failure of each.
// The outcomes of a command with effects: every effect succeeds, the failure of each effect, and with
// `crashes` the process dying before the first effect and after each one.
function outcomesDefinition(crashes: boolean): string[] {
  return [
    "Outcomes(s, c) == LET r == Step(s, c) IN",
    "  IF \"effects\" \\in DOMAIN r THEN",
    "    {[state |-> IF Len(r.effects) = 0 THEN s ELSE r.effects[Len(r.effects)].state, commands |-> r.commands, stopped |-> FALSE, died |-> FALSE]}",
    "    \\cup {[state |-> IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE (IF i = 1 THEN s ELSE r.effects[i - 1].state), commands |-> <<>>, stopped |-> TRUE, died |-> FALSE] : i \\in 1..Len(r.effects)}",
    ...(crashes ? ["    \\cup {[state |-> IF i = 0 THEN s ELSE r.effects[i].state, commands |-> <<>>, stopped |-> TRUE, died |-> TRUE] : i \\in IF Len(r.effects) = 0 THEN {} ELSE 0..Len(r.effects)}"] : []),
    "  ELSE {[state |-> r.state, commands |-> r.commands, stopped |-> FALSE, died |-> FALSE]}",
  ];
}

// TypeScript refuses the whole plan of a command when a state an effect leaves, one it leaves on failure or a command it emits is outside
// the domain, and TypeOK sees only the outcome TLC chose: so this asks it of every command `Next` takes (the head of the queue, if any).
const PLAN_IN_DOMAIN = "Plans == \\A c \\in IF pending = <<>> THEN CommandDomain ELSE {Head(pending)}: LET r == Step(state, c) IN \"effects\" \\in DOMAIN r => (\\A e \\in {r.effects[i]: i \\in 1..Len(r.effects)}: e.state \\in StateDomain /\\ (e.hasFailure => e.failure \\in StateDomain)) /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain";

const moduleName = (kind: string, machineName: string) =>
  `Chisel${kind}${machineName.replace(/[^A-Za-z0-9]+/g, " ").split(" ").filter(Boolean).map(part => part[0]!.toUpperCase() + part.slice(1)).join("") || "Machine"}`;

const transitionsOf = <State, Command>(compiler: Compiler, specification: MachineSpecification<State, Command>, prefix: string) =>
  specification.transitions.map((transition, index) => ({ name: `${prefix}${index}`,
    formula: transition.each
      ? compiler.paired(transition.holds, transition.each, schemaAtPath(specification.machine.state as never, transition.each.path)?.kind)
      : compiler.condition(transition.holds, new Map([["before", "previous"], ["after", "state"]]), "state") }));

export function toTla<State, Command>(specification: MachineSpecification<State, Command>, options: {
  readonly domainLimit?: number;
  readonly maxCommands?: number;
} = {}): TlaModule {
  refuseUnread(specification, "toTla");
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed) throw new SpecificationError(listed.reason);
  specification = listed.specification;
  const machine = { ...specification.machine, invariants: specification.invariants, transitions: specification.transitions };
  const limit = options.domainLimit ?? 10000;
  const maxCommands = options.maxCommands ?? 1000;
  if (!Number.isSafeInteger(limit) || limit < 1) throw new SpecificationError("domainLimit must be a positive safe integer");
  if (!Number.isSafeInteger(maxCommands) || maxCommands < 1) throw new SpecificationError("maxCommands must be a positive safe integer");
  const commands = domainOf(machine.command as never, limit);
  if (!commands.exhaustive) throw new SpecificationError("TLA+ translation requires a finite, exhaustively enumerated command schema");
  if (commands.values.length === 0) throw new SpecificationError("TLA+ translation requires at least one command");
  const compiler = new Compiler(machine.state as AnySchema, machine.command as AnySchema, false, true);
  compiler.tabulates = true;
  const name = moduleName("", machine.name);
  const step = compiler.value(machine.update, new Map([["state", "s"], ["command", "c"]]), true);
  // After the step, since a step TLA+ has no words for is refused before the machine is walked.
  const states = listedStates(machine, commands.values as Command[], limit);
  if (states === undefined) throw new SpecificationError(`TLA+ translation lists the states: the state schema holds more than domainLimit (${limit}), and so does what the machine reaches from its starts`);
  const properties = machine.invariants.map((invariant, index) => ({
    name: `Inv${index}`,
    formula: compiler.atTheState(() => compiler.condition(invariant.holds, new Map(), "state")),
  }));
  const transitions = transitionsOf(compiler, specification, "Transition");
  // A goal or a terminal the translation refuses is left out of the module with its reason, so the invariants are still checked.
  const refusal = (read: () => string): { readonly formula: string } | { readonly refused: string } => {
    try { return { formula: read() }; }
    catch (error) { if (error instanceof SpecificationError) return { refused: error.message }; throw error; }
  };
  const reaches = specification.reaches.map((goal, index) => ({ name: `Goal${index}`, law: goal.name,
    ...refusal(() => compiler.atTheState(() => compiler.condition(goal.holds as Rule, new Map(), "state"))) }));
  const stuckRead = specification.terminal === undefined || hasEffect(machine.update) ? undefined
    : refusal(() => compiler.atTheState(() => compiler.condition(specification.terminal as Rule, new Map(), "state")));
  const stuck = stuckRead !== undefined && "formula" in stuckRead ? stuckRead.formula : undefined;
  const discriminant = (machine.command as unknown as Partial<AnyVariantsSchema>).discriminant === undefined ? "" : access((machine.command as unknown as AnyVariantsSchema).discriminant);
  const effectful = hasEffect(machine.update);
  const preconditions = Object.entries(specification.requires).map(([tag, holds], index) => {
    const precondition = `(${compiler.condition(holds, new Map([["state", "previous"], ["command", "last"]]), "previous")})`;
    // A command that stopped (at a failed effect, or by the process dying) may have written nothing yet, so only the other direction holds of it.
    const agrees = effectful ? `IF stopped THEN (~${precondition} => previous = state) ELSE (${precondition} <=> previous # state)` : `${precondition} <=> previous # state`;
    return { name: `Req${index}`, formula: `IF depth = 0 THEN TRUE ELSE IF last${discriminant} = ${JSON.stringify(tag)} THEN ${agrees} ELSE TRUE` };
  });
  const last = (command: string) => preconditions.length > 0 ? ` /\\ last' = ${command}` : "";
  const next = effectful ? [
    `Next == \\/ (\\E c \\in CommandDomain: \\E r \\in Outcomes(state, c): /\\ pending = <<>> /\\ state' = r.state /\\ pending' = r.commands /\\ previous' = state /\\ depth' = 1 /\\ stopped' = r.stopped${last("c")})`,
    `        \\/ (/\\ Len(pending) > 0 /\\ depth < MaxCommands /\\ \\E r \\in Outcomes(state, Head(pending)): /\\ state' = r.state /\\ pending' = (IF r.died THEN <<>> ELSE Tail(pending) \\o r.commands) /\\ previous' = state /\\ depth' = depth + 1 /\\ stopped' = r.stopped${last("Head(pending)")})`,
  ] : [
    `Next == \\/ (\\E c \\in CommandDomain: /\\ pending = <<>> /\\ state' = Step(state, c).state /\\ pending' = Step(state, c).commands /\\ previous' = state /\\ depth' = 1${last("c")})`,
    `        \\/ (/\\ Len(pending) > 0 /\\ depth < MaxCommands /\\ state' = Step(state, Head(pending)).state /\\ pending' = Tail(pending) \\o Step(state, Head(pending)).commands /\\ previous' = state /\\ depth' = depth + 1${last("Head(pending)")})`,
  ];
  compiler.tabulate(() => walkEverything(specification, states, commands.values as Command[]));
  const stateSet = set(states.map(value => compiler.stateValue(value)));
  const commandSet = set(commands.values.map(value => compiler.commandValue(value)));
  const initial = set(machine.initial.map(value => compiler.stateValue(value)));
  const source = [
    `---- MODULE ${name} ----`,
    "EXTENDS Naturals, Integers, Sequences",
    "CONSTANT Null",
    ...compiler.rankLines(),
    ...compiler.tableLines(),
    `VARIABLES state, pending, previous, depth${effectful ? ", stopped" : ""}${preconditions.length > 0 ? ", last" : ""}`,
    `MaxCommands == ${maxCommands}`,
    `StateDomain == ${stateSet}`,
    `CommandDomain == ${commandSet}`,
    `Step(s, c) == ${step}`,
    ...(effectful ? outcomesDefinition(specification.crashes) : []),
    `Init == /\\ state \\in ${initial} /\\ pending = <<>> /\\ previous = state /\\ depth = 0${effectful ? " /\\ stopped = FALSE" : ""}${preconditions.length > 0 ? " /\\ last = <<>>" : ""}`,
    ...next,
    "TypeOK == /\\ state \\in StateDomain /\\ \\A i \\in 1..Len(pending): pending[i] \\in CommandDomain",
    "Budget == pending = <<>> \\/ depth < MaxCommands",
    ...(effectful ? [PLAN_IN_DOMAIN] : []),
    ...properties.map(item => `${item.name} == ${item.formula}`),
    ...transitions.map(item => `${item.name} == previous = state \\/ (${item.formula})`),
    ...preconditions.map(item => `${item.name} == ${item.formula}`),
    ...reaches.flatMap(item => "formula" in item ? [`${item.name} == ~(${item.formula})`] : []),
    ...(stuck === undefined ? [] : [`Terminal == ${stuck}`, `Stuck == pending # <<>> \\/ Terminal \\/ \\E c \\in CommandDomain: Step(state, c).state # state \\/ Step(state, c).commands # <<>>`,
      "Quiet == pending # <<>> \\/ \\A c \\in CommandDomain: Step(state, c).commands = <<>>"]),
    "====",
  ].join("\n");
  const configOf = (checked: string) => `CONSTANT Null = Null INIT Init NEXT Next INVARIANT TypeOK ${checked} INVARIANT Budget${effectful ? " INVARIANT Plans" : ""} CHECK_DEADLOCK FALSE`;
  const config = configOf([...properties, ...transitions, ...preconditions].map(item => `INVARIANT ${item.name}`).join(" "));
  const goals = reaches.length === 0 && stuckRead === undefined ? {} : { goals: {
    reaches: reaches.map(item => ({ name: item.law, ...("formula" in item ? { config: configOf(`INVARIANT ${item.name}`) } : { refused: item.refused }) })),
    ...(stuck === undefined ? (stuckRead !== undefined && "refused" in stuckRead ? { refusedStuck: stuckRead.refused } : {})
      : { stuck: { config: configOf("INVARIANT Stuck"), quiet: configOf("INVARIANT Quiet") } }),
  } };
  return { name, source, config, states: states.length, commands: commands.values.length, ...goals };
}

// What the checker says when it stops on a value it cannot take, in the terms of the machine.
function explained(message: string): string {
  if (/can't handle a number this big/.test(message)) return "a number past what TLC reads (integers from -2147483648 to 2147483647); narrow the range of the field, or check the machine with checkMachine";
  if (/Invalid escape in string/.test(message)) return "a string holding a character TLA+ has no escape for (a control character other than tab, newline, form feed and carriage return); use a visible character";
  if (/should be an integer/.test(message)) return "an ordering (<, <=, >, >=) of something TLA+ cannot order: compare it with == or !=";
  if (/Attempted to select (the )?(nonexistent )?field|nonexistent field|select field .* from a non-record|function with integer domain to the non-integer argument/.test(message)) return "a field that may be left out was read where it is absent: TLA+ has no absent field, so write the absence as a case of a sum (a variants schema whose case lacks the field), or do not read it";
  if (/Attempted to check equality/.test(message)) return "a comparison of values TLC cannot compare (values of different kinds); compare values of one kind";
  return message;
}

export interface TlaReport {
  // `mismatch`: a domain, step or law disagrees with TypeScript.
  readonly status: "held" | "broken" | "undetermined" | "mismatch";
  readonly states: number;
  readonly generatedStates: number;
  readonly reason?: string;
  readonly trace?: readonly TlaTraceStep[];
  // One entry per declared goal. `unreached` only when TLC explored every state; the trace of a `reached` goal is the shortest one TLC found.
  readonly reached?: readonly (LawNotes & { readonly name: string; readonly status: "reached" | "unreached" | "undetermined"; readonly reason?: string; readonly trace?: TlaReport["trace"] })[];
  readonly validation?: TranslationValidation;
  readonly mismatches?: readonly TranslationMismatch[];
  readonly module?: TlaModule;
}

type TlaOptions<State, Command> = {
  readonly domainLimit?: number;
  readonly maxCommands?: number;
  // The most (state, command) pairs the translation is compared with TypeScript on; a spread over more is sampled. 20000 by default.
  readonly validationLimit?: number;
  readonly validate?: (specification: MachineSpecification<State, Command>, module: TlaModule) => ReturnType<typeof validateTranslation>;
};

const traceOf = (violation: NonNullable<Awaited<ReturnType<typeof checkTla>>["violation"]> | undefined): Pick<TlaReport, "trace"> =>
  violation === undefined ? {} : { trace: violation.trace.map((step, index) => ({
    ...(index === 0 || step.state.last === undefined ? {} : { last: formatValue(step.state.last) }),
    ...(step.action === undefined ? {} : { action: step.action }),
    state: formatValue(step.state.state!), pending: formatValue(step.state.pending!),
  })) };

export async function checkMachineTla<State, Command>(machine: MachineSpecification<State, Command>, options: TlaOptions<State, Command> = {}): Promise<TlaReport> {
  refuseUnread(machine, "checkMachineTla");
  const listed = withStarts(machine, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed) return { status: "undetermined", states: 0, generatedStates: 0, reason: listed.reason };
  machine = listed.specification;
  if (machine.liveness.length > 0) throw new SpecificationError(`Machine ${machine.name} declares liveness (leadsTo, always, eventually or infinitelyOften), which only checkMachine reads: the TLA+ translation runs the commands a command emits as steps of their own, so a state predicate would also be read between a command and the commands it emits`);
  const report = await checkInvariantsTla(machine, options);
  if (machine.reaches.length === 0 && machine.terminal === undefined) return report;
  const module = report.module;
  const goals = module?.goals;
  // Only a translation TypeScript agrees with is run again for the goals.
  const trusted = report.status !== "mismatch" && module !== undefined && goals !== undefined && report.validation !== undefined;
  const run = async (config: string) => {
    try { return await checkTla({ source: module!.source, config }); }
    catch (error) { return `Manyan could not complete the check: ${explained(error instanceof Error ? error.message : String(error))}`; }
  };
  const effectful = hasEffect(machine.machine.update);
  const reached = await Promise.all(machine.reaches.map(async (goal, index) => {
    const notes = notesOfLaw(goal);
    if (!trusted) return { name: goal.name, ...notes, status: "undetermined" as const, reason: report.reason ?? "The TLA+ translation was not checked" };
    const unread = report.validation?.unread?.find(item => item.operator === `Goal${index}`);
    const planned = goals!.reaches[index]!;
    if (planned.config === undefined) return { name: goal.name, ...notes, status: "undetermined" as const, reason: planned.refused ?? "The goal was not translated" };
    const result = await run(planned.config);
    if (typeof result === "string") return { name: goal.name, ...notes, status: "undetermined" as const, reason: result };
    if (result.status === "invariant-violation" && result.violation?.name === `Goal${index}`) {
      const witness = { name: goal.name, ...notes, status: "reached" as const, ...traceOf(result.violation) };
      if (!unread) return witness;
      // An unreadable state elsewhere cannot invalidate a witness we can
      // replay and check in TypeScript. It still rules out a negative verdict.
      const replay = await replayTla(machine, witness.trace!, options);
      try {
        if (replay.status === "replayed" && checks(goal.holds, replay.states.at(-1))) return witness;
      } catch (error) {
        if (!(error instanceof SpecificationError || error instanceof EvaluationLimit)) throw error;
      }
    }
    if (unread) return { name: goal.name, ...notes, status: "undetermined" as const, reason: explained(unread.reason) };
    // An exhaustive negative answer also needs to account for intermediate writes.
    const covered = report.validation?.status === "validated" && report.validation.coveredGoals?.includes(`Goal${index}`);
    if (result.status === "success" && (!effectful || covered)) return { name: goal.name, ...notes, status: "unreached" as const };
    return { name: goal.name, ...notes, status: "undetermined" as const, reason: result.status === "success"
      ? "The goal may hold between the effects of a command, which TLA+ does not step through; check the machine with checkMachine"
      : result.violation?.name === "Budget" ? `TLA+ exploration exceeded maxCommands (${options.maxCommands ?? 1000})`
        : `Manyan could not complete the check: ${explained(`${result.status}${result.failure ? `: ${result.failure.message}` : ""}`)}` };
  }));
  let result: TlaReport = reached.length === 0 ? report : { ...report, reached };
  if (machine.terminal !== undefined && report.status === "held") {
    const stuck = goals?.stuck;
    const unread = report.validation?.unread?.find(item => item.operator === "Terminal");
    if (unread) result = { ...result, status: "undetermined", reason: explained(unread.reason) };
    else if (goals?.refusedStuck !== undefined) result = { ...result, status: "undetermined", reason: goals.refusedStuck };
    else if (effectful || stuck === undefined) result = { ...result, status: "undetermined", reason: "terminal is not read for a machine with effects: a failed effect or a death is a run the TLA+ step does not settle; check the machine with checkMachine" };
    else {
      const found = await run(stuck.config);
      if (typeof found === "string") result = { ...result, status: "undetermined", reason: found };
      else if (found.status === "invariant-violation" && found.violation?.name === "Stuck") result = { ...result, status: "broken", states: found.distinctStates, generatedStates: found.generatedStates,
        reason: "Stuck in a state that is not terminal: no command changes it", ...traceOf(found.violation) };
      else if (found.status === "success") {
        // A command that emits others may change the state only through them, which the one-step reading above does not see.
        const quiet = await run(stuck.quiet);
        if (typeof quiet !== "string" && quiet.status !== "success") result = { ...result, status: "undetermined", reason: "terminal is not read for a command that emits commands: whether the state changes is only known once they have run; check the machine with checkMachine" };
        else if (typeof quiet === "string") result = { ...result, status: "undetermined", reason: quiet };
      } else result = { ...result, status: "undetermined", reason: found.violation?.name === "Budget" ? `TLA+ exploration exceeded maxCommands (${options.maxCommands ?? 1000})`
        : `Manyan could not complete the check: ${explained(`${found.status}${found.failure ? `: ${found.failure.message}` : ""}`)}` };
    }
  }
  return result;
}

// JSON.stringify refuses a bigint, which a state or command of an int64 field holds. It is written as its digits, as a number is,
// through a marker no state can hold: a string with a control character is refused by the translation.
const shown = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `\u0000${item}` : item).replace(/"\\u0000(-?\d+)"/g, "$1");

function mismatchReason(mismatches: readonly TranslationMismatch[]): string {
  return `The TLA+ translation does not agree with the TypeScript evaluation: ${mismatches.map(item => item.what === "step"
    ? `at state ${shown(item.state)} and command ${shown(item.command)} TypeScript gives ${item.expected}${item.translated === undefined ? "" : ` and the translation ${item.translated}`}`
    : item.what === "invariant"
      ? `at state ${shown(item.state)} TypeScript reads the invariant ${item.invariant} as ${item.expected} and the translation as ${item.translated}`
    : item.what === "goal" || item.what === "terminal"
      ? `at state ${shown(item.state)} TypeScript reads ${item.what === "goal" ? `goal ${item.goal}` : "terminal"} as ${item.expected} and the translation as ${item.translated}`
    : item.what === "transition" || item.what === "precondition"
      ? item.command === undefined
        ? `at initial state ${shown(item.state)} the translation rejects the ${item.what} ${item.transition ?? item.precondition} before any command has run`
        : `at state ${shown(item.state)} and command ${shown(item.command)} ending in ${shown(item.after)}${item.stopped ? " (stopped)" : ""} TypeScript reads the ${item.what} ${item.transition ?? item.precondition} as ${item.expected} and the translation as ${item.translated}`
    : item.what === "accepts what TypeScript refuses"
      ? `at state ${shown(item.state)} and command ${shown(item.command)} TypeScript refuses the transition and the translation accepts it`
    : item.what === "outcomes"
      ? `at state ${shown(item.state)} and command ${shown(item.command)} the translated outcomes differ from the successful, failed or crashed runs`
    : item.what === "interleaving"
      ? "the reachable initial configurations or interleaving steps differ"
    : item.what === "scheduler"
      ? "Next does not offer exactly Begin and Run for every copy"
    : item.what === "initial configuration"
      ? "Init does not produce exactly the initial configurations of the machine"
      : `the ${item.what} the translation lists is not the one TypeScript enumerates`).join("; ")}`;
}

async function checkInvariantsTla<State, Command>(machine: MachineSpecification<State, Command>, options: TlaOptions<State, Command>, singleStep = false): Promise<TlaReport> {
  let module: TlaModule;
  try { module = toTla(machine, options); }
  catch (error) {
    if (error instanceof SpecificationError) return { status: "undetermined", states: 0, generatedStates: 0, reason: error.message };
    throw error;
  }
  const limit = positiveLimit(options.validationLimit, VALIDATION_PAIR_LIMIT, "validationLimit");
  const validated = await (options.validate ?? ((specification, built) => validateTranslation(specification, built, { limit, ...(options.domainLimit === undefined ? {} : { domainLimit: options.domainLimit }) })))(machine, module);
  if (validated.kind === "unvalidated") return { status: "undetermined", states: 0, generatedStates: 0, reason: explained(validated.reason), module };
  if (validated.kind === "mismatch") return { status: "mismatch", states: 0, generatedStates: 0, validation: validated.validation, mismatches: validated.mismatches, module,
    reason: mismatchReason(validated.mismatches) };
  let result: Awaited<ReturnType<typeof checkTla>>;
  // Finite induction starts from every admissible state, so only the first
  // transition matters. Following its emitted commands could hit the queue
  // budget even when every individual transition is inductive.
  const source = singleStep ? module.source.replace(/====$/, "InductionNext == depth = 0 /\\ Next\n====") : module.source;
  const config = singleStep ? module.config.replace("NEXT Next ", "NEXT InductionNext ") : module.config;
  try { result = await checkTla({ source, config }); }
  catch (error) { return { status: "undetermined", states: 0, generatedStates: 0,
    reason: `Manyan could not complete the check: ${explained(error instanceof Error ? error.message : String(error))}`, module }; }
  const validation = validated.validation;
  if (result.status === "success") return { status: "held", states: result.distinctStates, generatedStates: result.generatedStates, validation, module };
  if (result.status === "invariant-violation" && result.violation?.name === "Budget") return {
    status: "undetermined", states: result.distinctStates, generatedStates: result.generatedStates, validation,
    reason: `TLA+ exploration exceeded maxCommands (${options.maxCommands ?? 1000})`, module,
  };
  const violated = result.violation?.name ?? "";
  if (result.status === "invariant-violation") return { status: "broken", states: result.distinctStates,
    generatedStates: result.generatedStates, validation,
    reason: /^Inv\d+$/.test(violated)
      ? machine.invariants[Number(violated.slice(3))]?.name ?? violated
      : /^Transition\d+$/.test(violated)
        ? machine.transitions[Number(violated.slice("Transition".length))]?.name ?? violated
      : /^Req\d+$/.test(violated)
        ? `${Object.keys(machine.requires)[Number(violated.slice(3))]}: its precondition disagrees with whether it changes the state`
        : result.violation?.name ?? "An invariant was violated",
    ...traceOf(result.violation), module };
  return { status: "undetermined", states: result.distinctStates, generatedStates: result.generatedStates, validation,
    reason: `Manyan could not complete the check: ${explained(`${result.status}${result.failure ? `: ${result.failure.message}` : ""}`)}`, module };
}

// Copies of the machine as processes sharing one state (see `checkInterleavings`). Each copy keeps the
// commands it still has to run, so the commands a command emits run after the ones queued before them,
// as the native checker runs them.
export async function checkInterleavingsTla<State, Command>(specification: MachineSpecification<State, Command>, options: {
  readonly faults?: boolean;
  readonly external?: readonly ExternalWrite<NoInfer<State>>[];
  readonly copies: readonly NoInfer<Command>[];
  readonly starts?: readonly NoInfer<State>[];
  readonly maxCopies?: number;
  readonly maxCommands?: number;
  readonly domainLimit?: number;
  // As for checkMachineTla: the most (state, command) pairs the translation is compared with TypeScript on.
  readonly validationLimit?: number;
  readonly validate?: (specification: MachineSpecification<State, Command>, module: TlaModule) => ReturnType<typeof validateTranslation>;
}): Promise<{ readonly status: "held" | "broken" | "undetermined" | "mismatch"; readonly states: number; readonly reason?: string; readonly validation?: TranslationValidation;
  readonly mismatches?: readonly TranslationMismatch[]; readonly module?: TlaModule }> {
  refuseUnread(specification, "checkInterleavingsTla");
  if (options.starts === undefined) {
    const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"), { signedZero: true });
    if ("reason" in listed) return { status: "undetermined", states: 0, reason: listed.reason };
    specification = listed.specification;
  }
  const maxCopies = positiveLimit(options.maxCopies, 2, "maxCopies");
  if (options.copies.length > maxCopies) {
    return { status: "undetermined", states: 0, reason: `${options.copies.length} copies exceed maxCopies (${maxCopies})` };
  }
  let module: TlaModule;
  try { module = interleavingsToTla(specification, options); }
  catch (error) {
    if (error instanceof SpecificationError) return { status: "undetermined", states: 0, reason: error.message };
    throw error;
  }
  // Appended, not part of the module: the Lean reading of whole interleaving modules expects the lines the checker runs and no others.
  let domains: string[];
  try { domains = domainLines(specification, options); }
  catch (error) {
    if (error instanceof SpecificationError) return { status: "undetermined", states: 0, reason: error.message, module };
    throw error;
  }
  // Even when the whole command domain is too large, the given copies
  // and their emitted commands can have a small, finite graph.
  const limit = positiveLimit(options.validationLimit, VALIDATION_PAIR_LIMIT, "validationLimit");
  const concurrent = { copies: options.copies, external: options.external ?? [], faults: options.faults ?? false, maxCommands: options.maxCommands ?? 1000, graphOnly: domains.length === 0 };
  const builtModule = { ...module, concurrent, source: [module.source, ...domains].join("\n") };
  const validated = await (options.validate ?? ((machine, built) => validateTranslation(machine, built, { limit, ...(options.domainLimit === undefined ? {} : { domainLimit: options.domainLimit }) })))(validatedFrom(specification, options.starts), builtModule);
  if (validated.kind === "unvalidated") return { status: "undetermined", states: 0, reason: explained(validated.reason), module };
  if (validated.kind === "mismatch") return { status: "mismatch", states: 0, validation: validated.validation, mismatches: validated.mismatches, module, reason: mismatchReason(validated.mismatches) };
  const seen = { validation: validated.validation };
  let result: Awaited<ReturnType<typeof checkTla>>;
  try { result = await checkTla({ source: module.source, config: module.config }); }
  catch (error) { return { status: "undetermined", states: 0, module, ...seen,
    reason: `Manyan could not complete the check: ${error instanceof Error ? error.message : String(error)}` }; }
  if (result.status === "success" && validated.validation.interleaving?.complete === false) {
    return { status: "undetermined", states: result.distinctStates, module, ...seen,
      reason: "The native interleaving graph could not be compared completely within the validation bounds" };
  }
  if (result.status === "success") return { status: "held", states: result.distinctStates, module, ...seen };
  const violated = result.violation?.name ?? "";
  const known = new Map<string, readonly ["broken" | "undetermined", string]>([
    ["WritesKnown", ["undetermined", "An effect writes a field the state does not have"]],
    ["StateOK", ["broken", "A write left a value that is not a state"]],
    ["PlanOK", ["broken", "An effect declares a state the state schema does not allow"]],
    ["Budget", ["undetermined", "A copy exceeded the commands it may run (maxCommands)"]],
    ["QueueOK", ["broken", "A command emitted a command that is not one of the machine's commands"]],
  ]);
  const found = known.get(violated);
  if (result.status === "invariant-violation" && found) return { status: found[0], states: result.distinctStates, module, ...seen, reason: found[1] };
  if (result.status === "invariant-violation") return { status: "broken", states: result.distinctStates, module, ...seen,
    reason: /^Inv\d+$/.test(violated) ? specification.invariants[Number(violated.slice(3))]?.name ?? violated
      : /^Trans\d+$/.test(violated) ? `${specification.name} moved the state in a way ${specification.transitions[Number(violated.slice(5))]?.name} does not allow` : violated };
  return { status: "undetermined", states: result.distinctStates, module, ...seen,
    reason: `Manyan could not complete the check: ${result.status}${result.failure ? `: ${result.failure.message}` : ""}` };
}

// The pairs the translation is compared on are drawn from the states reachable from the machine's initial states, which are the starts where the check runs from them.
function validatedFrom<State, Command>(specification: MachineSpecification<State, Command>, starts: readonly State[] | undefined): MachineSpecification<State, Command> {
  if (starts === undefined) return specification;
  const initial = starts.map(value => { const parsed = specification.machine.state.parse(value); return parsed.success ? parsed.value : value; });
  const { initialFrom: _from, ...machine } = specification.machine;
  return { ...specification, machine: { ...machine, initial } };
}

// The two domain lines `validateTranslation` compares with TypeScript's enumeration; none where the commands cannot be enumerated.
function domainLines<State, Command>(specification: MachineSpecification<State, Command>, options: { readonly domainLimit?: number }): string[] {
  const machine = specification.machine;
  const limit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const commands = domainOf(machine.command as never, limit);
  const states = domainOf(machine.state as never, limit);
  if (!commands.exhaustive || !states.exhaustive || commands.values.length === 0) return [];
  const compiler = new Compiler(machine.state as AnySchema, machine.command as AnySchema, false, true);
  return [`StateDomain == ${set(states.values.map(value => compiler.stateValue(value)))}`, `CommandDomain == ${set(commands.values.map(value => compiler.commandValue(value)))}`];
}

export function interleavingsToTla<State, Command>(specification: MachineSpecification<State, Command>, options: {
  readonly faults?: boolean;
  readonly external?: readonly ExternalWrite<NoInfer<State>>[];
  readonly copies: readonly NoInfer<Command>[];
  readonly starts?: readonly NoInfer<State>[];
  readonly domainLimit?: number;
  readonly maxCommands?: number;
}): TlaModule {
  refuseUnread(specification, "interleavingsToTla");
  if (options.starts === undefined) {
    const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"), { signedZero: true });
    if ("reason" in listed) throw new SpecificationError(listed.reason);
    specification = listed.specification;
  }
  const machine = specification.machine;
  if (machine.state.kind !== "object") throw new SpecificationError("TLA+ translation of interleavings needs a state that is an object");
  if (options.copies.length === 0) throw new SpecificationError(`Machine ${machine.name} has no copy to run`);
  const compiler = new Compiler(machine.state as AnySchema, machine.command as AnySchema, false, true);
  const step = compiler.value(machine.update, new Map([["state", "s"], ["command", "c"]]), true);
  const name = moduleName("Interleave", machine.name);
  const copies = options.copies.length;
  if (options.starts?.length === 0) throw new SpecificationError(`Machine ${machine.name} has no state to start from`);
  const starts = options.starts?.map((value, index) => {
    const parsed = machine.state.parse(value);
    if (!parsed.success) throw new SpecificationError(`Start ${index}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return parsed.value;
  });
  const initial = set((starts ?? machine.initial).map(value => compiler.stateValue(value)));
  const properties = specification.invariants.map((invariant, index) => ({ name: `Inv${index}`, formula: compiler.condition(invariant.holds, new Map(), "state") }));
  const states = domainOf(machine.state as never, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if (!states.exhaustive) throw new SpecificationError("TLA+ translation of interleavings requires a finite, exhaustively enumerated state schema");
  const stateSet = set(states.values.map(value => compiler.stateValue(value)));
  const stateOK = `state \\in ${stateSet}`;
  const transitions = transitionsOf(compiler, specification, "Trans");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const commandOK = compiler.schema(machine.command as AnySchema, "c");
  const variables = ["state", "previous", "version", "status", "pc", "snap", "plan", "readVersion", "queue", "emits", "started"];
  const keep = (...changed: string[]) => `UNCHANGED <<${variables.filter(item => !changed.includes(item)).join(", ")}>>`;
  const set1 = (variable: string, value: string) => `${variable}' = [${variable} EXCEPT ![p] = ${value}]`;
  if (options.faults !== undefined && typeof options.faults !== "boolean") throw new SpecificationError("Expected faults to be a boolean");
  const crash = `${set1("status", '"crashed"')} /\\ ${set1("queue", "<<>>")} /\\ ${set1("emits", "<<>>")}`;
  const faultActions = options.faults ? [
    `Crash(p) == /\\ status[p] = "running" /\\ ${crash} /\\ ${keep("status", "queue", "emits")}`,
    `Fail(p) == /\\ status[p] = "running"`,
    `           /\\ LET e == plan[p][pc[p] + 1] IN`,
    `              /\\ ~(e.ifUnchanged /\\ version # readVersion[p])`,
    `              /\\ Settle(p, queue[p]) /\\ ${set1("emits", "<<>>")}`,
    `              /\\ (IF e.hasFailure THEN (/\\ previous' = state /\\ state' = e.failure /\\ version' = version + 1) ELSE UNCHANGED <<previous, state, version>>)`,
    `              /\\ ${keep("status", "queue", "emits", "previous", "state", "version")}`,
    `WriteCrash(p) == /\\ status[p] = "running" /\\ pc[p] + 1 = Len(plan[p])`,
    `                 /\\ LET e == plan[p][pc[p] + 1] IN`,
    `                    /\\ ~(e.ifUnchanged /\\ version # readVersion[p])`,
    `                    /\\ previous' = state /\\ state' = Patched(p, e) /\\ version' = (IF Wrote(p, e) THEN version + 1 ELSE version)`,
    `                    /\\ ${crash} /\\ ${keep("status", "queue", "emits", "previous", "state", "version")}`,
  ] : [];
  const external = externalWrites(machine.state, options.external);
  const outside = external.length ? [
    `Changes == <<${external.map(({ before, after }) => `<<${compiler.stateValue(before)}, ${compiler.stateValue(after)}>>`).join(", ")}>>`,
    "External(i) == /\\ state = Changes[i][1]",
    "               /\\ previous' = state /\\ state' = Changes[i][2]",
    "               /\\ version' = 1 /\\ readVersion' = All(0)",
    `               /\\ ${keep("previous", "state", "version", "readVersion")}`,
  ] : [];
  const local = `\\E p \\in 1..${copies}: Begin(p) \\/ Run(p)${options.faults ? " \\/ Crash(p) \\/ Fail(p) \\/ WriteCrash(p)" : ""}`;
  const source = [
    `---- MODULE ${name} ----`,
    "EXTENDS Naturals, Integers, Sequences",
    "CONSTANT Null",
    `VARIABLES ${variables.join(", ")}`,
    `Copies == <<${options.copies.map(command => compiler.commandValue(command)).join(", ")}>>`,
    ...compiler.rankLines(),
    `Step(s, c) == ${step}`,
    `All(x) == [p \\in 1..${copies} |-> x]`,
    `Init == /\\ state \\in ${initial} /\\ previous = state /\\ version = 0`,
    `        /\\ status = All("idle") /\\ pc = All(0) /\\ snap = All(state) /\\ plan = All(<<>>) /\\ readVersion = All(0)`,
    `        /\\ queue = [p \\in 1..${copies} |-> <<Copies[p]>>] /\\ emits = All(<<>>) /\\ started = All(0)`,
    "Seen(p) == IF pc[p] = 0 THEN snap[p] ELSE plan[p][pc[p]].state",
    `Keys == ${set(Object.keys((machine.state as unknown as { shape: object }).shape).map(field => JSON.stringify(field)))}`,
    "Changed(p, e, k) == IF e.hasWrites THEN (\\E i \\in 1..Len(e.writes): e.writes[i] = k) ELSE (IF k \\in DOMAIN e.state THEN (IF k \\in DOMAIN Seen(p) THEN e.state[k] # Seen(p)[k] ELSE TRUE) ELSE k \\in DOMAIN Seen(p))",
    "Patched(p, e) == [k \\in {j \\in Keys: IF Changed(p, e, j) THEN j \\in DOMAIN e.state ELSE j \\in DOMAIN state} |-> IF Changed(p, e, k) THEN e.state[k] ELSE state[k]]",
    "Wrote(p, e) == \\E k \\in Keys: Changed(p, e, k)",
    "Pend(p) == queue[p] \\o emits[p]",
    "Settle(p, q) == status' = [status EXCEPT ![p] = IF q = <<>> THEN \"finished\" ELSE \"idle\"] /\\ queue' = [queue EXCEPT ![p] = q]",
    "Begin(p) == /\\ status[p] = \"idle\"",
    "            /\\ LET r == Step(state, Head(queue[p])) IN LET q == Tail(queue[p]) \\o r.commands IN",
    "               /\\ started' = [started EXCEPT ![p] = started[p] + 1]",
    "               /\\ IF \"effects\" \\in DOMAIN r THEN",
    `                    (IF Len(r.effects) = 0 THEN (/\\ Settle(p, q) /\\ ${keep("status", "queue", "started")})`,
    `                     ELSE (/\\ ${set1("status", '"running"')} /\\ ${set1("snap", "state")} /\\ ${set1("plan", "r.effects")} /\\ ${set1("pc", "0")} /\\ ${set1("readVersion", "version")} /\\ ${set1("queue", "Tail(queue[p])")} /\\ ${set1("emits", "r.commands")} /\\ ${keep("status", "snap", "plan", "pc", "readVersion", "queue", "emits", "started")}))`,
    `                  ELSE (/\\ previous' = state /\\ state' = r.state /\\ version' = (IF r.state # state THEN version + 1 ELSE version) /\\ Settle(p, q) /\\ ${keep("previous", "state", "version", "status", "queue", "started")})`,
    "Run(p) == /\\ status[p] = \"running\"",
    "          /\\ LET e == plan[p][pc[p] + 1] IN",
    `             IF e.ifUnchanged /\\ version # readVersion[p] THEN (/\\ ${set1("status", '"refused"')} /\\ ${set1("queue", "<<>>")} /\\ ${set1("emits", "<<>>")} /\\ ${keep("status", "queue", "emits")})`,
    `             ELSE (/\\ previous' = state /\\ state' = Patched(p, e) /\\ version' = (IF Wrote(p, e) THEN version + 1 ELSE version)`,
    `                   /\\ ${set1("pc", "pc[p] + 1")}`,
    `                   /\\ (IF pc[p] + 1 = Len(plan[p]) THEN (/\\ Settle(p, Pend(p)) /\\ ${set1("emits", "<<>>")})`,
    `                      ELSE (UNCHANGED <<status, queue, emits>>))`,
    `                   /\\ ${keep("previous", "state", "version", "pc", "status", "queue", "emits")})`,
    ...faultActions,
    ...outside,
    `Next == ${external.length ? `(${local}) \\/ (\\E i \\in 1..${external.length}: External(i))` : local}`,
    `Budget == \\A p \\in 1..${copies}: ~(status[p] = "idle" /\\ started[p] >= ${maxCommands})`,
    `CommandOK(c) == ${commandOK}`,
    `QueueOK == \\A p \\in 1..${copies}: \\A i \\in 1..Len(Pend(p)): CommandOK(Pend(p)[i])`,
    `StateOK == ${stateOK}`,
    `PlanOK == \\A p \\in 1..${copies}: \\A i \\in 1..Len(plan[p]): LET e == plan[p][i] IN LET states == ${stateSet} IN e.state \\in states /\\ (e.hasFailure => e.failure \\in states)`,
    `WritesKnown == \\A p \\in 1..${copies}: \\A i \\in 1..Len(plan[p]): \\A j \\in 1..Len(plan[p][i].writes): plan[p][i].writes[j] \\in Keys`,
    ...properties.map(item => `${item.name} == ${item.formula}`),
    ...transitions.map(item => `${item.name} == previous = state \\/ (${item.formula})`),
    "====",
  ].join("\n");
  const config = `CONSTANT Null = Null INIT Init NEXT Next INVARIANT Budget INVARIANT QueueOK INVARIANT WritesKnown INVARIANT StateOK INVARIANT PlanOK ${properties.map(item => `INVARIANT ${item.name}`).join(" ")} ${transitions.map(item => `INVARIANT ${item.name}`).join(" ")} CHECK_DEADLOCK FALSE`;
  return { name, source, config, states: 0, commands: options.copies.length };
}

export interface InductiveProof {
  readonly status: "proved" | "undetermined";
  readonly obligations: readonly { readonly name: string; readonly status: "proved" | "undetermined"; readonly reason?: string }[];
  readonly source?: string;
  readonly engine?: "manyan" | "lean" | "smt";
  readonly reason?: string;
  readonly induction?: InductionCounterexample;
}

// Finite induction runs the independent checker from *every* schema state
// satisfying the invariants, not just the reachable states. Open domains go to Lean. The old "tla" spelling remains an
// alias for the default to avoid breaking callers.
export type InductiveOptions = LeanMachineOptions & { readonly backend?: "auto" | "tla" | "smt"; readonly z3?: string };

export async function proveMachine<State, Command>(specification: MachineSpecification<State, Command>, options?: InductiveOptions): Promise<InductiveProof>;
export async function proveMachine<State, Command>(specification: MachineSpecification<State, Command>, options: LeanMachineOptions & { readonly backend: "lean" }): Promise<LeanMachineProof>;
export async function proveMachine<State, Command>(specification: MachineSpecification<State, Command>, options: LeanMachineOptions & { readonly backend?: "auto" | "tla" | "lean" | "smt"; readonly z3?: string } = {}): Promise<InductiveProof | LeanMachineProof> {
  refuseUnread(specification, "proveMachine");
  if (options.backend === "lean") return (await import("./lean-machine.js")).proveMachineWithLean(specification, options);
  if (isPlain(specification)) return { status: "undetermined", obligations: [], reason: `Machine ${specification.name} is written as a function of values, which is run and never read, so there is nothing in it to prove` };
  if (options.backend === "smt") {
    // The typed SMT lowering is independent of TLA text generation and of
    // finite counterexample search. It accepts only explicit initial states.
    const names = obligationNames(specification);
    const result = specification.machine.initialFrom === undefined
      ? await (await import("./smt-machine.js")).proveMachineSmt(specification, options.timeoutMs, options.z3)
      : undefined;
    if (result?.status === "proved") return { status: "proved", engine: "smt", obligations: names.map(name => ({ name, status: "proved" })) };
    const reason = result?.reason ?? "The specification is outside the typed SMT fragment";
    return { status: "undetermined", obligations: names.map(name => ({ name, status: "undetermined", reason })), reason };
  }
  const limit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const listed = withStarts(specification, limit);
  if ("reason" in listed) return { status: "undetermined", obligations: [], reason: listed.reason };
  specification = listed.specification;
  const early = await inductionFirst(specification, options.domainLimit);
  if (early !== undefined) return early;
  const names = obligationNames(specification);
  // The TLA module is diagnostic for Lean, not its input. Preserve legacy
  // translation refusals, including unvalidated local constructions.
  let source: string | undefined;
  let renderError: string | undefined;
  try { source = inductionToTla(specification); }
  catch (error) {
    if (!(error instanceof SpecificationError)) throw error;
    renderError = error.message;
  }
  const diagnostic = source === undefined ? {} : { source };
  const unknown = (reason: string): InductiveProof => ({ status: "undetermined", obligations: names.map(name => ({ name, status: "undetermined", reason })), ...diagnostic, reason });
  if (source !== undefined) {
    const finite = await finiteInduction(specification, Math.min(limit, 1000));
    if (finite === true) return { status: "proved", engine: "manyan", obligations: names.map(name => ({ name, status: "proved" })), ...diagnostic };
    if (typeof finite === "string") return unknown(finite);
  }
  // Try the exact symbolic backend for a non-enumerable domain only when
  // explicitly configured. Default checks never trigger a large download.
  const z3 = options.z3 ?? process.env.CHISEL_Z3;
  if (z3 !== undefined) {
    const requested = options.timeoutMs ?? 30000;
    const bounded = Number.isSafeInteger(requested) && requested > 0 ? Math.min(requested, 5000) : 5000;
    const smt = await (await import("./smt-machine.js")).proveMachineSmt(specification, bounded, z3);
    if (smt?.status === "proved") return { status: "proved", engine: "smt", obligations: names.map(name => ({ name, status: "proved" })), ...diagnostic };
    if (smt?.reason?.includes("Z3 returned sat")) return unknown(smt.reason);
  }
  if (renderError !== undefined) return { status: "undetermined", obligations: [], reason: renderError };
  // The existing Lean translation models mathematical integers. It does not
  // check the JavaScript safe-number range at every intermediate operation.
  // Refuse such a proof unless the independent renderer can establish that
  // explicit number arithmetic is safe, even if the final value fits.
  try { inductionToTla(specification, true); }
  catch (error) {
    if (!(error instanceof SpecificationError)) throw error;
    return unknown(error.message);
  }
  const { terminal: _terminal, symmetry: _symmetry, interleavings: _interleavings, ...inductive } = specification;
  const result = await (await import("./lean-machine.js")).proveMachineWithLean({ ...inductive, reaches: [], liveness: [], fair: [], strongFair: [] }, { ...options, search: options.search ?? true });
  if (result.status !== "proved") return unknown(result.reason);
  // Lean may introduce extra obligations (e.g. distinct keys for a paired
  // transition). We require all of them to close, not just the public names.
  if (!names.every(name => result.obligations.some(item => item.name === name && item.status === "proved"))) return unknown("Lean did not report every induction obligation");
  return { status: "proved", engine: "lean", obligations: names.map(name => ({ name, status: "proved" })), ...diagnostic };
}

// Only a completely enumerated and completely validated domain can establish
// a proof. The finite checker validates every pair reached from the
// inductive hypotheses, including every state satisfying the invariants.
// Any checker/translation limit falls back to universal proof, not success.
async function finiteInduction<State, Command>(specification: MachineSpecification<State, Command>, limit: number): Promise<true | string | undefined> {
  // Restrict the eager finite proof to small, uncomplicated schemas and
  // cap the cross product; the symbolic engines handle larger domains.
  const small = (schema: AnySchema): boolean => schema.kind === "object"
    ? Object.values((schema as ObjectSchema<ObjectShape>).shape).every(child => small(child as AnySchema))
    : schema.kind === "variants" ? Object.values((schema as AnyVariantsSchema).variants).every(child => small(child as AnySchema))
    : schema.kind === "array" ? small((schema as ArraySchema<unknown>).element as AnySchema)
    : schema.kind === "optional" ? small((schema as OptionalSchema<unknown>).schema as AnySchema)
      : ["boolean", "enum", "literal", "integer", "int64"].includes(schema.kind);
  if (!small(specification.machine.state as AnySchema) || !small(specification.machine.command as AnySchema)) return undefined;
  const states = domainOf(specification.machine.state as never, limit);
  const commands = domainOf(specification.machine.command as never, limit);
  if (!states.exhaustive || !commands.exhaustive || commands.values.length === 0 ||
      states.values.length * commands.values.length > 2000) return undefined;
  try {
    const signedStates = domainOf(specification.machine.state as never, limit, [], { signedZero: true });
    const signedCommands = domainOf(specification.machine.command as never, limit, [], { signedZero: true });
    if (!signedStates.exhaustive || !signedCommands.exhaustive || signedStates.values.length * signedCommands.values.length > VALIDATION_PAIR_LIMIT)
      return "Finite induction: the signed-zero-aware domain exceeds the exhaustive validation budget";
    const nativeViolation = validateFiniteInduction(specification, signedStates.values as State[], signedCommands.values as Command[]);
    if (nativeViolation !== undefined) return `Finite induction: ${nativeViolation}`;
    const candidates = states.values.filter(state => specification.invariants.every(item => checks(item.holds, state)));
    const initial = [...specification.machine.initial, ...candidates as State[]];
    const { terminal: _terminal, symmetry: _symmetry, interleavings: _interleavings, ...inductive } = specification;
    const report = await checkInvariantsTla({
      ...inductive, reaches: [], liveness: [], fair: [], strongFair: [],
      machine: { ...specification.machine, initial },
    }, { domainLimit: limit, validationLimit: VALIDATION_PAIR_LIMIT, maxCommands: 2 }, true);
    if (report.status === "held" && report.validation?.status === "validated") return true;
    if (report.status === "broken" || report.status === "mismatch") {
      const reason = report.reason === "TypeOK" || report.reason === "Plans" ? "state contract or emitted command violation" : report.reason ?? "violation";
      return `Finite induction: ${reason}`;
    }
    return undefined;
  } catch (error) {
    if (error instanceof SpecificationError || error instanceof EvaluationLimit) return undefined;
    throw error;
  }
}

// Rendering an induction module is independent of running a prover. Lean's
// renderer conformance can check this text even for a non-inductive machine.
export function inductionToTla<State, Command>(specification: MachineSpecification<State, Command>, requireSafeArithmetic = false): string {
  refuseUnread(specification, "inductionToTla");
  const machine = { ...specification.machine, invariants: specification.invariants, transitions: specification.transitions };
  const requiredTags = Object.keys(specification.requires);
  const compiler = new Compiler(machine.state as AnySchema, machine.command as AnySchema, true, false, requireSafeArithmetic);
  const step = compiler.value(machine.update, new Map([["state", "s"], ["command", "c"]]), true);
  const stateOK = compiler.schema(machine.state as AnySchema, "s");
  const commandOK = compiler.schema(machine.command as AnySchema, "c");
  const invariants = machine.invariants.map((item, index) => ({ name: `Inv${index}`,
    formula: compiler.atTheState(() => compiler.condition(item.holds, new Map(), "s")) }));
  const assumption = ["StateOK(s)", "CommandOK(c)", ...invariants.map(item => `${item.name}(s)`)].join(" /\\ ");
  const effectful = hasEffect(machine.update);
  const defs = ["Step", ...(effectful ? ["Outcomes"] : []), "StateOK", "CommandOK", ...invariants.map(item => item.name)].join(", ");
  const output = effectful ? "r" : "Step(s, c)";
  const over = (body: string) => `\\A s, c: (${assumption}) => ${effectful ? `\\A r \\in Outcomes(s, c): ${body}` : body}`;
  const transitions = machine.transitions.map(item => item.each
    ? compiler.paired(item.holds, item.each, schemaAtPath(machine.state as never, item.each.path)?.kind, "s", `${output}.state`)
    : compiler.condition(item.holds, new Map([["before", "s"], ["after", `${output}.state`]]), "s"));
  const formulae = [
    `\\A s: InitState(s) => (StateOK(s)${invariants.map(item => ` /\\ ${item.name}(s)`).join("")})`,
    over(`StateOK(${output}.state)`),
    over(`\\A i \\in 1..Len(${output}.commands): CommandOK(${output}.commands[i])`),
    ...invariants.map(item => over(`${item.name}(${output}.state)`)),
    ...transitions.map(formula => over(`(s = ${output}.state \\/ (${formula}))`)),
    ...requiredTags.flatMap(tag => {
      const pre = compiler.condition(specification.requires[tag], new Map([["state", "s"], ["command", "c"]]), "s");
      const isTag = `c${access((machine.command as unknown as AnyVariantsSchema).discriminant)} = ${JSON.stringify(tag)}`;
      const unchanged = unchangedFormula(machine.state as AnySchema, "s", `${output}.state`);
      return [over(`(${isTag} => (${unchanged} \\/ (${pre})))`),
        over(`(${isTag} => (${effectful ? `${output}.stopped \\/ ` : ""}~(${pre}) \\/ ~(${unchanged})))`)];
    }),
  ];
  return [
    "---- MODULE ChiselInduction ----",
    "EXTENDS Naturals, Integers, Sequences",
    `Step(s, c) == ${step}`,
    ...(effectful ? outcomesDefinition(specification.crashes) : []),
    `StateOK(s) == ${stateOK}`,
    `CommandOK(c) == ${commandOK}`,
    `InitState(s) == s \\in ${set(machine.initial.map(value => compiler.stateValue(value)))}`,
    ...invariants.map(item => `${item.name}(s) == ${item.formula}`),
    ...formulae.map((formula, index) => `THEOREM ${formula} PROOF BY DEF ${index === 0 ? `InitState, StateOK${invariants.map(item => `, ${item.name}`).join("")}` : defs}`),
    "====",
  ].join("\n");
}

// The machine can look for a state that keeps the invariants and a command that breaks one over its finite domains; asking the prover first would spend minutes
// on an obligation that has no proof, and it answers only "unknown" there.
async function inductionFirst<State, Command>(specification: MachineSpecification<State, Command>, domainLimit: number | undefined): Promise<InductiveProof | undefined> {
  const limit = domainLimit ?? 300;
  if (specification.invariants.length === 0) return undefined;
  let induction: InductionCounterexample | undefined;
  try {
    const found = checkMachine(specification, { domainLimit: limit, maxStates: limit });
    induction = inductionCounterexample(specification as MachineSpecification<unknown, unknown>, specification.invariants.map(item => item.name), found.status === "held" ? "held" : "undetermined", { domainLimit: limit });
  } catch (error) {
    if (!(error instanceof SpecificationError)) throw error;
  }
  if (induction === undefined) return undefined;
  const reason = `${induction.invariant} is not inductive: ${induction.reason}`;
  const skipped = "not asked of the prover, which was skipped for the counterexample to induction of an invariant";
  return { status: "undetermined", reason, induction, obligations: obligationNames(specification).map(name => ({ name, status: "undetermined" as const, reason: name === induction.invariant ? reason : skipped })) };
}

function obligationNames<State, Command>(specification: MachineSpecification<State, Command>): string[] {
  return ["initial", "state contract", "emitted commands", ...specification.invariants.map(item => item.name), ...specification.transitions.map(item => item.name),
    ...Object.keys(specification.requires).flatMap(tag => [`${tag} precondition allows the change`, `${tag} precondition forces the change`])];
}

// Compared field by field: the prover cannot discharge a whole-record equality
// of a step's result, but it can the same claim about each field.
function unchangedFormula(schema: AnySchema, before: string, after: string): string {
  if (schema.kind !== "object") return `${before} = ${after}`;
  const fields = Object.entries((schema as ObjectSchema<ObjectShape>).shape);
  return `(${fields.map(([field, child]) => child.kind === "optional"
    ? `((${JSON.stringify(field)} \\in DOMAIN ${before} <=> ${JSON.stringify(field)} \\in DOMAIN ${after}) /\\ (${JSON.stringify(field)} \\in DOMAIN ${before} => ${unchangedFormula((child as OptionalSchema<unknown>).schema as AnySchema, `${before}${access(field)}`, `${after}${access(field)}`)}))`
    : unchangedFormula(child, `${before}${access(field)}`, `${after}${access(field)}`)).join(" /\\ ") || "TRUE"})`;
}

function hasEffect(value: unknown): boolean {
  if (isEffectRecord(value)) return true;
  return childrenOf(value).some(hasEffect);
}

function set(values: readonly string[]): string {
  return `{${values.join(", ")}}`;
}

// Unbounded integer literals in the diagnostic induction module.
const wide = (value: bigint): string => value < 0n ? `(${value})` : `${value}`;
const signed = (text: string): string => text.startsWith("-") ? `(${text})` : text;
// Exported for lean/conformance/generate.ts, which prints rules with it; the package does not re-export it.
const TEXTS = new Set(["string", "rawString"]);
// Everything the module asks, asked once of each state and command it lists: the step, the laws of a state and the laws of a step.
function walkEverything<State, Command>(specification: MachineSpecification<State, Command>, states: readonly State[], commands: readonly Command[]): void {
  // A law or a step that throws is answered by neither reading.
  const ask = (run: () => void) => { try { run(); } catch (error) { if (!(error instanceof Error)) throw error; } };
  const laws = [...specification.invariants, ...specification.reaches].map(({ holds }) => holds as unknown);
  for (const state of states) {
    for (const holds of specification.terminal === undefined ? laws : [...laws, specification.terminal]) ask(() => { checks(holds, state); });
    for (const command of commands) {
      for (const holds of Object.values(specification.requires)) ask(() => { checks(holds, { state, command }); });
      ask(() => {
        const plan = interpret(specification.machine.update, { state, command }) as { state?: State; effects?: readonly { state: State; failure?: State }[] };
        for (const after of plan.effects === undefined ? [plan.state] : plan.effects.flatMap(effect => [effect.state, ...Object.hasOwn(effect, "failure") ? [effect.failure] : []])) for (const law of specification.transitions) ask(() => { refusedBy(law, "", state, after); });
      });
    }
  }
}
export class Compiler {
  private next = 0;
  private readonly strings = new Set<string>();
  private ranked = false;
  // `proving` is the proof engine's reading: it takes no model value, so null stays the empty set there and is refused beside a sequence or a record.
  constructor(private readonly stateSchema: AnySchema, private readonly commandSchema: AnySchema, private readonly proving = false, private readonly checkedArithmetic = false, private readonly requireSafeArithmetic = false) {
    this.decimals = holdsDecimal(stateSchema) || holdsDecimal(commandSchema);
  }

  private integer(value: number | bigint): string {
    return tlaInteger(value);
  }

  // A state or a command as the module lists it: a decimal is the integer count of units of its scale (`lowerDecimals`).
  stateValue(value: unknown): string { return this.value(lowerDecimals(this.stateSchema, value), new Map(), false, this.stateSchema); }
  commandValue(value: unknown): string { return this.value(lowerDecimals(this.commandSchema, value), new Map(), false, this.commandSchema); }

  // `target` is the schema the value is stored under, which is what tells a decimal the scale to be counted in.
  // How many arrays and records enclose the value being written: TypeScript tells -0 from 0 and text from its NFC form only through `deepEqual`
  // inside one (a rule's constant is kept as written there), so only inside one is a literal that TLA+ would read as another refused.
  private nested = 0;

  value(value: unknown, names: Names, result = false, target?: AnySchema): string {
    const collection = Array.isArray(value) || (value !== null && typeof value === "object" && Object.getPrototypeOf(value) === Object.prototype && nodeOf(value) === undefined && !result && !isEffectRecord(value));
    if (!collection) return this.written(value, names, result, target);
    return this.exactly(() => this.written(value, names, result, target));
  }

  private exactly<T>(write: () => T): T {
    this.nested++;
    try { return write(); } finally { this.nested--; }
  }

  private written(value: unknown, names: Names, result: boolean, target?: AnySchema): string {
    // Null is a model value (CONSTANT Null in the module), which TLC compares with every kind and finds equal only to itself; the proof engine has none, so there the empty set stands for it, as no value a machine holds is a set.
    if (value === null) return this.proving ? "{}" : "Null";
    // The proof carries an instant, a time of day and a Date as one whole number (temporal-units.ts); the model checker's module is written as before.
    if (this.proving) { const carried = carriedUnits(value); if (carried !== undefined) return wide(carried.units); }
    const stored = decimalScaleOf(target);
    if (stored !== undefined || isDecimal(value) || (this.decimals && (isTerm(value) || nodeOf(value) !== undefined))) {
      const exact = this.decimalValue(value, names);
      if (exact !== undefined) {
        if (stored === undefined) throw new SpecificationError("TLA+ translation cannot tell the scale a decimal is stored at: it is written where no field of a scale holds it");
        if (exact.scale <= stored) return exact.text(stored);
        // TypeScript keeps a result of more places than the field only when its trailing digits are zero, and refuses it otherwise. The same count
        // is kept when the units divide, and where they do not TLC meets an empty CHOOSE, an evaluation error that leaves the check undetermined
        // rather than carrying on with a value TypeScript would not have.
        const units = exact.text(exact.scale), step = this.integer(10n ** BigInt(exact.scale - stored));
        return `(IF (${units} % ${step}) = 0 THEN (${units} \\div ${step}) ELSE (CHOOSE refused \\in {} : TRUE))`;
      }
    }
    if (isTerm(value)) {
      const data = termData(value), written = this.term(data, names);
      if (!result || data.kind !== "position") return written;
      // What a walk carried out as the answer of an update names its state alone, where a step names its commands too.
      const answered = carriedBy(this.schemaRead(data.path, names) ?? this.stateSchema), shape = answered.kind === "object" ? (answered as ObjectSchema<ObjectShape>).shape : {};
      if (shape.state === undefined || Object.keys(shape).some(key => key !== "state" && key !== "commands") || shape.commands?.kind === "optional") throw new SpecificationError("TLA+ translation cannot write an update that answers what it worked out as anything but a state");
      return shape.commands === undefined ? `[state |-> ${written}.state, commands |-> <<>>]` : written;
    }
    const node = nodeOf(value);
    if (node?.kind === "choose") return `(IF ${this.rule(node.condition, names, names.get("") ?? "s")} THEN ${this.finding(node.condition, () => this.value(node.yes, names, result, target))} ELSE ${this.finding(node.condition, () => this.value(node.no, names, result, target), false)})`;
    if (node?.kind === "bind") {
      const data = isTerm(node.value) ? termData(node.value) : undefined;
      // A whole number or a boolean with no bound of its own, or a record of them, is one of its schema however it was worked out, a sum past the exact range being guarded where it is written.
      const worked = this.recordOfPlain(node.schema as AnySchema) && this.workedAs(node.value, node.schema as AnySchema, names);
      if (!worked && (data?.kind !== "position" || data.measure !== "value" || this.placed(data.path, names) !== node.schema || this.mayBeLeftOut(data.path))) {
        throw new SpecificationError(holdsRational(node.schema as AnySchema) ? "TLA+ translation cannot write a rational: TLA+ has whole numbers only. Check the machine with checkMachine" : "TLA+ translation cannot preserve bind schema validation");
      }
      const lacking = data?.kind === "position" && this.lackedBySome(data.path, names);
      // A prover may settle `x = x` without working x out.
      if (lacking && !this.tabulates) throw new SpecificationError("TLA+ translation cannot preserve the failure of a bind of a field some case has not");
      const local = `local${this.next++}`;
      const bound = this.value(node.value, names, false, node.schema as AnySchema);
      // The body reads the local under the schema it was bound under, which is what makes arithmetic on an integer local a whole number.
      const outer = this.locals.get(node.name);
      this.locals.set(node.name, node.schema as AnySchema);
      try {
        const body = this.value(node.body, new Map([...names, [node.name, local]]), result, target);
        // TLC works out a definition only where it is read, and a run stops at a field its case has not whether the body reads it or not.
        return `(LET ${local} == ${bound} IN ${lacking ? `IF ${local} = ${local} THEN ${body} ELSE (CHOOSE refused \\in {} : TRUE)` : body})`;
      } finally {
        if (outer === undefined) this.locals.delete(node.name); else this.locals.set(node.name, outer);
      }
    }
    if (node?.kind === "map") {
      const array = this.arrayAt(node.values, names), refuse = () => { throw new SpecificationError("TLA+ translation cannot preserve map element and output schema validation"); };
      if (array?.kind !== "array" || !this.holdsElement(array as ArraySchema<unknown>, node.element as AnySchema)) return refuse();
      const same = (array as ArraySchema<unknown>).element === node.element && node.element === node.output && this.safeMappedBody(node.body, node.element as AnySchema, node.name);
      const sequence = this.value(node.values, names);
      const index = `index${this.next++}`;
      const inner = new Map([...names, [node.name, `${sequence}[${index}]`]]), outer = this.locals.get(node.name);
      if (!same) this.locals.set(node.name, node.element as AnySchema);
      let body: string;
      try {
        if (!same && !(this.recordOfPlain(node.output as AnySchema) && this.workedAs(node.body, node.output as AnySchema, inner))) return refuse();
        body = this.exactly(() => this.value(node.body, inner, false, node.output as AnySchema));
      } finally { if (outer === undefined) this.locals.delete(node.name); else this.locals.set(node.name, outer); }
      return `[${index} \\in 1..Len(${sequence}) |-> ${body}]`;
    }
    if (node?.kind === "fold") {
      if (this.proving) throw new SpecificationError("TLA+ translation cannot write a fold for the inductive proof: TLAPS does not support recursive operators (the prover reports `Recursive operators not supported by TLAPS`), so only checkMachineTla and checkInterleavingsTla read it");
      const array = this.arrayAt(node.values, names);
      // TypeScript checks the accumulator against its schema after every step, so an invariant of an integer or a boolean accumulator is checked
      // inside the recursive operator on each value it is handed, the seed and every step; any other kind is refused.
      const kind = (node.output as AnySchema).kind;
      const scalar = kind === "integer" || kind === "boolean", plain = scalar || this.recordOfPlain(node.output as AnySchema);
      if (array?.kind !== "array" || !this.holdsElement(array as ArraySchema<unknown>, node.element as AnySchema) || !plain || node.name === node.accumulator) {
        throw new SpecificationError("TLA+ translation cannot preserve fold element and accumulator schema validation");
      }
      const sequence = this.value(node.values, names);
      const initial = this.value(node.initial, names, false, node.output as AnySchema);
      const operator = `local${this.next++}`, accumulator = `local${this.next++}`, index = `index${this.next++}`;
      const inner = new Map([...names, [node.name, `${sequence}[${index}]`], [node.accumulator, accumulator]]);
      const initialBound = this.numberMagnitude(node.initial, names);
      const magnitudes = [node.name, node.accumulator].map(name => [name, this.localMagnitudes.get(name)] as const);
      for (const [name] of magnitudes) this.localMagnitudes.delete(name);
      const outers = [node.name, node.accumulator].map(name => [name, this.locals.get(name)] as const);
      this.locals.set(node.name, node.element as AnySchema);
      this.locals.set(node.accumulator, node.output as AnySchema);
      try {
        const fits = (value: unknown, known: Names) => scalar && this.foldKind(value, kind as "integer" | "boolean", known) || (!scalar || (node.output as AnySchema).invariants.length === 0) && this.workedAs(value, node.output as AnySchema, known);
        if (!fits(node.initial, names) || !fits(node.body, inner)) {
          throw new SpecificationError("TLA+ translation cannot preserve fold element and accumulator schema validation");
        }
        // A simple additive fold over a bounded array has a bounded accumulator,
        // even when its accumulator schema is an unbounded integer. Establish
        // this before rendering the step, so needless overflow guards do not
        // change the already-certified small-integer renderer.
        const operation = nodeOf(node.body);
        if (kind === "integer" && operation?.kind === "operation" && ["add", "subtract"].includes(operation.operator)) {
          const isAccumulator = (value: unknown) => isTerm(value) && (() => {
            const term = termData(value);
            return term.kind === "position" && term.measure === "value" && term.path.length === 1 && term.path[0] === node.accumulator;
          })();
          const isElement = (value: unknown) => isTerm(value) && (() => {
            const term = termData(value);
            return term.kind === "position" && term.path.length === 1 && term.path[0] === node.name && term.measure === "value";
          })();
          const item = isAccumulator(operation.left) && isElement(operation.right) ? operation.right
            : isAccumulator(operation.right) && isElement(operation.left) ? operation.left : undefined;
          const bound = integralBounds(array as AnySchema, "length").upper;
          if (item !== undefined && bound !== undefined && Number.isSafeInteger(bound) && bound >= 0) {
            const itemBound = this.numberMagnitude(item, inner);
            this.localMagnitudes.set(node.accumulator, initialBound + BigInt(bound) * itemBound);
          }
        }
        const body = this.value(node.body, inner, false, node.output as AnySchema);
        const outerSelf = this.selfSchema;
        this.selfSchema = node.output as AnySchema;
        let checks: string[];
        try { checks = (node.output as AnySchema).invariants.map(rule => this.rule(rule, new Map(), accumulator)); } finally { this.selfSchema = outerSelf; }
        // The check stands on the accumulator the operator is handed, so that a step whose value the next step ignores is still met, and a value
        // outside the range is the empty CHOOSE that makes the check undetermined, as TypeScript's refusal is a throw.
        const guarded = (rest: string) => checks.length === 0 ? rest : `IF (${checks.join(" /\\ ")}) THEN ${rest} ELSE (CHOOSE refused \\in {} : TRUE)`;
        return `(LET RECURSIVE ${operator}(_, _) ${operator}(${accumulator}, ${index}) == ${guarded(`IF (${index} > Len(${sequence})) THEN ${accumulator} ELSE ${operator}(${body}, (${index} + 1))`)} IN ${operator}(${initial}, 1))`;
      } finally {
        for (const [name, magnitude] of magnitudes) if (magnitude === undefined) this.localMagnitudes.delete(name); else this.localMagnitudes.set(name, magnitude);
        for (const [name, outer] of outers) if (outer === undefined) this.locals.delete(name); else this.locals.set(name, outer);
      }
    }
    if (node?.kind === "construct") {
      if (isTerm(node.value) || nodeOf(node.value)) throw new SpecificationError("TLA+ translation cannot preserve dynamic constructor validation");
      const parsed = node.schema.parse(node.value);
      if (!parsed.success) throw new SpecificationError("TLA+ translation cannot preserve invalid constructor");
      return this.value(parsed.value, names, result, node.schema as AnySchema);
    }
    if (node?.kind === "temporal") {
      if (!this.proving) throw new SpecificationError(`TLA+ translation does not support temporal ${node.operator}`);
      return this.moved(node, names);
    }
    if (node?.kind === "operation") {
      if (node.operator === "append") {
        const array = this.arrayOf(node.left, names) ?? (target?.kind === "array" && this.recordOfPlain((target as ArraySchema<unknown>).element as AnySchema) ? target as ArraySchema<unknown> : undefined);
        if (array === undefined) throw new SpecificationError("TLA+ translation cannot preserve append of anything but an array field of the state or the command, or an append to one: the element is written in the scale and kind its schema gives it");
        return `Append(${this.value(node.left, names, false, array as AnySchema)}, ${this.exactly(() => this.value(node.right, names, false, array.element as AnySchema))})`;
      }
      // Whole numbers only, both of the one kind JavaScript adds without refusing (`arithmeticOf` throws on a number with a bigint),
      // so that TLA+ computes only what TypeScript computes; guard unsafe number intermediates.
      if (node.operator === "builtin") { const two = dividedOf(value); return two !== undefined && this.wholeNumber(value, names) ? this.divided(two, names) : this.asked(value, names); }
      if (node.operator === "concat" && this.tabulates) return this.tabled("concat", [node.left, node.right], undefined, names);
      const symbol = ({ add: "+", subtract: "-", multiply: "*" } as Record<string, string | undefined>)[node.operator];
      const numbers = this.wholeNumber(node.left, names) && this.wholeNumber(node.right, names);
      const bigints = this.wholeBigInt(node.left, names) && this.wholeBigInt(node.right, names);
      if (symbol !== undefined && (numbers || bigints)) {
        // A negative literal is written in parentheses: TLA+ gives a prefix minus and `*` no order (`x * -2` is a precedence conflict).
        const expression = `(${signed(this.value(node.left, names))} ${symbol} ${signed(this.value(node.right, names))})`;
        if (numbers && (this.checkedArithmetic || this.requireSafeArithmetic) && this.operationMagnitude(node.operator, node.left, node.right, names) > 9007199254740991n) {
          if (this.requireSafeArithmetic) throw new SpecificationError("Inductive proof cannot establish that every intermediate number operation stays within JavaScript's safe integer range");
          const result = `arithmetic${this.next++}`;
          return `(LET ${result} == ${expression} IN IF ${result} >= -9007199254740991 /\\ ${result} <= 9007199254740991 THEN ${result} ELSE (CHOOSE refused \\in {} : TRUE))`;
        }
        return expression;
      }
      if (node.operator === "divide" && (numbers || bigints)) {
        if (this.requireSafeArithmetic) throw new SpecificationError("Inductive proof cannot establish that integer division is exact and nonzero");
        // JavaScript divides to a fraction (7 / 2 is 3.5), which no integer holds, so only an exact quotient is written and TLC meets the rest as an
        // empty CHOOSE. `\div` floors and takes a negative divisor; a zero divisor is an evaluation error in TLC as `Division by zero` is a throw in TypeScript.
        const left = signed(this.value(node.left, names)), right = signed(this.value(node.right, names));
        return `(IF ((${left} \\div ${right}) * ${right}) = ${left} THEN (${left} \\div ${right}) ELSE (CHOOSE refused \\in {} : TRUE))`;
      }
      if (node.operator === "quotient") throw new SpecificationError("TLA+ translation cannot preserve quotient on its own: it is a rational, which no field holds. Write it as the operand of round, or as divide(left, right, scale, mode)");
      if (node.operator === "round" || node.operator === "divide") throw new SpecificationError(`TLA+ translation cannot preserve ${node.operator} here: it writes round and divide where a decimal field of a scale stores the result, over whole numbers and decimals of a known scale, and divide of two whole numbers that is exact`);
      throw new SpecificationError(symbol === undefined
        ? `TLA+ translation cannot preserve ${node.operator}: it translates add, subtract, multiply, divide and round of whole numbers only`
        :`TLA+ translation cannot preserve ${node.operator} of anything but whole numbers: both sides must be integer fields, integers or the length of an array, since TLA+ has one kind of integer and TypeScript refuses a number with a bigint, a decimal or a rational`);
    }
    if (node) throw new SpecificationError(`TLA+ translation does not support ${node.kind}${"operator" in node ? ` ${node.operator}` : ""}`);
    if (typeof value === "string") {
      // A rule compares text as NFC (`compareText`) and a field holds it in NFC, so at a scalar the NFC form is the one TypeScript reads; TLC compares what
      // is written, so a text in another form is written in NFC. Inside an array or a record `deepEqual` compares a rule's constant as written, which TLC could not.
      const folded = value.normalize("NFC");
      if (folded !== value && this.nested > 0) throw new SpecificationError(`TLA+ translation compares text as written inside an array or a record, and TypeScript compares a rule's constant there as written but a field's value as NFC: write ${JSON.stringify(value)} in NFC (${JSON.stringify(folded)})`);
      this.strings.add(folded);
      return tlaString(folded);
    }
    if (typeof value === "boolean") return String(value).toUpperCase();
    if (typeof value === "bigint") return this.integer(value);
    // -0 and 0 are one integer to TLA+: a rule compares them as equal, so as an operand of a comparison it is written as 0 (not as the constant of `hasKey` or `includes`, which compare exactly). `deepEqual` tells them apart in an array or a record
    // and where a state is compared with the one before, so there a translation could not keep both.
    if (typeof value === "number" && Object.is(value, -0)) {
      if (this.nested > 0 || this.reading === 0) throw new SpecificationError("TLA+ translation cannot write negative zero except as an operand of a comparison: TLA+ has one zero, and TypeScript tells -0 from 0 inside an array or a record and when it compares a state with the one before");
      return "0";
    }
    if (typeof value === "number" && Number.isSafeInteger(value)) return this.integer(value);
    if (Array.isArray(value)) {
      const element = result ? undefined : elementTarget(target);
      return `<<${value.map(item => this.value(item, names, false, element)).join(", ")}>>`;
    }
    if (value !== null && typeof value === "object" && Object.getPrototypeOf(value) === Object.prototype) {
      const fields = Object.entries(value);
      if (isEffectRecord(value)) {
        const hasFailure = fields.some(([key]) => key === "failure");
        if (!hasFailure) fields.push(["failure", 0]);
        fields.push(["hasFailure", hasFailure]);
        if (!fields.some(([key]) => key === "ifUnchanged")) fields.push(["ifUnchanged", false]);
        const hasWrites = fields.some(([key]) => key === "writes");
        if (!hasWrites) fields.push(["writes", []]);
        fields.push(["hasWrites", hasWrites]);
      }
      if (result && !fields.some(([key]) => key === "commands")) fields.push(["commands", []]);
      // The empty function: a record with no entry has a domain, which {{}} (a set) has not.
      // An object whose fields are all optional has this value too; only an object declaring no field at all stays the set {{}}.
      if (!fields.length) return emptyFunction(target) ? "<<>>" : "{{}}";
      const effect = isEffectRecord(value);
      const targetOf = (key: string): AnySchema | undefined => effect
        ? key === "state" || key === "failure" ? this.stateSchema : undefined
        : result
        ? key === "state" ? this.stateSchema : key === "commands" ? arrayOf(this.commandSchema) : undefined
        : fieldTarget(target, key, value as Record<string, unknown>);
      // A field that may be left out is one of the fields only where its choices answer a value; the others read alike.
      const open = effect || result ? [] : fields.filter(([key, child]) => targetOf(key)?.kind === "optional" && mayAnswerNone(child));
      if (open.length > 0) {
        const held = fields.filter(field => !open.includes(field)), key = `field${this.next++}`;
        const domain = [...held.length > 0 ? [set(held.map(([field]) => JSON.stringify(field)))] : [], ...open.map(([field, child]) => `(IF ${this.answersOne(child, names)} THEN {${JSON.stringify(field)}} ELSE {})`)];
        return `[${key} \\in (${domain.join(" \\cup ")}) |-> CASE ${fields.map(([field, child]) => `${key} = ${JSON.stringify(field)} -> ${this.valueOrNone(child, names, targetOf(field))}`).join(" [] ")}]`;
      }
      if (fields.every(([key]) => isIdentifier(key))) return `[${fields.map(([key, child]) => `${key} |-> ${this.value(child, names, false, targetOf(key))}`).join(", ")}]`;
      const key = `field${this.next++}`;
      return `[${key} \\in ${set(fields.map(([field]) => JSON.stringify(field)))} |-> CASE ${fields.map(([field, child]) => `${key} = ${JSON.stringify(field)} -> ${this.value(child, names, false, targetOf(field))}`).join(" [] ")}]`;
    }
    // An update read off a function answers nothing past the last case of its command. TypeScript refuses the step there, and TLC meets an empty CHOOSE.
    if (value === undefined && result) return "(CHOOSE refused \\in {} : TRUE)";
    throw new SpecificationError(`TLA+ translation cannot represent ${String(value)}`);
  }

  // What is left of a division, or its quotient rounded to a whole number: `\\div` and `%` of TLA+ take a divisor above nought and floor, so both sides are turned to one.
  private divided({ way, left, right, other }: Divided, names: Names): string {
    if (way === "round" && this.numberMagnitude(left, names) >= 2n ** 52n) throw new SpecificationError("TLA+ translation cannot preserve Math.round of a quotient whose dividend may pass 2^52: JavaScript rounds the quotient to a double first. Hold the number to a range");
    if (this.requireSafeArithmetic && !(typeof right === "number" && right !== 0)) throw new SpecificationError("Inductive proof cannot establish that the divisor is not nought");
    const [a, b, n, d] = ["a", "b", "n", "d"].map(name => `${name}${this.next++}`) as [string, string, string, string];
    const floor = `(${n} \\div ${d})`, whole = `(${n} % ${d}) = 0`;
    const answer = way === "%" ? `(IF ${a} >= 0 THEN (${a} % ${d}) ELSE (0 - ((0 - ${a}) % ${d})))` : way === "floor" ? floor : way === "ceil" ? `(IF ${whole} THEN ${floor} ELSE (${floor} + 1))`
      : way === "trunc" ? `(IF ${n} >= 0 \\/ ${whole} THEN ${floor} ELSE (${floor} + 1))` : `(((2 * ${n}) + ${d}) \\div (2 * ${d}))`;
    return `(LET ${a} == ${this.value(left, names)} IN LET ${b} == ${this.value(right, names)} IN IF ${b} = 0 THEN ${other === undefined ? "(CHOOSE refused \\in {} : TRUE)" : this.integer(other as number)} ELSE `
      + `(LET ${n} == (IF ${b} < 0 THEN (0 - ${a}) ELSE ${a}) IN LET ${d} == (IF ${b} < 0 THEN (0 - ${b}) ELSE ${b}) IN ${answer}))`;
  }
  // What a text is asked that TLA+ has no words for, its length or a regular expression say, is a table of what JavaScript answers for every text the machine holds (`tabulate`).
  // TLC meets an empty CHOOSE at one the table does not have, which leaves the check undetermined.
  private readonly tables = new Map<string, { readonly name: string; readonly fixed: readonly (unknown | undefined)[]; readonly rows: Map<string, string> }>();
  private scalarOf(operand: unknown, names: Names): "text" | "number" | "truth" | undefined {
    if (typeof operand === "string") return "text";
    if (typeof operand === "boolean") return "truth";
    if (this.wholeNumber(operand, names)) return "number";
    const node = nodeOf(operand);
    if (node?.kind === "choose") { const yes = this.scalarOf(node.yes, names); return yes === this.scalarOf(node.no, names) ? yes : undefined; }
    if (node?.kind === "operation") return node.operator === "builtin" ? answersOf(node.right as string) : node.operator === "concat" ? "text" : undefined;
    if (!isTerm(operand)) return undefined;
    const data = termData(operand);
    const schema = data.kind === "at" ? data.measure === "value" ? this.atLeaf(data, names) : undefined
      : data.kind === "position" && data.measure === "value" ? this.schemaRead(data.path, names) : undefined;
    const held = schema === undefined ? undefined : carriedBy(schema), one = held === undefined ? undefined : literalOf(held);
    return held === undefined ? undefined : TEXTS.has(held.kind) || held.kind === "enum" || typeof one === "string" ? "text" : held.kind === "boolean" || typeof one === "boolean" ? "truth" : undefined;
  }
  // Whether the module lists what the machine holds, without which there is no table to write.
  tabulates = false;
  private asked(value: unknown, names: Names): string {
    const { name, args, other } = builtinOf(value)!, halved = name === "isInteger" ? builtinOf(args[0]) : undefined;
    // A quotient of two whole numbers is whole where nothing is left of it: see `Divided` for why a double does not say otherwise.
    if (halved?.name === "/" && halved.args.every(arg => this.wholeNumber(arg, names))) return `(${this.divided({ way: "%", left: halved.args[0], right: halved.args[1], other: 1 }, names)} = 0)`;
    if (!this.tabulates || answersOf(name) === undefined || name === "%") throw new SpecificationError(`TLA+ translation has no words for ${name.replace(/^text /, "")} of ${name.startsWith("text ") ? "a text" : "what it is asked of"}: check the machine with checkMachine`);
    return this.tabled(name, args, other, names);
  }
  private tabled(name: string, args: readonly unknown[], other: unknown, names: Names, texts = false): string {
    const fixed = args.map(arg => typeof arg === "string" || typeof arg === "number" || typeof arg === "boolean" ? arg : undefined);
    // A relation is asked of texts alone, an element of a list of them among these.
    if (!texts) for (const arg of args) if (this.scalarOf(arg, names) === undefined) throw new SpecificationError(`TLA+ translation writes ${name.replace(/^text /, "")} only of texts, whole numbers and truths`);
    const key = JSON.stringify([name, other ?? null, fixed.map(arg => arg ?? null)]);
    let table = this.tables.get(key);
    if (table === undefined) this.tables.set(key, table = { name: `Builtin${this.tables.size}`, fixed, rows: new Map() });
    const given = args.filter((_, index) => fixed[index] === undefined).map(arg => this.value(arg, names));
    return given.length === 0 ? `${table.name}(0)` : `${table.name}(${given.join(", ")})`;
  }
  // Runs the machine as TypeScript reads it, and writes down what each of those questions was answered.
  tabulate(run: () => void): void {
    if (this.tables.size === 0) return;
    const plain = (value: unknown): string | undefined => typeof value === "string" ? value.isWellFormed() && value === value.normalize("NFC") ? tlaString(value) : undefined : typeof value === "boolean" ? String(value).toUpperCase() : Number.isSafeInteger(value) ? this.integer(value as number) : undefined;
    // The model would hold an answer that is not in NFC in another form, so no row is written of one.
    const named = new Map<string, [string, { readonly fixed: readonly unknown[]; readonly rows: Map<string, string> }][]>();
    for (const [key, table] of this.tables) { const name = (JSON.parse(key) as [string])[0]; named.set(name, [...named.get(name) ?? [], [key, table]]); }
    hearing((name, args, other, answer) => {
      for (const [key, { fixed, rows }] of named.get(name) ?? []) {
        // The same function asked with more arguments or fewer is another question.
        if (args.length !== fixed.length || key !== JSON.stringify([name, other ?? null, fixed.map((arg, index) => arg === undefined ? null : args[index] ?? null)])) continue;
        const given = args.filter((_, index) => fixed[index] === undefined).map(plain), said = plain(answer);
        if (said !== undefined && !given.includes(undefined)) rows.set(given.join(", "), `<<${[...given, said].join(", ")}>>`);
      }
    }, run);
  }
  tableLines(): string[] {
    return [...this.tables.values()].map(({ name, fixed, rows }) => {
      const given = fixed.filter(arg => arg === undefined).map((_, index) => `a${index}`), names = given.length === 0 ? ["ignored"] : given;
      return `${name}(${names.join(", ")}) == (CHOOSE row \\in ${set([...rows.values()])} : ${given.length === 0 ? "TRUE" : given.map((arg, index) => `row[${index + 1}] = ${arg}`).join(" /\\ ")})[${given.length + 1}]`;
    });
  }

  // An instant moved by a whole number of clock units, as its nanoseconds. A time of day wraps at midnight, a date or date-time is not carried, and `between` counts toward zero where `\\div` floors.
  private arrayOf(node: unknown, names: Names): ArraySchema<unknown> | undefined {
    const operation = nodeOf(node);
    if (operation?.kind === "operation" && operation.operator === "append") return this.arrayOf(operation.left, names);
    if (operation?.kind === "choose") {
      const yes = this.arrayOf(operation.yes, names), no = this.arrayOf(operation.no, names);
      // An element is written as the schema of the list says, so the two lists have to write theirs alike; one written out here is written as the other.
      if (yes === undefined || no === undefined) return Array.isArray(yes === undefined ? operation.yes : operation.no) ? yes ?? no : undefined;
      const [a, b] = [yes.element as AnySchema, no.element as AnySchema];
      return a === b || this.recordOfPlain(a) && this.recordOfPlain(b) ? yes : undefined;
    }
    const array = operation?.kind === "fold" ? operation.output as AnySchema : this.arrayAt(node, names);
    return array?.kind === "array" ? array as ArraySchema<unknown> : undefined;
  }
  // The schema of a list a term reads where the state, the command or a local holds it, never left out.
  private arrayAt(node: unknown, names: Names): AnySchema | undefined {
    const data = isTerm(node) ? termData(node) : undefined;
    if (data?.kind !== "position" || data.measure !== "value") return undefined;
    return this.isLocal(data.path, names) ? this.neverLeftOut(data.path) ? this.schemaRead(data.path, names) : undefined : this.mayBeLeftOut(data.path) ? undefined : this.placed(data.path, names);
  }
  private isLocal(path: readonly string[], names: Names): boolean {
    return path[0] !== undefined && path[0] !== "state" && path[0] !== "command" && names.has(path[0]) && this.locals.has(path[0]);
  }
  // Whether every field on the way to a place of a local is there: none is optional, and each is declared by the object it stands in.
  private neverLeftOut(path: readonly string[]): boolean {
    let schema: AnySchema | undefined = this.locals.get(path[0]!);
    for (const [index, key] of path.slice(1).entries()) {
      if (schema?.kind !== "object") return false;
      schema = (schema as ObjectSchema<ObjectShape>).shape[key] as AnySchema | undefined;
      if (schema?.kind === "optional" && this.there.has(JSON.stringify(path.slice(0, index + 2)))) schema = carriedBy(schema);
    }
    return schema !== undefined && schema.kind !== "optional";
  }
  // The fields of a local a choice around what is read has found there.
  private there: ReadonlySet<string> = new Set();
  private finding<T>(condition: unknown, read: () => T, holds = true): T {
    const outer = this.there, found = new Set(outer);
    const learn = (rule: Rule, holds: boolean): void => {
      if (rule.kind === (holds ? "and" : "or")) rule.rules.forEach(part => learn(part, holds));
      if (rule.kind === "not") learn(rule.rule, !holds);
      if (!holds || rule.kind !== "relation" || rule.relation !== "hasKey" || typeof rule.other !== "string" || !isTerm(rule.subject)) return;
      const data = termData(rule.subject);
      if (data.kind === "position" && data.measure === "value") found.add(JSON.stringify([...data.path, rule.other]));
    };
    learn(condition as Rule, holds);
    this.there = found;
    try { return read(); } finally { this.there = outer; }
  }
  private moved(node: { readonly operator: string; readonly left: unknown; readonly right: unknown; readonly unit: string }, names: Names): string {
    if (node.operator === "between") throw new SpecificationError("Inductive proof does not support between of temporal values (it counts whole units toward zero, which TLA+ `\\div` does not)");
    const length = instantUnit(node.unit);
    if (length === undefined) throw new SpecificationError(`Inductive proof does not support ${node.operator} of a temporal value by ${node.unit}: only an instant moves by hours, minutes, seconds or milliseconds, units of a fixed length`);
    if (!this.isInstant(node.left, names)) throw new SpecificationError(`Inductive proof does not support ${node.operator} of anything but an instant (a time of day wraps at midnight, and a date or date-time is not carried)`);
    if (!this.wholeNumber(node.right, names)) throw new SpecificationError(`Inductive proof does not support ${node.operator} of an instant by anything but a whole number`);
    return `(${this.value(node.left, names)} ${node.operator === "plus" ? "+" : "-"} ${signed(this.value(node.right, names))} * ${wide(length)})`;
  }

  private isInstant(operand: unknown, names: Names): boolean {
    if (isTerm(operand)) {
      const data = termData(operand);
      return data.kind === "position" && data.measure === "value" && this.schemaRead(data.path, names)?.kind === "instant";
    }
    const node = nodeOf(operand);
    if (node?.kind === "temporal") return node.operator !== "between" && this.isInstant(node.left, names);
    return carriedUnits(operand)?.kind === "instant";
  }

  // A decimal expression in units: a Decimal constant, a decimal field or linear term, the sum, difference or product of two such,
  // or a choice between two such. Its natural scale is the finest of a sum's sides and the sum of a product's, so a count at that scale
  // (or any finer one) is exact. Undefined where the operand is no decimal.
  private decimalValue(operand: unknown, names: Names): { scale: number; text: (at: number) => string } | undefined {
    if (isDecimal(operand)) {
      const digits = digitsOf(operand);
      return digits === undefined ? undefined : { scale: digits.places, text: at => this.integer(unitsAt(digits, at)!) };
    }
    const node = nodeOf(operand);
    if (node?.kind === "operation" && node.operator === "round") return this.roundedValue(node, names);
    if (node?.kind === "operation" && (node.operator === "add" || node.operator === "subtract" || node.operator === "multiply")) {
      const left = this.decimalValue(node.left, names), right = this.decimalValue(node.right, names);
      if (left === undefined && right === undefined) return undefined;
      if (left === undefined || right === undefined) throw new SpecificationError(`TLA+ translation cannot preserve ${node.operator} of a decimal and something else: TypeScript refuses to mix the kinds`);
      if (node.operator === "multiply") {
        const scale = left.scale + right.scale;
        return { scale, text: at => {
          const product = `(${signed(left.text(left.scale))} * ${signed(right.text(right.scale))})`;
          return at === scale ? product : `(${this.integer(10n ** BigInt(at - scale))} * ${product})`;
        } };
      }
      const symbol = node.operator === "add" ? "+" : "-";
      return { scale: Math.max(left.scale, right.scale), text: at => `(${signed(left.text(at))} ${symbol} ${signed(right.text(at))})` };
    }
    if (node?.kind === "choose") {
      const yes = this.decimalValue(node.yes, names), no = this.decimalValue(node.no, names);
      if (yes === undefined && no === undefined) return undefined;
      if (yes === undefined || no === undefined) throw new SpecificationError("TLA+ translation cannot preserve a choice between a decimal and something else");
      return { scale: Math.max(yes.scale, no.scale), text: at => `(IF ${this.rule(node.condition, names, names.get("") ?? "s")} THEN ${yes.text(at)} ELSE ${no.text(at)})` };
    }
    if (isTerm(operand)) {
      const found = this.unitsOf(operand, names);
      return found !== undefined && found.decimal ? { scale: found.scale, text: found.text } : undefined;
    }
    return undefined;
  }

  // `round(x, scale, mode)`, where x is a quotient of two exact numbers or one: the units of `scale` that `roundedAt` in `src/exact.ts` gives, written on the
  // integers N and D with x * 10^scale = N / D, as a floor division q = N \div D and a remainder r = N % D of the divisor made positive (TLC takes no
  // other in `%`, and TypeScript's Rational keeps its denominator positive). A zero divisor, as a Rational refuses it, is an evaluation error in TLC.
  private roundedValue(node: { readonly left: unknown; readonly right: unknown; readonly mode?: string }, names: Names): { scale: number; text: (at: number) => string } {
    const scale = node.right as number, mode = node.mode ?? "half-even";
    // Bound powers of ten before exponentiation to avoid huge allocations.
    if (scale >= (this.proving ? 10 : 19)) throw new SpecificationError(`TLA+ translation cannot round to ${scale} places: 10^${scale} is outside the signed 64-bit literal range`);
    const exact = (operand: unknown): { scale: number; text: string } => {
      const decimal = this.decimalValue(operand, names);
      if (decimal !== undefined) return { scale: decimal.scale, text: decimal.text(decimal.scale) };
      if (this.wholeNumber(operand, names)) return { scale: 0, text: this.value(operand, names) };
      throw new SpecificationError("TLA+ translation cannot preserve round of anything but a whole number or a decimal of a known scale, or the quotient of two such");
    };
    const times = (text: string, places: number) => places === 0 ? signed(text) : `(${this.integer(10n ** BigInt(places))} * ${signed(text)})`;
    const inner = nodeOf(node.left);
    let numerator: string, denominator: string;
    if (inner?.kind === "operation" && inner.operator === "quotient") {
      const left = exact(inner.left), right = exact(inner.right);
      numerator = times(left.text, right.scale + scale);
      denominator = times(right.text, left.scale);
    } else {
      const value = exact(node.left);
      numerator = times(value.text, scale);
      denominator = this.integer(10n ** BigInt(value.scale));
    }
    const [n, d, a, b, q, r] = ["n", "d", "a", "b", "q", "r"].map(name => `${name}${this.next++}`);
    const up = `(IF ${a} >= 0 THEN (${q} + 1) ELSE ${q})`, down = `(IF ${a} >= 0 THEN ${q} ELSE (${q} + 1))`;
    const tie = mode === "half-up" ? up : mode === "half-down" ? down : `(IF (${q} % 2) = 0 THEN ${q} ELSE (${q} + 1))`;
    const chosen = mode === "floor" ? q : mode === "ceiling" ? `(${q} + 1)` : mode === "up" ? up : mode === "down" ? down
      : `(IF (2 * ${r}) < ${b} THEN ${q} ELSE (IF (2 * ${r}) > ${b} THEN (${q} + 1) ELSE ${tie}))`;
    const text = `(LET ${n} == ${numerator} IN LET ${d} == ${denominator} IN LET ${a} == (IF ${d} < 0 THEN (0 - ${n}) ELSE ${n}) IN LET ${b} == (IF ${d} < 0 THEN (0 - ${d}) ELSE ${d}) IN `
      + `LET ${q} == (${a} \\div ${b}) IN LET ${r} == (${a} % ${b}) IN (IF ${r} = 0 THEN ${q} ELSE ${chosen}))`;
    return { scale, text: at => at === scale ? text : `(${this.integer(10n ** BigInt(at - scale))} * ${text})` };
  }

  // Whether an operand is a whole number of the kind `number` holds: an integer field or constant, a length, a linear term of
  // integer fields, or arithmetic and a choice of such.
  private wholeNumber(operand: unknown, names: Names): boolean {
    if (typeof operand === "number") return Number.isSafeInteger(operand);
    if (isTerm(operand)) {
      const data = termData(operand);
      if (data.kind === "linear") return data.parts.every(part => part.measure === "length" || this.wholeSchema(this.schemaRead(part.path, names)));
      if (data.kind === "at") return partsOfMeasureLength(data.measure) || this.wholeSchema(this.atLeaf(data, names));
      return data.measure === "length" || this.wholeSchema(this.schemaRead(data.path, names));
    }
    const node = nodeOf(operand);
    if (node?.kind === "operation" && node.operator === "builtin") { const two = dividedOf(operand); return two === undefined ? answersOf(node.right as string) === "number" && node.right !== "%" : this.wholeNumber(two.left, names) && this.wholeNumber(two.right, names); }
    if (node?.kind === "operation") return (node.operator === "add" || node.operator === "subtract" || node.operator === "multiply" || node.operator === "divide") && this.wholeNumber(node.left, names) && this.wholeNumber(node.right, names);
    if (node?.kind === "choose") return this.wholeNumber(node.yes, names) && this.wholeNumber(node.no, names);
    return false;
  }

  // Keep the existing renderer's text for arithmetic that cannot exceed the
  // safe number range. Otherwise guard every intermediate operation, even if
  // its final result would return to the range (e.g. x*x - x*x).
  private readonly localMagnitudes = new Map<string, bigint>();

  private numberMagnitude(value: unknown, names: Names): bigint {
    const unknown = 9007199254740992n;
    const abs = (n: bigint) => n < 0n ? -n : n;
    if (typeof value === "number" && Number.isSafeInteger(value)) return abs(BigInt(value));
    if (isTerm(value)) {
      const data = termData(value);
      if (data.kind !== "position") return unknown;
      if (data.path.length === 1 && data.measure === "value" && names.has(data.path[0]!)) {
        const magnitude = this.localMagnitudes.get(data.path[0]!);
        if (magnitude !== undefined) return magnitude;
      }
      const schema = this.schemaRead(data.path, names);
      if (!schema) return unknown;
      if (schema.kind === "literal") {
        const literal = (schema as unknown as { value: unknown }).value;
        return typeof literal === "number" && Number.isSafeInteger(literal) ? abs(BigInt(literal)) : unknown;
      }
      if (data.measure !== "length" && schema.kind !== "integer") return unknown;
      const { lower, upper } = integralBounds(schema, data.measure);
      if (!Number.isSafeInteger(lower) || upper === undefined || !Number.isSafeInteger(upper)) return unknown;
      return BigInt(Math.max(Math.abs(lower), Math.abs(upper)));
    }
    const node = nodeOf(value);
    if (node?.kind === "operation" && node.operator === "builtin") { const two = dividedOf(value); return two === undefined ? answersOf(node.right as string) === "number" ? 2n ** 30n : unknown : this.numberMagnitude(two.left, names); }
    if (node?.kind === "operation") return this.operationMagnitude(node.operator, node.left, node.right, names);
    if (node?.kind === "choose") {
      const yes = this.numberMagnitude(node.yes, names), no = this.numberMagnitude(node.no, names);
      return yes > no ? yes : no;
    }
    return unknown;
  }

  private operationMagnitude(operator: string, left: unknown, right: unknown, names: Names): bigint {
    const a = this.numberMagnitude(left, names), b = this.numberMagnitude(right, names);
    if (operator === "add" || operator === "subtract") return a + b;
    if (operator === "multiply") return a * b;
    if (operator === "divide") return a; // only exact division by a nonzero integer
    return 9007199254740992n;
  }

  // BigInt arithmetic must never be silently mixed with numbers. Unlike
  // number arithmetic its intermediate values need not fit the safe range.
  private wholeBigInt(operand: unknown, names: Names): boolean {
    if (typeof operand === "bigint") return true;
    const bigintSchema = (schema: AnySchema | undefined) =>
      schema?.kind === "int64" || schema?.kind === "literal" && typeof (schema as unknown as { value: unknown }).value === "bigint";
    if (isTerm(operand)) {
      const data = termData(operand);
      if (data.kind === "linear") return false;
      if (data.kind === "at") return !partsOfMeasureLength(data.measure) && bigintSchema(this.atLeaf(data, names));
      return data.measure === "value" && bigintSchema(this.schemaRead(data.path, names));
    }
    const node = nodeOf(operand);
    if (node?.kind === "operation") return ["add", "subtract", "multiply", "divide"].includes(node.operator) && this.wholeBigInt(node.left, names) && this.wholeBigInt(node.right, names);
    if (node?.kind === "choose") return this.wholeBigInt(node.yes, names) && this.wholeBigInt(node.no, names);
    return false;
  }

  // Whether a fold's initial value or step answers the kind its accumulator holds: a whole number, or a boolean written as a constant, a field or a choice between such.
  private foldKind(value: unknown, kind: "integer" | "boolean", names: Names): boolean {
    // A fold is held to its own accumulator, and its elements, where it is written.
    const walk = nodeOf(value);
    if (walk?.kind === "fold") return (walk.output as AnySchema).kind === kind;
    if (kind === "integer") return this.wholeNumber(value, names);
    const node = nodeOf(value);
    if (node?.kind === "choose") return this.foldKind(node.yes, kind, names) && this.foldKind(node.no, kind, names);
    if (node?.kind === "operation" && node.operator === "builtin") return answersOf(node.right as string) === "truth";
    if (node) return false;
    if (typeof value === "boolean") return true;
    if (!isTerm(value)) return false;
    const data = termData(value);
    return data.kind === "position" && data.measure === "value" && this.schemaRead(data.path, names)?.kind === "boolean";
  }

  // An integer, or a literal that is a safe whole number.
  private wholeSchema(schema: AnySchema | undefined): boolean {
    if (schema?.kind === "integer") return true;
    return schema?.kind === "literal" && Number.isSafeInteger((schema as unknown as { value: unknown }).value);
  }

  // An integer, a boolean, one of a few names or one written value, or a list or an object of such. What its own rules may refuse is left to `workedAs`.
  private recordOfPlain(schema: AnySchema): boolean {
    if (schema.kind === "array") return this.recordOfPlain((schema as ArraySchema<unknown>).element as AnySchema);
    if (TEXTS.has(schema.kind)) return true;
    return schema.kind === "integer" || schema.kind === "boolean" || schema.kind === "enum" || literalOf(schema) !== undefined || schema.kind === "object" && Object.values((schema as ObjectSchema<ObjectShape>).shape).every(field => this.recordOfPlain(carriedBy(field as AnySchema)));
  }

  // What a field that may be left out holds, where a choice may leave it out: whether it is there, and its value, which is not read where it is not.
  private answersOne(value: unknown, names: Names): string {
    const node = nodeOf(value);
    if (node?.kind !== "choose" || !mayAnswerNone(value)) return value === undefined ? "FALSE" : "TRUE";
    return `(IF ${this.rule(node.condition, names, names.get("") ?? "s")} THEN ${this.finding(node.condition, () => this.answersOne(node.yes, names))} ELSE ${this.finding(node.condition, () => this.answersOne(node.no, names), false)})`;
  }
  private valueOrNone(value: unknown, names: Names, target: AnySchema | undefined): string {
    const node = nodeOf(value);
    if (node?.kind !== "choose" || !mayAnswerNone(value)) return value === undefined ? "0" : this.value(value, names, false, target);
    return `(IF ${this.rule(node.condition, names, names.get("") ?? "s")} THEN ${this.finding(node.condition, () => this.valueOrNone(node.yes, names, target))} ELSE ${this.finding(node.condition, () => this.valueOrNone(node.no, names, target), false)})`;
  }
  private workedOrNone(value: unknown, schema: AnySchema, names: Names): boolean {
    const node = nodeOf(value);
    if (schema.kind !== "optional" || !mayAnswerNone(value)) return this.workedAs(value, carriedBy(schema), names);
    return node?.kind !== "choose" || this.finding(node.condition, () => this.workedOrNone(node.yes, schema, names)) && this.finding(node.condition, () => this.workedOrNone(node.no, schema, names), false);
  }

  // Whether a value is one of such a schema however its choices turn out.
  private workedAs(value: unknown, schema: AnySchema, names: Names): boolean {
    const node = nodeOf(value);
    if (node?.kind === "choose") return this.finding(node.condition, () => this.workedAs(node.yes, schema, names)) && this.finding(node.condition, () => this.workedAs(node.no, schema, names), false);
    if (node?.kind === "fold" && (node.output === schema || this.goesInto(node.output as AnySchema, schema))) return true;
    if (node?.kind === "map") return schema.kind === "array" && schema.invariants.length === 0 && this.goesInto(node.output as AnySchema, (schema as ArraySchema<unknown>).element as AnySchema);
    if (node?.kind === "bind") {
      const outer = this.locals.get(node.name);
      this.locals.set(node.name, node.schema as AnySchema);
      try { return this.workedAs(node.body, schema, new Map([...names, [node.name, node.name]])); } finally { if (outer === undefined) this.locals.delete(node.name); else this.locals.set(node.name, outer); }
    }
    // What a rule of its own may refuse is a value written in the source that it takes, or one a place of the same schema holds.
    if (schema.invariants.length > 0 && !isTerm(value)) return node === undefined && !holdsTerm(value) && schema.parse(value).success;
    if (schema.invariants.length === 0 && (schema.kind === "integer" || schema.kind === "boolean")) return this.foldKind(value, schema.kind, names) && this.neverAbsent(value, names);
    if (isTerm(value)) {
      const data = termData(value), held = data.kind === "position" && data.measure === "value" ? this.schemaRead(data.path, names) : undefined;
      return held !== undefined && this.neverAbsent(value, names) && this.goesInto(carriedBy(held), schema);
    }
    if (schema.kind === "literal") return value === literalOf(schema);
    if (TEXTS.has(schema.kind)) return typeof value === "string" ? schema.parse(value).success && schema.kind === "string" || value === value.normalize("NFC") : node !== undefined && this.scalarOf(value, names) === "text";
    if (schema.kind === "enum") return typeof value === "string" && (schema as EnumSchema<string>).values.includes(value);
    if (schema.kind === "array") {
      const { element } = schema as ArraySchema<unknown>;
      if (node?.kind === "operation") return node.operator === "append" && this.workedAs(node.left, schema, names) && this.workedAs(node.right, element as AnySchema, names);
      return Array.isArray(value) && value.every(item => this.workedAs(item, element as AnySchema, names));
    }
    if (node !== undefined || typeof value !== "object" || value === null || Array.isArray(value)) return false;
    const { shape } = schema as ObjectSchema<ObjectShape>, keys = Object.keys(value);
    return Object.keys(shape).every(key => Object.hasOwn(value, key) || shape[key]!.kind === "optional") && keys.every(key => Object.hasOwn(shape, key) && this.workedOrNone((value as Record<string, unknown>)[key], shape[key] as AnySchema, names));
  }

  // Whether every value of one schema is one of another, which refuses none of its kind, and is parsed by it as it is.
  private goesInto(from: AnySchema, to: AnySchema): boolean {
    if (from === to) return true;
    const one = literalOf(from);
    if (one !== undefined && to.invariants.length === 0) return to.kind === "literal" ? one === literalOf(to) : to.kind === "enum" ? (to as EnumSchema<string>).values.includes(one as string) : to.kind === (typeof one === "number" ? "integer" : typeof one);
    if (to.invariants.length > 0) return false;
    if (from.kind === "enum" && to.kind === "string") return (from as EnumSchema<string>).values.every(value => value === value.normalize("NFC"));
    if (from.kind !== to.kind) return false;
    if (to.kind === "enum") return (from as EnumSchema<string>).values.every(value => (to as EnumSchema<string>).values.includes(value));
    if (to.kind === "array") return this.goesInto((from as ArraySchema<unknown>).element as AnySchema, (to as ArraySchema<unknown>).element as AnySchema);
    if (to.kind !== "object") return to.kind === "integer" || to.kind === "boolean" || TEXTS.has(to.kind);
    const held = (from as ObjectSchema<ObjectShape>).shape, taken = (to as ObjectSchema<ObjectShape>).shape;
    return Object.keys(held).every(key => Object.hasOwn(taken, key)) && Object.entries(taken).every(([key, field]) => !Object.hasOwn(held, key) ? field.kind === "optional"
      : (held[key]!.kind !== "optional" || field.kind === "optional") && this.goesInto(carriedBy(held[key] as AnySchema), carriedBy(field as AnySchema)));
  }
  private holdsElement(array: ArraySchema<unknown>, element: AnySchema): boolean {
    return array.element === element || this.recordOfPlain(element) && this.goesInto(array.element as AnySchema, element);
  }

  // Whether what is worked out reads no field that may be left out. A fold is held to that where it is written.
  private neverAbsent(value: unknown, names: Names): boolean {
    if (isTerm(value)) {
      const data = termData(value);
      return data.kind === "position" && (names.has(data.path[0]!) && !["state", "command"].includes(data.path[0]!) ? this.locals.has(data.path[0]!) && this.neverLeftOut(data.path) : !this.mayBeLeftOut(data.path));
    }
    const node = nodeOf(value);
    if (node?.kind === "choose") return this.neverAbsent(node.yes, names) && this.neverAbsent(node.no, names);
    if (node?.kind === "operation") return this.neverAbsent(node.left, names) && this.neverAbsent(node.right, names);
    return node === undefined || node.kind === "fold";
  }

  // Whether the field at the path, or an object on the way to it, is optional: a bind of it fails on its absence, which the translation does not model.
  private mayBeLeftOut(path: readonly string[]): boolean {
    const rooted = !this.atState && (path[0] === "state" || path[0] === "command");
    let schema: AnySchema | undefined = rooted ? (path[0] === "state" ? this.stateSchema : this.commandSchema) : this.atState ? this.stateSchema : undefined;
    for (const [index, key] of path.entries()) {
      if (rooted && index === 0) continue;
      if (schema?.kind === "optional") return true;
      if (schema?.kind === "variants") return leftOutOfCases(schema as AnyVariantsSchema, path.slice(index));
      schema = schema?.kind === "object" ? (schema as ObjectSchema<ObjectShape>).shape[key] : undefined;
      // A choice around what is read may have found it there.
      if (schema?.kind === "optional" && this.there.has(JSON.stringify(path.slice(0, index + 1)))) schema = carriedBy(schema);
    }
    return schema?.kind === "optional";
  }

  // Whether some case of a sum on the way declares no such field, where nothing around the read is asked which case it is.
  private lackedBySome(path: readonly string[], names: Names): boolean {
    const at = this.atState && !names.has(path[0]!) ? ["state", ...path] : path, root = at[0] === "state" ? this.stateSchema : at[0] === "command" ? this.commandSchema : this.locals.get(at[0]!);
    return root !== undefined && lackedBySome(root, at.slice(1));
  }

  // The schema a term reads in a rule: rooted at `state` or `command` in the update, at the state in an invariant, and unknown inside the elements a paired transition reads.
  private schemaRead(path: readonly string[], names: Names): AnySchema | undefined {
    if (this.pairing) return (path[0] === "before" || path[0] === "after") && this.pairedElement !== undefined ? schemaAtPath(this.pairedElement, path.slice(1)) : undefined;
    if (path.length === 0 && this.selfSchema !== undefined) return this.selfSchema;
    const local = path[0] === undefined ? undefined : this.locals.get(path[0]);
    if (local !== undefined && names.has(path[0]!)) return schemaAtPath(local, path.slice(1));
    if ((path[0] === "state" || path[0] === "command") && names.has(path[0])) return this.schemaAt(path);
    if (path[0] !== undefined && names.has(path[0])) return path[0] === "before" || path[0] === "after" ? this.schemaAt(["state", ...path.slice(1)]) : undefined;
    // Only an invariant of the whole state reads its fields by their names; one of a nested schema reads them from that schema, which this does not know.
    if (this.atState) return path.length === 0 ? this.stateSchema : this.schemaAt(["state", ...path]);
    return this.selfSchema === undefined ? undefined : schemaAtPath(this.selfSchema, path);
  }

  private readonly locals = new Map<string, AnySchema>();
  // The schema whose own invariants are being written: a rule on the value itself reads it.
  private selfSchema: AnySchema | undefined;
  private pairing = false;
  // The schema of one element (or record value) a paired transition reads as `before` and `after`.
  private pairedElement: AnySchema | undefined;
  // Nested records each bind a key of their own, as TLA+ refuses to bind a name twice.
  private recordDepth = 0;
  private readonly decimals: boolean;
  private atState = false;

  // Compiles what reads the state by its field names: the invariants of the machine.
  atTheState<T>(compile: () => T): T {
    this.atState = true;
    try { return compile(); } finally { this.atState = false; }
  }

  // The schema of a field of the state or the command, which a law over the state reads by its name alone.
  private placed(path: readonly string[], names: Names): AnySchema | undefined {
    return this.schemaAt(this.atState && !names.has(path[0]!) ? ["state", ...path] : path);
  }

  private schemaAt(path: readonly string[]): AnySchema | undefined {
    const root = path[0] === "state" ? this.stateSchema : path[0] === "command" ? this.commandSchema : undefined;
    return root && (schemaAtPath(root, path.slice(1)) ?? throughCases(root, path.slice(1)));
  }

  private safeMappedBody(value: unknown, schema: AnySchema, element: string): boolean {
    const node = nodeOf(value);
    if (node?.kind === "choose") return this.safeMappedBody(node.yes, schema, element) && this.safeMappedBody(node.no, schema, element);
    if (node) return false;
    if (isTerm(value)) {
      const data = termData(value);
      return data.kind === "position" && data.path.length === 1 && data.path[0] === element;
    }
    const parsed = schema.parse(value);
    return parsed.success && deepEqual(parsed.value, value);
  }

  condition(value: unknown, names: Names, self: string): string {
    if (value !== null && typeof value === "object" && "kind" in value &&
      ["compare", "relation", "all", "any", "and", "or", "not"].includes(String(value.kind))) return this.rule(value as Rule, names, self);
    return this.value(value, new Map([...names, ["", self]]));
  }

  paired(condition: unknown, each: { readonly path: readonly string[]; readonly by?: string }, kind: string | undefined,
    beforeRoot = "previous", afterRoot = "state"): string {
    const collection = this.schemaAt(["state", ...each.path]) as unknown as { element?: AnySchema; value?: AnySchema } | undefined;
    this.pairing = true;
    this.pairedElement = kind === "record" ? collection?.value : collection?.element;
    try { return this.pairedIn(condition, each, kind, beforeRoot, afterRoot); } finally { this.pairing = false; this.pairedElement = undefined; }
  }

  private pairedIn(condition: unknown, each: { readonly path: readonly string[]; readonly by?: string }, kind: string | undefined,
    beforeRoot: string, afterRoot: string): string {
    const before = each.path.reduce((root, field) => `${root}${access(field)}`, `(${beforeRoot})`);
    const after = each.path.reduce((root, field) => `${root}${access(field)}`, `(${afterRoot})`);
    if (kind === "record") {
      // refusedBy pairs the entries by the field `by` names when it is given, which no key of the record stands for.
      if (each.by !== undefined) throw new SpecificationError("TLA+ translation pairs the entries of a record by their key: write each without by, or pair an array");
      const earlier = `${before}[key]`, later = `${after}[key]`;
      const rule = this.condition(condition, new Map([["before", earlier], ["after", later]]), later);
      return `(\\A key \\in (DOMAIN ${before} \\cap DOMAIN ${after}): ${earlier} = ${later} \\/ (${rule}))`;
    }
    if (kind !== "array" || each.by === undefined) throw new SpecificationError("TLA+ translation cannot pair this collection");
    const key = access(each.by);
    const bi = `${before}[i]`, aj = `${after}[j]`;
    const rule = this.condition(condition, new Map([["before", bi], ["after", aj]]), aj);
    const unique = (collection: string) => `(\\A x, y \\in 1..Len(${collection}): x = y \\/ ${collection}[x]${key} # ${collection}[y]${key})`;
    return `(${unique(before)} /\\ ${unique(after)} /\\ \\A i \\in 1..Len(${before}): \\A j \\in 1..Len(${after}): ${bi}${key} # ${aj}${key} \\/ ${bi} = ${aj} \\/ (${rule}))`;
  }

  schema(schema: AnySchema, value: string): string {
    let type: string;
    switch (schema.kind) {
      case "integer": type = `(${value} \\in Int /\\ ${value} >= ${Number.MIN_SAFE_INTEGER} /\\ ${value} <= ${Number.MAX_SAFE_INTEGER})`; break;
      case "int64": type = `(${value} \\in Int /\\ ${value} >= -9223372036854775808 /\\ ${value} <= 9223372036854775807)`; break;
      case "decimal": {
        if ((schema as unknown as { scale: number | undefined }).scale === undefined) throw new SpecificationError("Inductive proof does not support decimal() without a scale: write decimal(2) or the like, so that a value is a whole count of units");
        type = `(${value} \\in Int /\\ ${value} >= -2147483648 /\\ ${value} <= 2147483647)`; break;
      }
      case "instant": case "time": case "jsDate": {
        const [low, high] = carriedRange[schema.kind];
        type = `(${value} \\in Int /\\ ${value} >= ${wide(low)} /\\ ${value} <= ${wide(high)})`; break;
      }
      case "date": case "datetime": throw new SpecificationError(`Inductive proof does not support ${refusedCalendar(schema.kind)}`);
      case "boolean": type = `${value} \\in BOOLEAN`; break;
      case "string": type = `${value} \\in STRING`; break;
      case "enum": type = `${value} \\in ${set((schema as EnumSchema<string>).values.map(item => this.value(item, new Map())))}`; break;
      case "literal": type = `${value} = ${this.value((schema as LiteralSchema<string | number | boolean | null>).value, new Map())}`; break;
      case "object": {
        const fields = Object.entries((schema as ObjectSchema<ObjectShape>).shape);
        type = fields.length === 0 ? `${value} = {{}}` : `(${this.domainAndFields(fields, [], value)})`;
        break;
      }
      case "variants": {
        const sum = schema as AnyVariantsSchema;
        type = `(${sum.variantTags.map(tag => {
          const fields = sum.variants[tag]!.shape as ObjectShape;
          return `(${value}${access(sum.discriminant)} = ${JSON.stringify(tag)} /\\ ${this.domainAndFields(Object.entries(fields), [sum.discriminant], value)})`;
        }).join(" \\/ ")})`;
        break;
      }
      case "array": {
        const child = (schema as ArraySchema<unknown>).element;
        const bounds = integralBounds(schema, "length");
        type = `(${value} \\in Seq(${this.carrier(child)}) /\\ Len(${value}) >= ${bounds.lower}${bounds.upper === undefined ? "" : ` /\\ Len(${value}) <= ${bounds.upper}`} /\\ \\A i \\in 1..Len(${value}): ${this.schema(child, `${value}[i]`)})`;
        break;
      }
      case "record": {
        const child = (schema as unknown as { value: AnySchema }).value;
        const key = `k${this.recordDepth++}`;
        try { type = `(DOMAIN ${value} \\subseteq STRING /\\ \\A ${key} \\in DOMAIN ${value}: ${this.schema(child, `${value}[${key}]`)})`; } finally { this.recordDepth--; }
        break;
      }
      default: throw new SpecificationError(`Inductive proof does not support ${schema.kind} schema`);
    }
    const outerSelf = this.selfSchema;
    this.selfSchema = schema;
    let constraints: string[];
    try { constraints = schema.invariants.map(rule => this.rule(rule, new Map(), value)); } finally { this.selfSchema = outerSelf; }
    return constraints.length ? `(${type} /\\ ${constraints.join(" /\\ ")})` : type;
  }

  // The keys a record has and the schema of each field. A field that may be left out is in the domain or not: `DOMAIN` holds the keys that are always there, at most the declared
  // ones, and a present optional field has the schema of what it holds.
  private domainAndFields(fields: ReadonlyArray<readonly [string, AnySchema]>, always: readonly string[], value: string): string {
    const optional = fields.filter(([, child]) => child.kind === "optional");
    const required = [...always, ...fields.filter(([, child]) => child.kind !== "optional").map(([field]) => field)];
    const all = [...always, ...fields.map(([field]) => field)];
    const domain = optional.length === 0
      ? `DOMAIN ${value} = ${set(all.map(field => JSON.stringify(field)))}`
      : `${set(required.map(field => JSON.stringify(field)))} \\subseteq DOMAIN ${value} /\\ DOMAIN ${value} \\subseteq ${set(all.map(field => JSON.stringify(field)))}`;
    const constraints = fields.map(([field, child]) => child.kind === "optional"
      ? `(${JSON.stringify(field)} \\in DOMAIN ${value} => ${this.schema((child as OptionalSchema<unknown>).schema as AnySchema, `${value}${access(field)}`)})`
      : this.schema(child, `${value}${access(field)}`));
    return [domain, ...constraints].join(" /\\ ");
  }

  private carrier(schema: AnySchema): string {
    if (schema.kind === "integer" || schema.kind === "int64" || (schema.kind === "decimal" && (schema as unknown as { scale: number | undefined }).scale !== undefined)) return "Int";
    if (CARRIED.has(schema.kind)) return "Int";
    if (schema.kind === "boolean") return "BOOLEAN";
    if (schema.kind === "string") return "STRING";
    if (schema.kind === "enum") return set((schema as EnumSchema<string>).values.map(item => this.value(item, new Map())));
    if (schema.kind === "literal") return set([this.value((schema as LiteralSchema<string | number | boolean | null>).value, new Map())]);
    if (schema.kind === "array") return `Seq(${this.carrier((schema as ArraySchema<unknown>).element)})`;
    if (schema.kind === "object" || schema.kind === "variants") {
      const cases = schema.kind === "object" ? [[[] as string[], (schema as ObjectSchema<ObjectShape>).shape as ObjectShape] as const]
        : (schema as AnyVariantsSchema).variantTags.map(tag => [[(schema as AnyVariantsSchema).discriminant], (schema as AnyVariantsSchema).variants[tag]!.shape as ObjectShape] as const);
      const sets = cases.map(([always, shape], index) => {
        const fields = Object.entries(shape);
        if (![...always, ...fields.map(([name]) => name)].every(isIdentifier) || fields.some(([, child]) => child.kind === "optional")) throw new SpecificationError("Inductive proof cannot quantify an array of objects whose fields include one that may be left out or one TLA+ cannot name");
        const tag = schema.kind === "variants" ? [`${always[0]}: {${JSON.stringify((schema as AnyVariantsSchema).variantTags[index])}}`] : [];
        const parts = [...tag, ...fields.map(([name, child]) => `${name}: ${this.carrier(child)}`)];
        return parts.length === 0 ? "{{{}}}" : `[${parts.join(", ")}]`;
      });
      return sets.join(" \\cup ");
    }
    throw new SpecificationError(`Inductive proof cannot quantify an array of ${schema.kind}`);
  }

  // How many rules enclose the value being written: only a comparison reads -0 as 0. A -0 that becomes a state is a change to `deepEqual`
  // (`checkMachine` counts a step from 0 to -0 as a change, TLC sees none), so there it is refused.
  private reading = 0;

  rule(rule: Rule, names: Names, self = "s"): string {
    this.reading++;
    try { return this.ruled(rule, names, self); } finally { this.reading--; }
  }

  private ruled(rule: Rule, names: Names, self: string): string {
    if (rule.kind === "compare") {
      // A comparison holds where a side is absent, as an index outside the list reads: the sides picked by an index are in range, or the comparison holds.
      const picked = [rule.left, rule.right].flatMap(side => isTerm(side) && termData(side).kind === "at" ? [termData(side) as AtTermData] : []);
      const text = this.compared(rule, names, self);
      if (picked.length === 0) return text;
      const operands = new Map([...names, ["", self]]);
      return `(${picked.map(data => `~${this.atParts(data, operands).inRange}`).join(" \\/ ")} \\/ ${text})`;
    }
    return this.ruledOther(rule, names, self);
  }

  private compared(rule: Extract<Rule, { kind: "compare" }>, names: Names, self: string): string {
    {
      const operands = new Map([...names, ["", self]]);
      const exact = this.decimalComparison(rule, operands);
      if (exact !== undefined) return exact;
      const order = this.comparable(rule, names);
      const operator = rule.operator === "==" ? "=" : rule.operator === "!=" ? "#" : rule.operator;
      const left = this.value(rule.left, operands), right = this.value(rule.right, operands);
      if (order === "text") return this.ranked = true, `((CHOOSE i \\in 1..Len(Rank): Rank[i] = ${left}) ${operator} (CHOOSE i \\in 1..Len(Rank): Rank[i] = ${right}))`;
      if (order === "boolean") return operator === "<=" || operator === ">=" ? `(${left} = ${right})` : `((${left} = ${right}) /\\ FALSE)`;
      return `(${left} ${operator} ${right})`;
    }
  }

  private ruledOther(rule: Exclude<Rule, { kind: "compare" }>, names: Names, self: string): string {
    if (rule.kind === "relation") {
      const operands = new Map([...names, ["", self]]);
      // hasKey and includes compare the key or element exactly (`deepEqual`), so a constant is written as inside an array.
      const subject = this.value(rule.subject, operands), other = this.exactly(() => this.value(rule.other, operands));
      if (rule.relation === "hasKey") return `(${other} \\in DOMAIN ${subject})`;
      if (rule.relation === "includes") {
        const held = this.shapeOf(rule.subject, names), looked = this.shapeOf(rule.other, names);
        const element = held !== undefined && "schema" in held ? unwrapped(held.schema) : undefined;
        if (element?.kind === "array" && looked !== undefined && ("schema" in looked ? schemasMix((element as ArraySchema<unknown>).element as AnySchema, looked.schema) : literalMixes((element as ArraySchema<unknown>).element as AnySchema, looked.value))) throw new SpecificationError(MIXED_EMPTY);
        // A fresh index: an enclosing quantifier of a paired transition may already bind i.
        const index = `element${this.next++}`;
        return `(\\E ${index} \\in 1..Len(${subject}): ${subject}[${index}] = ${other})`;
      }
      if (!this.tabulates) throw new SpecificationError(`TLA+ translation does not read ${rule.relation}: strings are no sequences there`);
      return this.tabled(rule.relation, [rule.subject, rule.other], undefined, operands, true);
    }
    if (rule.kind === "not") return `~(${this.rule(rule.rule, names, self)})`;
    if ((rule.kind === "and" || rule.kind === "or") && rule.rules.length === 0) return rule.kind === "and" ? "TRUE" : "FALSE";
    if (rule.kind === "and" || rule.kind === "or") return `(${rule.rules.map(child => this.rule(child, names, self)).join(rule.kind === "and" ? " /\\ " : " \\/ ")})`;
    const variable = `element${this.next++}`;
    const bound = this.value(rule.of, new Map([...names, ["", self]]));
    const collection = `1..Len(${bound})`;
    const elements = new Map([...names, [rule.element, `${bound}[${variable}]`]]);
    return `(\\${rule.kind === "all" ? "A" : "E"} ${variable} \\in ${collection}: ${this.rule(rule.each, elements, self)})`;
  }

  // A comparison with a decimal in it, written on integers: each side is counted in units of the finest scale among them (m), so that
  // `a < b` holds of the integers exactly where it holds of the decimals (lean/ChiselTla/Decimal.lean). A decimal of no scale, or an
  // operand that is no number, is refused, since TypeScript compares those another way.
  private decimalComparison(rule: Extract<Rule, { kind: "compare" }>, names: Names): string | undefined {
    const left = this.unitsOf(rule.left, names), right = this.unitsOf(rule.right, names);
    if (left === undefined || right === undefined) {
      if ((left?.decimal ?? false) || (right?.decimal ?? false)) throw new SpecificationError("TLA+ translation compares a decimal only with a number, a decimal or an integer field of a known scale");
      return undefined;
    }
    if (!left.decimal && !right.decimal) return undefined;
    const scale = Math.max(left.scale, right.scale);
    const operator = rule.operator === "==" ? "=" : rule.operator === "!=" ? "#" : rule.operator;
    return `(${left.text(scale)} ${operator} ${right.text(scale)})`;
  }

  // An operand counted in units: its scale, whether it is a decimal (or a number with places), and how it is written at a finer scale.
  private unitsOf(operand: unknown, names: Names): { scale: number; decimal: boolean; text: (scale: number) => string } | undefined {
    const scaled = (text: string, scale: number) => (at: number) => at === scale ? text : `(${this.integer(10n ** BigInt(at - scale))} * ${text})`;
    const constant = digitsOf(operand);
    if (constant !== undefined && !isTerm(operand)) {
      return { scale: constant.places, decimal: isDecimal(operand) || constant.places > 0, text: at => this.integer(unitsAt(constant, at)!) };
    }
    if (!isTerm(operand)) return undefined;
    const data = termData(operand);
    if (data.kind === "at") return partsOfMeasureLength(data.measure) || this.wholeSchema(this.atLeaf(data, names)) ? { scale: 0, decimal: false, text: scale => `(${this.integer(10n ** BigInt(scale))} * ${this.atParts(data, names).text})` } : undefined;
    const positionScale = (path: readonly string[], measure: string): { scale: number; decimal: boolean } | undefined => {
      if (measure === "length") return { scale: 0, decimal: false };
      const schema = this.schemaRead(path, names);
      if (schema === undefined && this.decimals) throw new SpecificationError(`TLA+ translation cannot tell the scale of ${["$", ...path].join(".")}, and the machine holds decimals: a decimal there would be compared in the wrong units`);
      if (schema?.kind === "integer") return { scale: 0, decimal: false };
      if (schema?.kind === "decimal") {
        const scale = (schema as unknown as { scale: number | undefined }).scale;
        return scale === undefined ? undefined : { scale, decimal: true };
      }
      return undefined;
    };
    if (data.kind === "position") {
      const found = positionScale(data.path, data.measure);
      return found === undefined ? undefined : { ...found, text: scaled(this.position(data.path, data.measure, names), found.scale) };
    }
    const offset = digitsOf(data.constant);
    const parts = data.parts.map(part => ({ part, found: positionScale(part.path, part.measure) }));
    if (offset === undefined || parts.some(item => item.found === undefined)) return undefined;
    const scale = Math.max(offset.places, ...parts.map(item => item.found!.scale));
    return {
      scale,
      decimal: isDecimal(data.constant) || offset.places > 0 || parts.some(item => item.found!.decimal),
      text: at => `(${[...parts.map(({ part, found }) => {
        const weight = BigInt(part.coefficient as number) * 10n ** BigInt(at - found!.scale);
        const value = this.position(part.path, part.measure, names);
        return weight === 1n ? value : `(${this.integer(weight)} * ${value})`;
      }), this.integer(unitsAt(offset, at)!)].join(" + ")})`,
    };
  }

  // What TLC can compare: integers order, and for the proof engine a sequence or a record is never compared with null, which is the empty set there.
  private comparable(rule: Extract<Rule, { kind: "compare" }>, names: Names): "integer" | "text" | "boolean" {
    const kindOf = (operand: unknown): string | undefined => {
      if (operand === null) return "null";
      if (isTerm(operand)) {
        const data = termData(operand);
        if (data.kind === "at") return partsOfMeasureLength(data.measure) ? "integer" : this.atLeaf(data, names).kind;
        if (data.kind !== "position") return undefined;
        if (data.measure === "length") return "integer";
        const schema = this.schemaRead(data.path, names);
        if (schema === undefined) return undefined;
        if (schema.kind === "literal" && (schema as LiteralSchema<string | number | boolean | null>).value === null) return "null";
        if (schema.kind === "object" && Object.keys((schema as ObjectSchema<ObjectShape>).shape).length === 0) return "empty object";
        return schema.kind === "int64" || (this.proving && CARRIED.has(schema.kind)) ? "integer" : schema.kind;
      }
      if (this.proving && carriedUnits(operand) !== undefined) return "integer";
      return typeof operand === "number" || typeof operand === "bigint" ? "integer" : typeof operand === "string" ? "string" : typeof operand === "boolean" ? "boolean" : Array.isArray(operand) ? "array" : undefined;
    };
    const left = kindOf(rule.left), right = kindOf(rule.right);
    if ((rule.operator === "==" || rule.operator === "!=") && this.mixesArrayWithEmptyObject(rule.left, rule.right, names)) throw new SpecificationError(MIXED_EMPTY);
    let order: "integer" | "text" | "boolean" = "integer";
    if (rule.operator !== "==" && rule.operator !== "!=") {
      const text = (kind?: string) => kind === "string" || kind === "enum" ? "text" : kind;
      const kinds = [text(left), text(right)].filter(kind => kind !== undefined), first = kinds[0];
      if (kinds.some(kind => kind !== first || !(first === "integer" || (!this.proving && (first === "text" || first === "boolean"))))) {
        throw new SpecificationError(`TLA+ translation cannot order ${left ?? "a value"} with ${right ?? "a value"} by ${rule.operator}: it orders integers, strings, enums and booleans of one kind. Compare with == or !=`);
      }
      if (first === "boolean" && (left === undefined || right === undefined))
        throw new SpecificationError("TLA+ translation cannot order a Boolean with an operand whose field kind is unknown or absent");
      if (first === "text" || first === "boolean") order = first;
    }
    const sequenceOrRecord = (kind: string | undefined) => kind === "array" || kind === "object" || kind === "variants";
    if (this.proving && ((left === "null" && sequenceOrRecord(right)) || (right === "null" && sequenceOrRecord(left)))) {
      throw new SpecificationError("TLA+ translation cannot compare a sequence or a record with null: null is the empty set there, and TLC refuses to compare a set with them. Compare with a case of a sum instead");
    }
    return order;
  }

  // What an operand holds as far as the comparison can tell: the schema of a position it reads, or the value it is written as. Null and anything it cannot read hold none.
  private shapeOf(operand: unknown, names: Names): { schema: AnySchema } | { value: unknown } | undefined {
    if (operand === null) return undefined;
    if (isTerm(operand)) {
      const data = termData(operand);
      if (data.kind !== "position" || data.measure !== "value") return undefined;
      const schema = this.schemaRead(data.path, names);
      return schema === undefined ? undefined : { schema };
    }
    return { value: operand };
  }

  // The empty object is `<<>>`, the empty sequence's text, and TLC finds the two equal where TypeScript's deepEqual does not: so a comparison of two values is
  // refused where, at any depth, an array of one meets an object of the other that may hold no field.
  private mixesArrayWithEmptyObject(left: unknown, right: unknown, names: Names): boolean {
    const a = this.shapeOf(left, names), b = this.shapeOf(right, names);
    if (a === undefined || b === undefined) return false;
    if ("schema" in a && "schema" in b) return schemasMix(a.schema, b.schema);
    if ("schema" in a && "value" in b) return literalMixes(a.schema, b.value);
    if ("value" in a && "schema" in b) return literalMixes(b.schema, a.value);
    return false;
  }

  rankLines(): string[] {
    if (!this.ranked) return [];
    const table = [...this.strings].sort(compareText);
    return [`Rank == <<${table.map(item => tlaString(item)).join(", ")}>>`];
  }

  // The element of a list a value of the state picks, as TLA+ reads a sequence (from 1): the text of it and of the index being inside the list.
  // Only a value TLA+ and TypeScript compare alike is read; anything else is refused by name, which leaves the check undetermined.
  private atLeaf(data: AtTermData, names: Names): AnySchema {
    const where = `${["$", ...data.list].join(".")}.$at(${["$", ...(data.index.kind === "position" ? data.index.path : [])].join(".")})`;
    const list = this.schemaRead(data.list, names);
    if (list?.kind !== "array" || this.mayBeLeftOutRead(data.list)) throw new SpecificationError(`TLA+ translation reads ${where} only of a list that is always present`);
    if (pathsOf(data.index).some(path => this.mayBeLeftOutRead(path))) throw new SpecificationError(`TLA+ translation reads ${where} only by an index that is always present`);
    let leaf = (list as ArraySchema<unknown>).element as AnySchema;
    for (const key of data.rest) {
      if (leaf.kind !== "object" || !Object.hasOwn((leaf as ObjectSchema<ObjectShape>).shape, key)) throw new SpecificationError(`TLA+ translation reads ${where}.${data.rest.join(".")} only through the fields its elements declare`);
      leaf = (leaf as ObjectSchema<ObjectShape>).shape[key]!;
    }
    if (!["integer", "boolean", "string", "enum"].includes(leaf.kind)) throw new SpecificationError(`TLA+ translation reads ${where} only where the element is an integer, a boolean, a string or an enum, not a ${leaf.kind}`);
    return leaf;
  }

  private atParts(data: AtTermData, names: Names): { text: string; inRange: string; leaf: AnySchema } {
    const leaf = this.atLeaf(data, names);
    const array = this.position(data.list, "value", names);
    const index = this.term(data.index, names);
    const read = data.rest.reduce((current, part) => `${current}${access(part)}`, `${array}[${index} + 1]`);
    return { text: partsOfMeasureLength(data.measure) ? `Len(${read})` : read, inRange: `(${index} \\in Int /\\ 0 <= ${index} /\\ ${index} < Len(${array}))`, leaf };
  }

  private mayBeLeftOutRead(path: readonly string[]): boolean {
    return path.length > 0 && this.mayBeLeftOut(path);
  }

  term(data: TermData, names: Names): string {
    if (data.kind === "at") return this.atParts(data, names).text;
    if (data.kind === "linear") {
      if (!Number.isSafeInteger(data.constant)) throw new SpecificationError("TLA+ translation requires integer arithmetic");
      const constant = this.integer(data.constant as number);
      const parts = data.parts.map(part => {
        if (!Number.isSafeInteger(part.coefficient)) throw new SpecificationError("TLA+ translation requires integer coefficients");
        const value = this.position(part.path, part.measure, names);
        return part.coefficient === 1 ? value : `(${this.integer(part.coefficient as number)} * ${value})`;
      });
      return `(${[...parts, constant].join(" + ")})`;
    }
    return this.position(data.path, data.measure, names);
  }

  position(path: readonly string[], measure: string, names: Names): string {
    if (measure !== "value" && measure !== "length") throw new SpecificationError(`TLA+ translation does not support measure ${measure}`);
    const named = names.get(path[0] ?? "");
    const root = named ?? names.get("");
    if (root === undefined) throw new SpecificationError(`TLA+ translation cannot resolve term ${path.join(".")}`);
    const first = named === undefined ? 0 : 1;
    // A place of a list read by its number, which TLA+ counts from one. TLC stops at one past its end, as at a field left out.
    const at = (part: string, index: number) => /^\d+$/.test(part) && unwrapped(this.schemaRead(path.slice(0, first + index), names))?.kind === "array" ? `[${Number(part) + 1}]` : access(part);
    const read = path.slice(first).reduce((current, part, index) => `${current}${at(part, index)}`, root);
    return measure === "length" ? `Len(${read})` : read;
  }
}

const holdsTerm = (value: unknown): boolean => isTerm(value) || nodeOf(value) !== undefined || typeof value === "object" && value !== null && Object.values(value).some(holdsTerm);
// What a field holds where it is there. A field that may be left out is copied with the record around it only: read on its own, TLC would work out
// which fields a record has without noticing that what one of them holds is absent.
const carriedBy = (schema: AnySchema): AnySchema => schema.kind === "optional" ? (schema as OptionalSchema<unknown>).schema as AnySchema : schema;
// The scale of the decimal a schema holds (through an optional), where it has one.
function decimalScaleOf(schema: AnySchema | undefined): number | undefined {
  const inner = unwrapped(schema);
  return inner?.kind === "decimal" ? (inner as unknown as { scale: number | undefined }).scale : undefined;
}

// The schema under every layer of optional.
function unwrapped(schema: AnySchema | undefined): AnySchema | undefined {
  let inner = schema;
  while (inner?.kind === "optional") inner = (inner as unknown as { schema: AnySchema }).schema;
  return inner;
}

const MIXED_EMPTY = "TLA+ translation cannot compare an object whose fields may all be left out with an array: the object with no field and the empty array are both <<>> in TLA+ and compare equal, which TypeScript tells apart. Compare values of one kind";

function mayHoldNoField(schema: AnySchema | undefined): boolean {
  const inner = unwrapped(schema);
  if (inner?.kind === "record") return true;
  if (inner?.kind !== "object") return false;
  const fields = Object.values((inner as ObjectSchema<ObjectShape>).shape) as AnySchema[];
  return fields.length > 0 && fields.every(field => field.kind === "optional");
}

// The one value of a literal schema that TLA+ writes as TypeScript holds it: a text, a truth or a whole number.
function literalOf(schema: AnySchema): string | boolean | number | undefined {
  const value = schema.kind === "literal" ? (schema as unknown as { value: unknown }).value : undefined;
  return typeof value === "string" || typeof value === "boolean" || typeof value === "number" && Number.isSafeInteger(value) && !Object.is(value, -0) ? value : undefined;
}

function holdsRational(schema: AnySchema): boolean {
  return schema.kind === "rational" || schema.kind === "array" && holdsRational((schema as ArraySchema<unknown>).element as AnySchema)
    || schema.kind === "optional" && holdsRational(carriedBy(schema)) || fieldsUnder(schema).some(shape => Object.values(shape).some(field => holdsRational(field as AnySchema)));
}

// Whether a value written for a field is none, or a choice that may come to none.
function mayAnswerNone(value: unknown): boolean {
  const node = nodeOf(value);
  return value === undefined || node?.kind === "choose" && (mayAnswerNone(node.yes) || mayAnswerNone(node.no));
}

// The shapes of the fields under each name an object, a sum's cases or a record hold.
function fieldsUnder(schema: AnySchema): ObjectShape[] {
  if (schema.kind === "object") return [(schema as ObjectSchema<ObjectShape>).shape];
  if (schema.kind === "variants") { const sum = schema as AnyVariantsSchema; return sum.variantTags.map(tag => sum.variants[tag]!.shape as ObjectShape); }
  return [];
}

// Whether, at some depth, an array of one schema lines up with an object of the other that may hold no field.
function schemasMix(a: AnySchema | undefined, b: AnySchema | undefined): boolean {
  const x = unwrapped(a), y = unwrapped(b);
  if (x === undefined || y === undefined) return false;
  if ((x.kind === "array" && mayHoldNoField(y)) || (y.kind === "array" && mayHoldNoField(x))) return true;
  if (x.kind === "array" && y.kind === "array") return schemasMix((x as ArraySchema<unknown>).element as AnySchema, (y as ArraySchema<unknown>).element as AnySchema);
  const valueOf = (schema: AnySchema) => schema.kind === "record" ? [(schema as unknown as { value: AnySchema }).value] : undefined;
  const xs = valueOf(x), ys = valueOf(y);
  if (xs !== undefined && ys !== undefined) return schemasMix(xs[0], ys[0]);
  if (xs !== undefined) return fieldsUnder(y).some(shape => Object.values(shape).some(child => schemasMix(xs[0], child as AnySchema)));
  if (ys !== undefined) return fieldsUnder(x).some(shape => Object.values(shape).some(child => schemasMix(child as AnySchema, ys[0])));
  const shapesY = fieldsUnder(y);
  return fieldsUnder(x).some(left => shapesY.some(right => Object.keys(left).some(key => key in right && schemasMix(left[key] as AnySchema, right[key] as AnySchema))));
}

// The same for a schema against a value written as a literal.
function literalMixes(schema: AnySchema | undefined, value: unknown): boolean {
  const inner = unwrapped(schema);
  if (inner === undefined) return false;
  if (Array.isArray(value)) {
    if (mayHoldNoField(inner)) return true;
    return inner.kind === "array" && value.some(item => literalMixes((inner as ArraySchema<unknown>).element as AnySchema, item));
  }
  if (value !== null && typeof value === "object") {
    const entries = Object.entries(value);
    if (inner.kind === "record") return entries.some(([, item]) => literalMixes((inner as unknown as { value: AnySchema }).value, item));
    return entries.some(([key, item]) => fieldsUnder(inner).some(shape => key in shape && literalMixes(shape[key] as AnySchema, item)));
  }
  return false;
}

function emptyFunction(schema: AnySchema | undefined): boolean {
  const inner = unwrapped(schema);
  return inner?.kind === "record" || (inner?.kind === "object" && Object.keys((inner as ObjectSchema<ObjectShape>).shape).length > 0);
}

function elementTarget(schema: AnySchema | undefined): AnySchema | undefined {
  const inner = unwrapped(schema);
  return inner?.kind === "array" ? (inner as ArraySchema<unknown>).element as AnySchema : undefined;
}

// A schema of an array of `element`, for the commands an update emits.
function arrayOf(element: AnySchema): AnySchema {
  return { kind: "array", element } as unknown as AnySchema;
}

// The schema a field of an object literal is stored under: the field of the object, of the case a sum's literal names, or the value of a record.
function fieldTarget(schema: AnySchema | undefined, key: string, literal: Record<string, unknown>): AnySchema | undefined {
  const inner = unwrapped(schema);
  if (inner?.kind === "object") return (inner as ObjectSchema<ObjectShape>).shape[key] as AnySchema | undefined;
  if (inner?.kind === "record") return (inner as unknown as { value: AnySchema }).value;
  if (inner?.kind === "variants") {
    const sum = inner as AnyVariantsSchema;
    const tag = literal[sum.discriminant];
    return typeof tag === "string" ? (sum.variants[tag]?.shape as ObjectShape | undefined)?.[key] as AnySchema | undefined : undefined;
  }
  return undefined;
}

// Signed 64-bit literals; the checker uses wider intermediate arithmetic.
function tlaInteger(value: number | bigint): string {
  if (BigInt(value) > 9223372036854775807n || BigInt(value) < -9223372036854775808n) throw new SpecificationError(`TLA+ translation cannot represent the integer ${value}: the supported range is -9223372036854775808 to 9223372036854775807. Narrow the range of the field, or check the machine with checkMachine`);
  return String(value);
}

// A TLA+ string escapes only \", \\, \t, \n, \f and \r, and holds no lone surrogate; JSON.stringify writes every other control character as \uXXXX, which TLC refuses to read.
function tlaString(value: string): string {
  const found = /[\u0000-\u0008\u000b\u000e-\u001f]/.exec(value);
  if (found !== null) throw new SpecificationError(`TLA+ translation cannot write the string ${JSON.stringify(value)}: the control character U+${found[0].charCodeAt(0).toString(16).padStart(4, "0").toUpperCase()} has no TLA+ escape. Use a visible character, or check the machine with checkMachine`);
  if (!value.isWellFormed()) throw new SpecificationError(`TLA+ translation cannot write the string ${JSON.stringify(value)}: it holds an unpaired surrogate`);
  return JSON.stringify(value);
}

function isIdentifier(value: string): boolean {
  return /^[A-Za-z][A-Za-z0-9_]*$/.test(value);
}

// What the cases of a sum that declare a field hold there. Two that hold it otherwise are read by the kind they share, with no bound of either; TLC stops where a case has no such field, as at any field left out.
function throughCases(schema: AnySchema, path: readonly string[]): AnySchema | undefined {
  const held = carriedBy(schema), [key, ...rest] = path;
  if (key === undefined) return held;
  if (held.kind === "object") { const field = (held as ObjectSchema<ObjectShape>).shape[key] as AnySchema | undefined; return field && throughCases(field, rest); }
  if (held.kind !== "variants") return undefined;
  const sum = held as AnyVariantsSchema;
  if (key === sum.discriminant) return undefined;
  const found = new Set(sum.variantTags.flatMap(tag => { const field = (sum.variants[tag]!.shape as ObjectShape)[key] as AnySchema | undefined; return field === undefined ? [] : [throughCases(field, rest)]; }));
  const [first, ...others] = found;
  if (first === undefined || others.length === 0) return first;
  return others.every(other => other?.kind === first.kind) ? ({ integer: int(), boolean: boolean(), string: string() } as Record<string, AnySchema>)[first.kind] : undefined;
}
function lackedBySome(schema: AnySchema, path: readonly string[]): boolean {
  const held = carriedBy(schema), [key, ...rest] = path;
  if (key === undefined) return false;
  if (held.kind === "object") { const field = (held as ObjectSchema<ObjectShape>).shape[key] as AnySchema | undefined; return field !== undefined && lackedBySome(field, rest); }
  if (held.kind !== "variants" || key === (held as AnyVariantsSchema).discriminant) return false;
  const sum = held as AnyVariantsSchema;
  return sum.variantTags.some(tag => { const shape = sum.variants[tag]!.shape as ObjectShape; return !Object.hasOwn(shape, key) || lackedBySome(shape[key] as AnySchema, rest); });
}
function leftOutOfCases(schema: AnySchema, path: readonly string[]): boolean {
  if (schema.kind === "optional") return true;
  const [key, ...rest] = path;
  if (key === undefined) return false;
  const shapes = schema.kind === "variants" ? (schema as AnyVariantsSchema).variantTags.map(tag => (schema as AnyVariantsSchema).variants[tag]!.shape as ObjectShape) : schema.kind === "object" ? [(schema as ObjectSchema<ObjectShape>).shape] : [];
  return shapes.some(shape => Object.hasOwn(shape, key) && leftOutOfCases(shape[key] as AnySchema, rest));
}

// A record is a function on its field names, so a field TLA+ cannot name is read by its name as a string.
function partsOfMeasureLength(measure: string): boolean {
  if (measure !== "value" && measure !== "length") throw new SpecificationError(`TLA+ translation does not support measure ${measure}`);
  return partsOfMeasure(measure).reading === "length";
}

function access(field: string): string {
  return isIdentifier(field) ? `.${field}` : `[${JSON.stringify(field)}]`;
}

