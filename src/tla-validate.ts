// Compare TLC's reading of Step and the emitted laws with the runtime on the
// same inputs. Render the expected values independently of the compiler.
import { SpecificationError } from "./behavior.js";
import { listedStarts } from "./initial.js";
import { check, formatValue } from "tla-ts";
import { domainOf } from "./domain.js";
import { EvaluationLimit } from "./exact.js";
import { evaluateCommand } from "./machine.js";
import type { EvaluatedCommand, Machine } from "./machine.js";
import { preconditionFailure } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { isDecimal } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { tagOf } from "./schema.js";
import type { TlaModule } from "./tla.js";
import { checks, refusedBy } from "./world.js";

export const VALIDATION_PAIR_LIMIT = 20000;

export interface TranslationValidation {
  // `validated` covers all pairs on the sequential walk. `sampled` covers a subset.
  // Neither counts configurations created by merging concurrent writes.
  readonly status: "validated" | "sampled";
  readonly pairs: number;
  readonly of: number;
  // An independent goal or terminal predicate could not be evaluated.
  readonly unread?: readonly { readonly operator: string; readonly reason: string }[];
  // The negated goal is also valid at any writes omitted by a whole-command step.
  readonly coveredGoals?: readonly string[];
}

export interface TranslationMismatch {
  readonly what: "step" | "accepts what TypeScript refuses" | "invariant" | "goal" | "terminal" | "transition" | "precondition" | "state domain" | "command domain" | "initial configuration" | "outcomes" | "scheduler";
  readonly invariant?: string;
  readonly goal?: string;
  readonly transition?: string;
  readonly precondition?: string;
  readonly after?: unknown;
  readonly stopped?: boolean;
  readonly state?: unknown;
  readonly command?: unknown;
  readonly expected?: string;
  readonly translated?: string;
}

export type ValidationOutcome =
  | { readonly kind: "agrees"; readonly validation: TranslationValidation }
  | { readonly kind: "mismatch"; readonly mismatches: readonly TranslationMismatch[]; readonly validation: TranslationValidation }
  | { readonly kind: "unvalidated"; readonly reason: string };

// A value as TLA+ writes it: a record by its field names, a sequence for an array, the model value `Null` for null.
// A decimal is the integer count of units of the scale of the schema that holds it, counted here with the decimal's own arithmetic
// (the translator reads the digits of its text instead), so that a fault in either shows as a pair that disagrees.
export function render(value: unknown, depth = 0, schema?: AnySchema): string {
  if (value === null) return "Null";
  if (schema?.kind === "optional") return render(value, depth, (schema as unknown as { schema: AnySchema }).schema);
  if (schema?.kind === "decimal" && isDecimal(value)) {
    const scale = (schema as unknown as { scale: number | undefined }).scale;
    // The text of the value moved point by point, never multiplied: Decimal arithmetic rounds past its precision, and the units are exact.
    if (scale !== undefined) {
      const [whole = "0", fraction = ""] = value.toFixed().split(".");
      return String(BigInt(`${whole}${fraction.padEnd(scale, "0")}`));
    }
  }
  if (schema?.kind === "array" && Array.isArray(value)) return `<<${value.map(item => render(item, depth, (schema as unknown as { element: AnySchema }).element)).join(", ")}>>`;
  if ((schema?.kind === "object" || schema?.kind === "variants") && value !== null && typeof value === "object" && !Array.isArray(value)) {
    const sum = schema as unknown as { discriminant?: string; variants?: Record<string, { shape: Record<string, AnySchema> }>; shape?: Record<string, AnySchema> };
    const tag = sum.discriminant === undefined ? undefined : (value as Record<string, unknown>)[sum.discriminant];
    const shape = schema.kind === "object" ? sum.shape : typeof tag === "string" ? sum.variants?.[tag]?.shape : undefined;
    if (shape !== undefined) return renderFields(Object.entries(value as object).map(([name, item]) => [name, render(item, depth + 1, shape[name])] as const), depth, Object.keys(shape).length > 0 ? "<<>>" : "{{}}");
  }
  if (schema?.kind === "record" && value !== null && typeof value === "object" && !Array.isArray(value) && Object.keys(value).length === 0) return "<<>>";
  if (typeof value === "string") return JSON.stringify(value);
  if (typeof value === "boolean") return value ? "TRUE" : "FALSE";
  if (typeof value === "number" || typeof value === "bigint") return String(value);
  if (Array.isArray(value)) return `<<${value.map(item => render(item, depth)).join(", ")}>>`;
  return renderFields(Object.entries(value as object).map(([name, item]) => [name, render(item, depth)] as const), depth);
}

// A record from its field names and the text of each value.
// With no field to write it is the empty function when the schema declares fields (all of them optional), the set {{}} when it declares none.
function renderFields(fields: readonly (readonly [string, string])[], depth: number, empty = "{{}}"): string {
  if (fields.length === 0) return empty;
  if (fields.every(([name]) => /^[A-Za-z][A-Za-z0-9_]*$/.test(name))) return `[${fields.map(([name, text]) => `${name} |-> ${text}`).join(", ")}]`;
  const key = `key${depth}`;
  return `[${key} \\in {${fields.map(([name]) => JSON.stringify(name)).join(", ")}} |-> CASE ${fields.map(([name, text]) => `${key} = ${JSON.stringify(name)} -> ${text}`).join(" [] ")}]`;
}

interface Expected<State, Command> {
  readonly text: string;
  readonly plan?: EvaluatedCommand<State, Command>;
}

function renderCommands<State, Command>(machine: Machine<State, Command>, commands: unknown): string {
  return Array.isArray(commands) ? `<<${commands.map(command => render(command, 0, machine.command as AnySchema)).join(", ")}>>` : render(commands);
}

function expectedStep<State, Command>(machine: Machine<State, Command>, state: State, command: Command): Expected<State, Command> {
  let plan: EvaluatedCommand<State, Command>;
  try { plan = evaluateCommand(machine, state, command); }
  catch { return { text: "{}" }; }
  const stateText = (value: unknown) => render(value, 0, machine.state as AnySchema);
  const commands = renderCommands(machine, plan.commands);
  if (plan.effects === undefined) return { text: `[state |-> ${stateText(plan.state)}, commands |-> ${commands}]`, plan };
  const effects = plan.effects.map(item => {
    const hasFailure = Object.hasOwn(item, "failure");
    return `[name |-> ${render(item.name)}, state |-> ${stateText(item.state)}, hasFailure |-> ${render(hasFailure)}, failure |-> ${hasFailure ? stateText(item.failure) : "0"}, ifUnchanged |-> ${render(item.ifUnchanged)}, hasWrites |-> ${render(item.writes !== undefined)}, writes |-> ${render(item.writes ?? [])}]`;
  });
  return { text: `[effects |-> <<${effects.join(", ")}>>, commands |-> ${commands}]`, plan };
}

// The states the machine can reach, by TypeScript's own reading of it: every state an effect or a failure leaves counts.
function reachable<State, Command>(machine: Machine<State, Command>, commands: readonly Command[], limit: number, domainLimit = 10000) {
  const seen = new Map<string, State>();
  const queue: State[] = [];
  const add = (state: State): boolean => {
    const key = render(state, 0, machine.state as AnySchema);
    if (seen.has(key)) return true;
    if (seen.size >= limit) return false;
    seen.set(key, state);
    queue.push(state);
    return true;
  };
  const starts = listedStarts<State>(machine, "the translation validation", domainLimit);
  let complete = starts.every(add);
  for (let at = 0; complete && at < queue.length; at++) {
    for (const command of commands) {
      let plan: EvaluatedCommand<State, Command>;
      try { plan = evaluateCommand(machine, queue[at]!, command); }
      catch { continue; }
      if (plan.effects === undefined) complete &&= add(plan.state as State);
      else for (const item of plan.effects) {
        complete &&= add(item.state);
        if (Object.hasOwn(item, "failure")) complete &&= add(item.failure as State);
      }
      if (!complete) break;
    }
  }
  return { states: queue, starts, complete };
}

const lineOf = (source: string, name: string): string => source.split("\n").find(line => line.startsWith(`${name} ==`)) ?? "";

// One command boundary, before any emitted commands run. A failure without a
// recovery state leaves the last successful write in place. Crashes also stop
// the command, even when every write has already succeeded.
function* endings<State, Command>(before: State, plan: EvaluatedCommand<State, Command>, crashes: boolean) {
  if (plan.effects === undefined) {
    yield { after: plan.state as State, stopped: false, died: false };
    return;
  }
  let current = before;
  if (crashes && plan.effects.length > 0) yield { after: current, stopped: true, died: true };
  for (const effect of plan.effects) {
    yield { after: Object.hasOwn(effect, "failure") ? effect.failure as State : current, stopped: true, died: false };
    current = effect.state;
    if (crashes) yield { after: current, stopped: true, died: true };
  }
  yield { after: current, stopped: false, died: false };
}

type ModuleText = Pick<TlaModule, "source" | "goals" | "commands">;

function lawChecks<State, Command>(
  specification: MachineSpecification<State, Command>, module: ModuleText, reached: readonly State[], starts: readonly State[],
  pairs: readonly { state: State; command: Command }[], expected: readonly Expected<State, Command>[],
) {
  const { machine } = specification;
  const definitions: string[] = [];
  const bad: string[] = [];
  const cases: TranslationMismatch[] = [];
  const separate: { operator: string; lines: string[] }[] = [];
  const unread: { operator: string; reason: string }[] = [];
  const coveredGoals: string[] = [];
  const result = { definitions, bad, cases, separate, unread, coveredGoals };
  const stateText = (state: State) => render(state, 0, machine.state as AnySchema);
  const hidden = new Set<string>();

  // Turn the actual emitted definition into an operator on the configuration
  // supplied by TypeScript. Keep its guards, including unchanged states and
  // commands of another tag. No part of the rule is recompiled here.
  function law(name: string, variables: string[], description: TranslationMismatch) {
    const line = lineOf(module.source, name);
    if (!line) throw new SpecificationError(`the module has no definition of ${name}${description.invariant ? `, the invariant ${description.invariant}` : ""}`);
    const rows: string[] = [];
    const args = variables.map((_, i) => `q[${i + 2}]`).join(", ");
    const call = `${description.what === "goal" ? "~" : ""}${name}At(${args})`;
    // Only the depth-zero guard may distinguish Init from a command. Bind
    // that test, leaving any other dependency on depth unbound so a rule
    // that skips later queued commands cannot pass on a depth-one sample.
    const formula = description.what === "precondition"
      ? line.replace(`${name} == IF depth = 0 THEN`, `${name} == IF atInit THEN`)
      : line;
    const definition = formula.replace(`${name} ==`, `${name}At(${variables.join(", ")}) ==`);
    return {
      compare(args: string[], context: { state: State; command?: Command; after?: State; stopped?: boolean }, holds: boolean) {
        const id = pairs.length + cases.length;
        cases.push({ ...description, ...context, expected: render(holds), translated: render(!holds) });
        rows.push(`<<${id}, ${args.join(", ")}, ${render(holds)}>>`);
      },
      finish() {
        const lines = [definition, `${name}Pairs == {${rows.join(", ")}}`,
          `${name}Bad == {p[1] : p \\in {q \\in ${name}Pairs: ${call} # q[${variables.length + 2}]}}`];
        if (description.what === "goal" || description.what === "terminal") {
          separate.push({ operator: name, lines });
        } else {
          definitions.push(...lines);
          bad.push(`${name}Bad`);
        }
      },
    };
  }
  function stateLaw(name: string, condition: unknown, description: TranslationMismatch) {
    // A goal is emitted as its negation so that TLC produces a witness.
    const test = law(name, ["state"], description);
    let covered = true;
    try {
      for (const state of reached) {
        const key = stateText(state);
        const holds = checks(condition, state);
        if (holds && hidden.has(key)) covered = false;
        test.compare([key], { state }, holds);
      }
    } catch (error) {
      if (description.what === "invariant" || !(error instanceof SpecificationError || error instanceof EvaluationLimit)) throw error;
      unread.push({ operator: name, reason: error.message });
      return;
    }
    test.finish();
    if (covered && description.what === "goal") coveredGoals.push(name);
  }
  specification.invariants.forEach((item, index) =>
    stateLaw(`Inv${index}`, item.holds, { what: "invariant", invariant: item.name }));

  // The interleaving module checks individual patches against a shared state.
  // A sequential command's final state cannot stand in for those patches.
  if (lineOf(module.source, "Copies")) return result;
  const outcomes = module.source.match(/^Outcomes\(s, c\) == .*(?:\n +.*)*/m)?.[0];
  if (!outcomes && expected.some(entry => entry.plan?.effects !== undefined)) {
    throw new SpecificationError("the module has no definition of Outcomes");
  }
  // A whole-command step can hide an intermediate write. If the same value is
  // the input or an outcome of this very command, the goal run already sees it.
  // Crashes expose every prefix. Only a complete walk can use this argument.
  if (outcomes && specification.reaches.length && !specification.crashes) {
    for (const [index, { plan }] of expected.entries()) {
      if (!plan?.effects || plan.effects.length < 2) continue;
      const before = pairs[index]!.state;
      const visible = new Set([stateText(before)]);
      for (const { after } of endings(before, plan, false)) visible.add(stateText(after));
      for (const effect of plan.effects) {
        const key = stateText(effect.state);
        if (!visible.has(key)) hidden.add(key);
      }
    }
  }
  specification.reaches.forEach((goal, index) => {
    if (module.goals?.reaches[index]?.refused === undefined) stateLaw(`Goal${index}`, goal.holds, { what: "goal", goal: goal.name });
  });
  if (specification.terminal !== undefined && module.goals?.stuck !== undefined) {
    stateLaw("Terminal", specification.terminal, { what: "terminal" });
  }

  const transitions = specification.transitions.map((item, index) => ({
    item, test: law(`Transition${index}`, ["previous", "state"], { what: "transition", transition: item.name }),
  }));
  const requirements = Object.entries(specification.requires).map(([tag, condition], index) => ({
    tag, condition, test: law(`Req${index}`, ["previous", "state", "last", "stopped", "atInit"], { what: "precondition", precondition: tag }),
  }));
  const outcomeRows: string[] = [];
  if (transitions.length === 0 && requirements.length === 0 && !outcomes) return result;

  // Init has no last command. Both laws must let the initial configuration
  // through, even if no subsequent command leaves the initial state alone.
  for (const state of starts) {
    const initial = stateText(state);
    for (const { test } of transitions) test.compare([initial, initial], { state }, true);
    for (const { test } of requirements) test.compare([initial, initial, "<<>>", "FALSE", "TRUE"], { state }, true);
  }

  for (const [index, { state, command }] of pairs.entries()) {
    const plan = expected[index]!.plan;
    if (plan === undefined) continue;
    const before = stateText(state);
    const last = render(command, 0, machine.command as AnySchema);
    const selected = requirements.length ? tagOf(machine.command as never, command) : undefined;
    const results: string[] = [];
    for (const { after, stopped, died } of endings(state, plan, specification.crashes)) {
      const next = stateText(after);
      if (outcomes) results.push(`[state |-> ${next}, commands |-> ${stopped ? "<<>>" : renderCommands(machine, plan.commands)}, stopped |-> ${render(stopped)}, died |-> ${render(died)}]`);
      const context = { state, command, after, stopped };
      for (const { item, test } of transitions) {
        test.compare([before, next], context, refusedBy(item, specification.name, state, after) === undefined);
      }
      for (const { tag, condition, test } of requirements) {
        const holds = tag !== selected || preconditionFailure(condition, state, command, after, stopped) === undefined;
        test.compare([before, next, last, render(stopped), "FALSE"], context, holds);
      }
    }
    if (outcomes) {
      outcomeRows.push(`<<${pairs.length + cases.length}, ${before}, ${last}, {${results.join(", ")}}>>`);
      cases.push({ what: "outcomes", state, command });
    }
  }
  if (outcomes) {
    definitions.push(outcomes, `OutcomePairs == {${outcomeRows.join(", ")}}`,
      "OutcomeBad == {p[1] : p \\in {q \\in OutcomePairs: Outcomes(q[2], q[3]) # q[4]}}");
    bad.push("OutcomeBad");
  }
  for (const { test } of [...transitions, ...requirements]) test.finish();
  return result;
}

export async function validateTranslation<State, Command>(
  specification: MachineSpecification<State, Command>,
  module: ModuleText,
  options: { readonly limit?: number; readonly domainLimit?: number } = {},
): Promise<ValidationOutcome> {
  const machine = specification.machine;
  const limit = options.limit ?? VALIDATION_PAIR_LIMIT;
  const domainLimit = options.domainLimit ?? 10000;
  const commands = domainOf(machine.command as never, domainLimit).values as Command[];
  const states = domainOf(machine.state as never, domainLimit).values as State[];
  let walked: ReturnType<typeof reachable<State, Command>>;
  try { walked = reachable(machine, commands, limit, domainLimit); }
  catch (error) {
    if (error instanceof SpecificationError) return { kind: "unvalidated", reason: `the translation could not be validated: ${error.message}` };
    throw error;
  }
  const { states: reached, complete } = walked;
  const total = reached.length * commands.length;
  // Spread the budget over states and cycle through commands independently.
  // A fixed stride over the product can pick the same command in every state.
  // Each state's consecutive block has at most commands.length entries.
  const count = Math.min(total, limit);
  const chosen = Array.from({ length: count }, (_, index) => {
    const state = reached[Math.floor(index * reached.length / count)]!;
    const position = count < commands.length ? Math.floor(index * commands.length / count) : index % commands.length;
    return { state, command: commands[position]! };
  });
  const validation: TranslationValidation = { status: complete && total <= limit ? "validated" : "sampled", pairs: chosen.length, of: total };

  const expected = chosen.map(pair => expectedStep(machine, pair.state, pair.command));
  const rows = chosen.map((pair, index) => `<<${index}, ${render(pair.state, 0, machine.state as AnySchema)}, ${render(pair.command, 0, machine.command as AnySchema)}, ${expected[index]!.text}, ${expected[index]!.plan === undefined ? "TRUE" : "FALSE"}>>`);
  const translated = module.source;
  let laws: ReturnType<typeof lawChecks<State, Command>>;
  try { laws = lawChecks(specification, module, reached, walked.starts, chosen, expected); }
  catch (error) {
    if (error instanceof SpecificationError || error instanceof EvaluationLimit) return { kind: "unvalidated", reason: `the translation could not be validated: ${error.message}` };
    throw error;
  }
  const header = ["EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", "VARIABLE bad", lineOf(translated, "Rank"), lineOf(translated, "Step(s, c)")];
  const domain = (name: string) => lineOf(translated, name).replace(`${name} ==`, `${name}Translated ==`);
  const body = [
    `StateDomain == {${states.map(state => render(state, 0, machine.state as AnySchema)).join(", ")}}`,
    `CommandDomain == {${commands.map(command => render(command, 0, machine.command as AnySchema)).join(", ")}}`,
    domain("StateDomain"), domain("CommandDomain"),
    'Proj(r) == IF "effects" \\in DOMAIN r THEN [effects |-> [i \\in 1..Len(r.effects) |-> [name |-> r.effects[i].name, state |-> r.effects[i].state, hasFailure |-> r.effects[i].hasFailure, failure |-> IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE 0, ifUnchanged |-> r.effects[i].ifUnchanged, hasWrites |-> r.effects[i].hasWrites, writes |-> r.effects[i].writes]], commands |-> r.commands] ELSE r',
    'Accepts(r) == IF "effects" \\in DOMAIN r THEN (\\A i \\in 1..Len(r.effects): r.effects[i].state \\in StateDomain /\\ (r.effects[i].hasFailure => r.effects[i].failure \\in StateDomain)) /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain ELSE r.state \\in StateDomain /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain',
    `Pairs == {${rows.join(", ")}}`,
    // The domains the translation lists stand in the same set as the pairs: -1 for the states and -2 for the commands.
    ...laws.definitions,
    `Bad == {p[1] : p \\in {q \\in Pairs: IF q[5] THEN Accepts(Step(q[2], q[3])) ELSE Proj(Step(q[2], q[3])) # q[4]}} \\cup (IF StateDomainTranslated = StateDomain THEN {} ELSE {-1}) \\cup (IF CommandDomainTranslated = CommandDomain THEN {} ELSE {-2})${laws.bad.map(name => ` \\cup ${name}`).join("")}`,
  ];
  const run = async (source: string, config: string) => { try { return await check({ source, config }); } catch (error) { return error instanceof Error ? error : new Error(String(error)); } };
  const differences = async (lines: string[]): Promise<number[] | string> => {
    const source = ["---- MODULE Validate ----", ...header, ...lines,
      "Init == bad = Bad", "Next == bad' = bad", "Clean == bad = {}", "===="].join("\n");
    const result = await run(source, "CONSTANT Null = Null INIT Init NEXT Next INVARIANT Clean CHECK_DEADLOCK FALSE");
    if (result instanceof Error) return result.message;
    if (result.status === "success") return [];
    if (result.status !== "invariant-violation" || result.violation === undefined) {
      return `${result.status}${result.failure ? `: ${result.failure.message}` : ""}`;
    }
    return [...formatValue(result.violation.trace[0]!.state.bad!).matchAll(/-?\d+/g)].map(item => Number(item[0]));
  };
  const found = await differences(body);
  if (typeof found === "string") return { kind: "unvalidated", reason: `the translation could not be validated: ${found}` };
  // An unreadable goal must not hide a broken invariant or a witness for
  // another goal. A definite disagreement still stops exploration.
  for (const { operator, lines } of laws.separate) {
    const result = await differences([...lines, `Bad == ${operator}Bad`]);
    if (typeof result === "string") laws.unread.push({ operator, reason: result });
    else for (const id of result) found.push(id);
  }
  // Membership rules out extra configurations. Counting distinct states
  // also detects a missing choice, even when every remaining state is valid.
  const checkSet = async (lines: string[], action: string, expectedSize: number,
    what: "scheduler" | "initial configuration"): Promise<ValidationOutcome | undefined> => {
    const result = await run(lines.join("\n"), `CONSTANT Null = Null INIT Init NEXT ${action} INVARIANT Allowed CHECK_DEADLOCK FALSE`);
    if (result instanceof Error || (result.status !== "success" && result.status !== "invariant-violation")) {
      const reason = result instanceof Error ? result.message : result.failure?.message ?? result.status;
      return { kind: "unvalidated", reason: `the translation could not be validated: ${what === "scheduler" ? "Next" : "Init"}: ${reason}` };
    }
    if (result.status !== "success" || result.distinctStates !== expectedSize) {
      return { kind: "mismatch", validation, mismatches: [{ what }] };
    }
  };
  // Run the actual scheduler with both actions enabled for every copy.
  // A distinct label for each (copy, action) prevents identical writes
  // from hiding a missing choice. Begin and Run themselves are abstracted.
  const copies = lineOf(translated, "Copies");
  if (found.length === 0 && copies) {
    const next = translated.match(/^Next == .*(?:\n +.*)*/m)?.[0];
    if (!next) return { kind: "unvalidated", reason: "the interleaving module has no Next action" };
    const probe = [
      "---- MODULE Schedule ----", "EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", "VARIABLE pick", copies,
      "Begin(p) == pick' = <<p, 0>>", "Run(p) == pick' = <<p, 1>>", next,
      "Init == pick = <<>>", "Choose == /\\ pick = <<>> /\\ Next",
      `Allowed == Len(Copies) = ${module.commands} /\\ (pick = <<>> \\/ pick \\in ((1..${module.commands}) \\X (0..1)))`, "====",
    ];
    const failure = await checkSet(probe, "Choose", 1 + 2 * module.commands, "scheduler");
    if (failure) return failure;
  }
  // Run the emitted Init in isolation.
  if (found.length === 0 && !copies) {
    const initial = new Set(walked.starts.map(state => render(state, 0, machine.state as AnySchema)));
    const variables = translated.split("\n").find(line => line.startsWith("VARIABLES "));
    if (!variables) return { kind: "unvalidated", reason: "the translation could not be validated: no machine variables" };
    const probe = [
      "---- MODULE Initial ----", "EXTENDS Naturals, Integers, Sequences", "CONSTANT Null",
      variables, lineOf(translated, "Init"),
      `Stay == UNCHANGED <<${variables.slice("VARIABLES ".length)}>>`,
      `Allowed == state \\in {${[...initial].join(", ")}} /\\ pending = <<>> /\\ previous = state /\\ depth = 0`
        + (lineOf(translated, "Outcomes(s, c)") ? " /\\ stopped = FALSE" : "")
        + (Object.keys(specification.requires).length ? " /\\ last = <<>>" : ""), "====",
    ];
    const failure = await checkSet(probe, "Stay", initial.size, "initial configuration");
    if (failure) return failure;
  }
  if (found.length === 0) {
    const coveredGoals = validation.status === "validated" && lineOf(translated, "Outcomes(s, c)") && expected.every(item => item.plan !== undefined)
      ? laws.coveredGoals.filter(name => !laws.unread.some(item => item.operator === name)) : [];
    return { kind: "agrees", validation: { ...validation, ...(laws.unread.length ? { unread: laws.unread } : {}),
      ...(coveredGoals.length ? { coveredGoals } : {}) } };
  }
  const mismatches: TranslationMismatch[] = [];
  if (found.includes(-1)) mismatches.push({ what: "state domain" });
  if (found.includes(-2)) mismatches.push({ what: "command domain" });
  const indexes = found.filter(index => index >= 0 && index < chosen.length);
  for (const at of found.filter(index => index >= chosen.length).map(index => index - chosen.length).slice(0, 3)) {
    mismatches.push(laws.cases[at]!);
  }
  for (const index of indexes.slice(0, 3)) {
    const pair = chosen[index]!;
    const probe = await run(["---- MODULE Probe ----", ...header, `StateDomain == {${states.map(state => render(state, 0, machine.state as AnySchema)).join(", ")}}`, "VARIABLE probe", `Proj(r) == ${body.find(line => line.startsWith("Proj"))!.slice("Proj(r) == ".length)}`,
      `PInit == probe = Proj(Step(${render(pair.state, 0, machine.state as AnySchema)}, ${render(pair.command, 0, machine.command as AnySchema)}))`, "PNext == probe' = probe", "Never == probe # probe", "===="].join("\n").replace("VARIABLE bad\n", "").replace("VARIABLE probe", "VARIABLE probe"),
      "CONSTANT Null = Null INIT PInit NEXT PNext INVARIANT Never CHECK_DEADLOCK FALSE");
    const translatedText = !(probe instanceof Error) && probe.status === "invariant-violation" && probe.violation !== undefined ? formatValue(probe.violation.trace[0]!.state.probe!) : undefined;
    mismatches.push({ what: expected[index]!.plan === undefined ? "accepts what TypeScript refuses" : "step", state: pair.state, command: pair.command, expected: expected[index]!.plan === undefined ? "TypeScript refuses it" : expected[index]!.text, ...(translatedText === undefined ? {} : { translated: translatedText }) });
  }
  return { kind: "mismatch", validation, mismatches };
}
