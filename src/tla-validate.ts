// Translation validation: the TLA+ a machine is translated to is checked against the TypeScript that runs it, pair by pair.
// The states and the commands are finite and listed, so for every reachable state and every command the translated `Step` is
// evaluated by TLC and compared with what `evaluateCommand` reads off the machine, written by the renderer below. Each invariant is
// evaluated by TLC on every reachable state too and compared with what TypeScript's `checks` answers, so a state one reads as
// breaking the invariant and the other as keeping it is a mismatch, whichever way it goes. The renderer
// is not the translator's `value`: a fault in how the translator writes a value or a rule shows up as a pair that disagrees,
// not as the same fault on both sides.
import { SpecificationError } from "./behavior.js";
import { listedStarts } from "./initial.js";
import { check, formatValue } from "tla-ts";
import { domainOf } from "./domain.js";
import { evaluateCommand } from "./machine.js";
import { interpret } from "./model.js";
import type { Machine } from "./machine.js";
import type { MachineSpecification } from "./machine-check.js";
import { isDecimal } from "./rule.js";
import type { AnySchema } from "./schema.js";
import { checks } from "./world.js";

export const VALIDATION_PAIR_LIMIT = 20000;

export interface TranslationValidation {
  // `validated`: every reachable (state, command) pair was compared. `sampled`: more pairs than the limit, so a spread of them was.
  readonly status: "validated" | "sampled";
  readonly pairs: number;
  readonly of: number;
}

export interface TranslationMismatch {
  readonly what: "step" | "accepts what TypeScript refuses" | "invariant" | "state domain" | "command domain";
  readonly invariant?: string;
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

interface Expected { readonly text: string; readonly refused: boolean }

function renderCommands<State, Command>(machine: Machine<State, Command>, commands: unknown): string {
  return Array.isArray(commands) ? `<<${commands.map(command => render(command, 0, machine.command as AnySchema)).join(", ")}>>` : render(commands);
}

function expectedStep<State, Command>(machine: Machine<State, Command>, state: State, command: Command): Expected {
  try {
    const evaluated = evaluateCommand(machine, state, command);
    if (evaluated.effects === undefined) return { text: `[state |-> ${render(evaluated.state, 0, machine.state as AnySchema)}, commands |-> ${renderCommands(machine, evaluated.commands)}]`, refused: false };
    const raw = (interpret(machine.update, { state, command }) as { effects: readonly { failure?: unknown; ifUnchanged?: unknown; writes?: unknown }[] }).effects;
    const effects = evaluated.effects.map((item, index) => {
      const written = raw[index]!;
      const hasFailure = Object.hasOwn(written, "failure");
      const failure = hasFailure ? (machine.state as AnySchema).parse(written.failure) : undefined;
      return `[name |-> ${render(item.name)}, state |-> ${render(item.state, 0, machine.state as AnySchema)}, hasFailure |-> ${render(hasFailure)}, failure |-> ${hasFailure && failure!.success ? render(failure!.value, 0, machine.state as AnySchema) : "0"}, ifUnchanged |-> ${render(item.ifUnchanged)}, writes |-> ${render(item.writes ?? [])}]`;
    });
    return { text: `[effects |-> <<${effects.join(", ")}>>, commands |-> ${renderCommands(machine, evaluated.commands)}]`, refused: false };
  } catch {
    return { text: "{}", refused: true };
  }
}

// The states the machine can reach, by TypeScript's own reading of it: every state an effect or a failure leaves counts.
function reachable<State, Command>(machine: Machine<State, Command>, commands: readonly Command[], limit: number, domainLimit = 10000): { states: State[]; complete: boolean } {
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
  let complete = listedStarts(machine as never, "the translation validation", domainLimit).every(add as never);
  for (let at = 0; at < queue.length; at++) {
    for (const command of commands) {
      let next: State[] = [];
      try {
        const evaluated = evaluateCommand(machine, queue[at]!, command);
        if (evaluated.effects === undefined) next = [evaluated.state as State];
        else {
          const raw = (interpret(machine.update, { state: queue[at], command }) as { effects: readonly { failure?: unknown }[] }).effects;
          next = evaluated.effects.flatMap((item, index) => {
            const failure = Object.hasOwn(raw[index]!, "failure") ? (machine.state as AnySchema).parse(raw[index]!.failure) : undefined;
            return [item.state, ...(failure?.success ? [failure.value as State] : [])];
          });
        }
      } catch { continue; }
      for (const state of next) complete &&= add(state);
    }
  }
  return { states: [...seen.values()], complete };
}

const lineOf = (source: string, name: string): string => source.split("\n").find(line => line.startsWith(`${name} ==`)) ?? "";

export async function validateTranslation<State, Command>(
  specification: MachineSpecification<State, Command>,
  module: { readonly source: string },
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
  // A spread over every pair rather than the first ones, so that a late state or command is tried too; only the pairs chosen are made, since there may be hundreds of millions.
  const count = Math.min(total, limit);
  const stride = total > limit ? total / limit : 1;
  const chosen = Array.from({ length: count }, (_, index) => {
    const at = Math.floor(index * stride);
    return { state: reached[Math.floor(at / commands.length)]!, command: commands[at % commands.length]! };
  });
  const validation: TranslationValidation = { status: complete && total <= limit ? "validated" : "sampled", pairs: chosen.length, of: total };

  const expected = chosen.map(pair => expectedStep(machine, pair.state, pair.command));
  const rows = chosen.map((pair, index) => `<<${index}, ${render(pair.state, 0, machine.state as AnySchema)}, ${render(pair.command, 0, machine.command as AnySchema)}, ${expected[index]!.text}, ${expected[index]!.refused ? "TRUE" : "FALSE"}>>`);
  const translated = module.source;
  const invariants = specification.invariants;
  const invariantLines = invariants.map((_, index) => lineOf(translated, `Inv${index}`));
  const missing = invariantLines.findIndex(line => line === "");
  if (missing >= 0) return { kind: "unvalidated", reason: `the translation could not be validated: the module has no definition of Inv${missing}, the invariant ${invariants[missing]!.name}` };
  const invariantRows: { readonly state: State; readonly invariant: number; readonly expected: boolean }[] = [];
  try {
    for (const [index, invariant] of invariants.entries()) {
      for (const state of reached) invariantRows.push({ state, invariant: index, expected: checks(invariant.holds, state) });
    }
  } catch (error) {
    if (error instanceof SpecificationError) return { kind: "unvalidated", reason: `the translation could not be validated: ${error.message}` };
    throw error;
  }
  // An invariant reads the variable `state`, which the validation module does not declare, so it is taken as the parameter of an operator of its own.
  const invariantDefinitions = invariants.flatMap((_, index) => {
    const ids = invariantRows.flatMap((row, at) => row.invariant === index ? [at] : []);
    const pairs = ids.map(at => `<<${chosen.length + at}, ${render(invariantRows[at]!.state, 0, machine.state as AnySchema)}, ${invariantRows[at]!.expected ? "TRUE" : "FALSE"}>>`);
    return [
      invariantLines[index]!.replace(`Inv${index} ==`, `Inv${index}At(state) ==`),
      `InvPairs${index} == {${pairs.join(", ")}}`,
      `InvBad${index} == {p[1] : p \\in {q \\in InvPairs${index}: Inv${index}At(q[2]) # q[3]}}`,
    ];
  });
  const header = ["EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", "VARIABLE bad", lineOf(translated, "Rank"), lineOf(translated, "Step(s, c)")];
  const domain = (name: string) => lineOf(translated, name).replace(`${name} ==`, `${name}Translated ==`);
  const body = [
    `StateDomain == {${states.map(state => render(state, 0, machine.state as AnySchema)).join(", ")}}`,
    `CommandDomain == {${commands.map(command => render(command, 0, machine.command as AnySchema)).join(", ")}}`,
    domain("StateDomain"), domain("CommandDomain"),
    'Proj(r) == IF "effects" \\in DOMAIN r THEN [effects |-> [i \\in 1..Len(r.effects) |-> [name |-> r.effects[i].name, state |-> r.effects[i].state, hasFailure |-> r.effects[i].hasFailure, failure |-> IF r.effects[i].hasFailure THEN r.effects[i].failure ELSE 0, ifUnchanged |-> r.effects[i].ifUnchanged, writes |-> IF r.effects[i].hasWrites THEN r.effects[i].writes ELSE <<>>]], commands |-> r.commands] ELSE r',
    'Accepts(r) == IF "effects" \\in DOMAIN r THEN (\\A i \\in 1..Len(r.effects): r.effects[i].state \\in StateDomain) /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain ELSE r.state \\in StateDomain /\\ \\A j \\in 1..Len(r.commands): r.commands[j] \\in CommandDomain',
    `Pairs == {${rows.join(", ")}}`,
    // The domains the translation lists stand in the same set as the pairs: -1 for the states and -2 for the commands.
    ...invariantDefinitions,
    `Bad == {p[1] : p \\in {q \\in Pairs: IF q[5] THEN Accepts(Step(q[2], q[3])) ELSE Proj(Step(q[2], q[3])) # q[4]}} \\cup (IF StateDomainTranslated = StateDomain THEN {} ELSE {-1}) \\cup (IF CommandDomainTranslated = CommandDomain THEN {} ELSE {-2})${invariants.map((_, index) => ` \\cup InvBad${index}`).join("")}`,
    "Init == bad = Bad", "Next == bad' = bad", "Clean == bad = {}",
  ];
  const run = async (source: string, config: string) => { try { return await check({ source, config }); } catch (error) { return error instanceof Error ? error : new Error(String(error)); } };
  const result = await run(["---- MODULE Validate ----", ...header, ...body, "===="].join("\n"), "CONSTANT Null = Null INIT Init NEXT Next INVARIANT Clean CHECK_DEADLOCK FALSE");
  if (result instanceof Error) return { kind: "unvalidated", reason: `the translation could not be validated: ${result.message}` };
  if (result.status === "success") return { kind: "agrees", validation };
  if (result.status !== "invariant-violation" || result.violation === undefined) {
    return { kind: "unvalidated", reason: `the translation could not be validated: ${result.status}${result.failure ? `: ${result.failure.message}` : ""}` };
  }
  const found = [...formatValue(result.violation.trace[0]!.state.bad!).matchAll(/-?\d+/g)].map(item => Number(item[0]));
  const mismatches: TranslationMismatch[] = [];
  if (found.includes(-1)) mismatches.push({ what: "state domain" });
  if (found.includes(-2)) mismatches.push({ what: "command domain" });
  const indexes = found.filter(index => index >= 0 && index < chosen.length);
  for (const at of found.filter(index => index >= chosen.length).map(index => index - chosen.length).slice(0, 3)) {
    const row = invariantRows[at]!;
    mismatches.push({ what: "invariant", invariant: invariants[row.invariant]!.name, state: row.state, expected: row.expected ? "TRUE" : "FALSE", translated: row.expected ? "FALSE" : "TRUE" });
  }
  for (const index of indexes.slice(0, 3)) {
    const pair = chosen[index]!;
    const probe = await run(["---- MODULE Probe ----", ...header, `StateDomain == {${states.map(state => render(state, 0, machine.state as AnySchema)).join(", ")}}`, "VARIABLE probe", `Proj(r) == ${body.find(line => line.startsWith("Proj"))!.slice("Proj(r) == ".length)}`,
      `PInit == probe = Proj(Step(${render(pair.state, 0, machine.state as AnySchema)}, ${render(pair.command, 0, machine.command as AnySchema)}))`, "PNext == probe' = probe", "Never == probe # probe", "===="].join("\n").replace("VARIABLE bad\n", "").replace("VARIABLE probe", "VARIABLE probe"),
      "CONSTANT Null = Null INIT PInit NEXT PNext INVARIANT Never CHECK_DEADLOCK FALSE");
    const translatedText = !(probe instanceof Error) && probe.status === "invariant-violation" && probe.violation !== undefined ? formatValue(probe.violation.trace[0]!.state.probe!) : undefined;
    mismatches.push({ what: expected[index]!.refused ? "accepts what TypeScript refuses" : "step", state: pair.state, command: pair.command, expected: expected[index]!.refused ? "TypeScript refuses it" : expected[index]!.text, ...(translatedText === undefined ? {} : { translated: translatedText }) });
  }
  return { kind: "mismatch", validation, mismatches };
}
