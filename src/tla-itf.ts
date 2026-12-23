// A TLC counterexample is text. To write it as ITF the commands are replayed through the native evaluator, which gives typed states,
// and each step is compared with what TLC printed; a step the replay does not reproduce is a translator fault and nothing is written.
import { SpecificationError } from "./behavior.js";
import { listedStarts } from "./initial.js";
import { check, formatValue } from "./manyan-check.js";
import { domainOf } from "./domain.js";
import { evaluateCommand } from "./machine.js";
import type { MachineSpecification } from "./machine-check.js";
import type { ItfTraceLike } from "./itf.js";
import { render } from "./tla-validate.js";
import type { AnySchema } from "./schema.js";

export interface TlaTraceStep {
  readonly action?: string;
  readonly state: string;
  readonly pending: string;
  // Modules with preconditions record the full command in last, except at Init.
  readonly last?: string;
}

export type TlaItfTrace = { readonly status: "replayed"; readonly trace: ItfTraceLike } | { readonly status: "refused"; readonly reason: string };

// The top-level items of a printed sequence `<<a, b>>`: commas inside brackets, braces, parentheses and strings do not split it.
function itemsOf(text: string): string[] {
  const items: string[] = [];
  let depth = 0, start = 2, quoted = false;
  const end = text.length - 2;
  for (let at = 2; at < end; at++) {
    const char = text[at]!;
    if (quoted) { if (char === "\\") at++; else if (char === "\"") quoted = false; }
    else if (char === "\"") quoted = true;
    else if ("<[({".includes(char)) depth++;
    // `|->` and `:>` are operators, not the end of a sequence.
    else if (char === ">" && (text[at - 1] === "-" || text[at - 1] === ":")) continue;
    else if (">])}".includes(char)) depth--;
    else if (char === "," && depth === 0) { items.push(text.slice(start, at).trim()); start = at + 1; }
  }
  if (end > 2) items.push(text.slice(start, end).trim());
  return items;
}

// The text TLC prints for each value, so a value is compared with the trace as TLC prints both rather than as the renderer writes it.
async function printed(values: readonly string[]): Promise<string[] | string> {
  if (values.length === 0) return [];
  try {
    const result = await check({ source: ["---- MODULE Replay ----", "EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", "VARIABLE out",
      `Init == out = <<${values.join(", ")}>>`, "Next == out' = out", "Never == out # out", "===="].join("\n"),
    config: "CONSTANT Null = Null INIT Init NEXT Next INVARIANT Never CHECK_DEADLOCK FALSE" });
    if (result.status !== "invariant-violation" || result.violation === undefined) return `Manyan did not print the replayed values: ${result.status}`;
    const items = itemsOf(formatValue(result.violation.trace[0]!.state.out!));
    return items.length === values.length ? items : "Manyan printed the replayed values in a form that could not be split";
  } catch (error) { return `Manyan could not print the replayed values: ${error instanceof Error ? error.message : String(error)}`; }
}

const refused = (reason: string) => ({ status: "refused" as const, reason });

export async function replayTla<State, Command>(specification: MachineSpecification<State, Command>, trace: readonly TlaTraceStep[],
  options: { readonly domainLimit?: number } = {}) {
  try { return await replay(specification, trace, options); }
  catch (error) {
    if (error instanceof SpecificationError) return refused(error.message);
    throw error;
  }
}

async function replay<State, Command>(specification: MachineSpecification<State, Command>, trace: readonly TlaTraceStep[],
  options: { readonly domainLimit?: number }) {
  const machine = specification.machine;
  const stateText = (state: State) => render(state, 0, machine.state as AnySchema);
  const queueText = (queue: readonly Command[]) => `<<${queue.map(command => render(command, 0, machine.command as AnySchema)).join(", ")}>>`;
  if (trace.length === 0) return refused("the TLC report holds no trace");
  const commands = domainOf(machine.command as never, options.domainLimit ?? 10000);
  if (!commands.exhaustive) return refused("the commands cannot be enumerated, so a step cannot be replayed");
  type Candidate = { readonly state: State; readonly queue: readonly Command[]; readonly command?: Command };
  // Two commands can leave the same state and queue but disagree on a precondition.
  const matching = async (candidates: readonly Candidate[], step: TlaTraceStep, where: string): Promise<Candidate | string> => {
    const texts = await printed(candidates.flatMap(candidate => [stateText(candidate.state), queueText(candidate.queue)]));
    if (typeof texts === "string") return texts;
    const matches = candidates.filter((_, index) => texts[2 * index] === step.state && texts[2 * index + 1] === step.pending);
    if (matches.length === 0) return `${where} TLC printed state ${step.state} with pending ${step.pending}, which the native evaluator does not reproduce (it gives ${candidates.length === 0 ? "no candidate" : candidates.map((_, index) => `${texts[2 * index]} with pending ${texts[2 * index + 1]}`).join(" or ")})`;
    if (step.last !== undefined) {
      const printedCommands = await printed(matches.map(candidate => render(candidate.command, 0, machine.command as AnySchema)));
      if (typeof printedCommands === "string") return printedCommands;
      return matches[printedCommands.indexOf(step.last)] ?? `${where} TLC printed last command ${step.last}, which the native evaluator does not reproduce`;
    }
    if (matches.length > 1 && matches[0]!.command !== undefined && Object.keys(specification.requires).length > 0) {
      return `${where} the command is ambiguous without the last command that TLC records for preconditions`;
    }
    return matches[0]!;
  };
  if (trace[0]!.last !== undefined) return refused("At the start, no command has run");
  const start = await matching((listedStarts(machine as never, "the ITF trace", options.domainLimit) as readonly State[]).map(state => ({ state, queue: [] })), trace[0]!, "At the start,");
  if (typeof start === "string") return refused(start);
  const states: State[] = [start.state];
  const taken: (Command | undefined)[] = [undefined];
  let current = start;
  for (const [index, step] of trace.slice(1).entries()) {
    const choices: readonly Command[] = current.queue.length === 0 ? commands.values as Command[] : [current.queue[0]!];
    const candidates: Candidate[] = [];
    for (const command of choices) {
      let evaluated: ReturnType<typeof evaluateCommand<State, Command>>;
      try { evaluated = evaluateCommand(machine, current.state, command); } catch { continue; }
      if (evaluated.effects !== undefined) return refused("the machine declares effects, whose outcomes (a failure, a death) the TLC step does not name, so the trace is not replayed");
      candidates.push({ state: evaluated.state as State, queue: [...current.queue.slice(1), ...evaluated.commands], command });
    }
    const next = await matching(candidates, step, `At step ${index + 1},`);
    if (typeof next === "string") return refused(next);
    states.push(next.state);
    taken.push(next.command);
    current = next;
  }
  return { status: "replayed" as const, states, taken };
}

export async function itfTraceOfTla<State, Command>(specification: MachineSpecification<State, Command>, trace: readonly TlaTraceStep[],
  options: { readonly domainLimit?: number; readonly reason?: string } = {}): Promise<TlaItfTrace> {
  const replay = await replayTla(specification, trace, options);
  if (replay.status === "refused") return replay;
  const { states, taken } = replay;
  const { machine } = specification;
  const tag = (machine.command as { discriminant?: string }).discriminant;
  // Quint's `mbt::actionTaken` names the command of a step, which is what `replayMachine` reads a trace by; a state that is no object has no field to carry it.
  const isObject = (state: unknown): state is object => typeof state === "object" && state !== null && !Array.isArray(state) && Object.getPrototypeOf(state) === Object.prototype;
  const nameable = (command: Command) => tag === undefined ? typeof command === "string" : typeof (command as Record<string, unknown>)[tag] === "string";
  if (states.every(isObject) && taken.some(command => command !== undefined && !nameable(command))) return refused("a command is neither a string nor a variant with a string tag, so mbt::actionTaken cannot name it and replayMachine could not replay the trace");
  const named = (state: State, command: Command | undefined): State => {
    if (command === undefined || !isObject(state)) return state;
    if (tag === undefined) return { ...state, "mbt::actionTaken": command } as State;
    const { [tag]: action, ...picks } = command as Record<string, unknown>;
    return { ...state, "mbt::actionTaken": action, ...(Object.keys(picks).length === 0 ? {} : { "mbt::nondetPicks": picks }) } as State;
  };
  return { status: "replayed", trace: { start: states[0], steps: states.slice(1).map((after, index) => ({ after: named(after, taken[index + 1]) })), ...(options.reason === undefined ? {} : { reason: options.reason }) } };
}
