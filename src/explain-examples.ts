import { domainOf } from "./domain.js";
import { bounded, commandSchemaOf, withinBounds } from "./machine-bounds.js";
import { deepEqual } from "./equal.js";
import { withStarts } from "./initial.js";
import { isEvaluationLimit } from "./exact.js";
import { MachineFailure, MachineLimitError, positiveLimit, runMachine } from "./machine.js";
import { isVariantsSchema, tagOf } from "./schema.js";
import type { AnySchema } from "./schema.js";
import { checks } from "./world.js";
import type { MachineSpecification } from "./machine-check.js";

// One concrete case of a law: the state a run reached (and the commands that led there from a start), and for a precondition the command tried in it and what it did.
export interface LawExample {
  readonly kind: "allowed" | "accepted" | "refused";
  readonly state: unknown;
  readonly commands: readonly unknown[];
  readonly command?: unknown;
  readonly after?: unknown;
}

export interface ExampleOptions {
  // The most states to take examples from (default 200); past it the search is cut, and nothing is said of what it did not reach.
  readonly maxStates?: number;
  // The most commands tried in each state (default 200).
  readonly domainLimit?: number;
}

export interface ExamplesFound {
  readonly invariants: ReadonlyMap<string, LawExample>;
  readonly preconditions: ReadonlyMap<string, readonly LawExample[]>;
  // How many states the examples were searched in, and whether that was every state and every outcome the machine reaches.
  readonly states: number;
  readonly exhaustive: boolean;
  // What kept the search from being exhaustive, one line each; empty when it was.
  readonly cut: readonly string[];
}

interface Node { readonly state: unknown; readonly commands: readonly unknown[] }

// Walks the states the machine reaches from its starts, breadth first and with every effect succeeding, and keeps for each invariant the deepest state it saw and for each
// precondition the first command it accepted and the first it refused. Bounded by `maxStates`, so a cut search is told apart from a whole one by `exhaustive`.
export function examplesOf<State, Command>(specification: MachineSpecification<State, Command>, options: ExampleOptions = {}): ExamplesFound {
  const maxStates = positiveLimit(options.maxStates, 200, "examples.maxStates");
  const domainLimit = positiveLimit(options.domainLimit, 200, "examples.domainLimit");
  let listed;
  try { listed = withStarts(bounded(specification), domainLimit); }
  catch (error) {
    if (isEvaluationLimit(error)) return { invariants: new Map(), preconditions: new Map(), states: 0, exhaustive: false, cut: ["a rule that picks the starts was too large to evaluate"] };
    throw error;
  }
  if ("reason" in listed) return { invariants: new Map(), preconditions: new Map(), states: 0, exhaustive: false, cut: [listed.reason] };
  const machine = listed.specification.machine;
  const cut = new Set<string>();
  if (specification.bounds?.command !== undefined) cut.add("only the commands of the declared bounds were run");
  if (specification.crashes) cut.add("the process dying in the middle of a command was not tried");
  const domain = domainOf(commandSchemaOf(specification), domainLimit);
  if (!domain.exhaustive) cut.add(`the commands were taken from a sample of the command schema (at most ${domainLimit}), not every value`);
  const commandList = domain.values as Command[];
  const variants = isVariantsSchema(machine.command as AnySchema);
  const tagIn = (command: unknown): string | undefined => variants ? tagOf(machine.command as never, command) : undefined;
  // A rule the evaluator gives up on holds neither way, so it is left out and said.
  const holds = (rule: unknown, scope: unknown): boolean | undefined => {
    try { return checks(rule as never, scope as never); }
    catch (error) { if (isEvaluationLimit(error)) { cut.add("a rule was too large to evaluate in some state, which was left out"); return undefined; } throw error; }
  };
  const nodes: Node[] = [];
  const add = (state: unknown, commands: readonly unknown[]): boolean => {
    if (nodes.some(node => deepEqual(node.state, state))) return true;
    if (nodes.length === maxStates) { cut.add(`the search stopped at ${maxStates} states (maxStates)`); return false; }
    nodes.push({ state, commands });
    return true;
  };
  for (const start of machine.initial) add(start, []);
  const preconditions = new Map<string, LawExample[]>();
  for (const tag of Object.keys(specification.requires)) preconditions.set(tag, []);
  for (let index = 0; index < nodes.length; index++) {
    const node = nodes[index]!;
    if (!withinBounds(specification, node.state)) { cut.add("no command was run from a state outside the declared bounds"); continue; }
    for (const command of commandList) {
      const noted = (steps: readonly { readonly command: unknown; readonly before: unknown; readonly after: unknown; readonly performed?: unknown }[]) => {
        // Every step counts, not only the first: a command a transition emits is checked against its precondition in the state it was emitted in.
        for (const step of steps) {
          if (step.performed !== undefined) cut.add("only runs whose effects all succeed were tried, so a state reached by a failed effect was not");
          const tag = tagIn(step.command);
          const precondition = tag === undefined ? undefined : specification.requires[tag];
          if (precondition === undefined) continue;
          const accepted = holds(precondition, { state: step.before, command: step.command });
          if (accepted === undefined) continue;
          const kind = accepted ? "accepted" : "refused";
          const found = preconditions.get(tag!)!;
          if (!found.some(example => example.kind === kind)) found.push({ kind, state: step.before, commands: [...node.commands, command], command: step.command, after: step.after });
        }
      };
      let run;
      try { run = runMachine(machine, node.state as State, command, { parsed: true }); }
      catch (error) {
        if (error instanceof MachineLimitError) { cut.add("a run hit a machine limit, so the states past it were not reached"); noted(error.steps); continue; }
        if (error instanceof MachineFailure) continue;
        throw error;
      }
      noted(run.steps);
      add(run.state, [...node.commands, command]);
    }
  }
  const invariants = new Map<string, LawExample>();
  for (const law of specification.invariants) {
    // Only a state the law holds in is an allowed one, so a broken law gets the deepest state it still holds in, or none.
    const kept = nodes.filter(node => holds(law.holds, node.state) === true);
    if (kept.length === 0) continue;
    const deepest = kept.reduce((best, node) => node.commands.length > best.commands.length ? node : best, kept[0]!);
    invariants.set(law.name, { kind: "allowed", state: deepest.state, commands: deepest.commands });
  }
  return { invariants, preconditions, states: nodes.length, exhaustive: cut.size === 0, cut: [...cut] };
}
