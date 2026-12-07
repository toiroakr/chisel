import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { withStarts } from "./initial.js";
import { MachineFailure, MachineLimitError, runMachine } from "./machine.js";
import { tagOf } from "./schema.js";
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
  // How many states the examples were searched in, and whether that was every state the machine reaches.
  readonly states: number;
  readonly exhaustive: boolean;
}

interface Node { readonly state: unknown; readonly commands: readonly unknown[] }

// Walks the states the machine reaches from its starts, breadth first and with every effect succeeding, and keeps for each invariant the deepest state it saw and for each
// precondition the first command it accepted and the first it refused. Bounded by `maxStates`, so a cut search is told apart from a whole one by `exhaustive`.
export function examplesOf<State, Command>(specification: MachineSpecification<State, Command>, options: ExampleOptions = {}): ExamplesFound {
  const maxStates = options.maxStates ?? 200;
  const listed = withStarts(specification, options.domainLimit ?? 200);
  if ("reason" in listed) return { invariants: new Map(), preconditions: new Map(), states: 0, exhaustive: false };
  const machine = listed.specification.machine;
  const commandList = domainOf(machine.command as AnySchema, options.domainLimit ?? 200).values as Command[];
  const nodes: Node[] = [];
  const add = (state: unknown, commands: readonly unknown[]): boolean => {
    if (nodes.some(node => deepEqual(node.state, state))) return true;
    if (nodes.length === maxStates) return false;
    nodes.push({ state, commands });
    return true;
  };
  let exhaustive = true;
  for (const start of machine.initial) if (!add(start, [])) exhaustive = false;
  const preconditions = new Map<string, LawExample[]>();
  for (const tag of Object.keys(specification.requires)) preconditions.set(tag, []);
  for (let index = 0; index < nodes.length; index++) {
    const node = nodes[index]!;
    for (const command of commandList) {
      const tag = tagOf(machine.command as never, command);
      let after: unknown;
      try { after = runMachine(machine, node.state as State, command, { parsed: true }).state; }
      catch (error) {
        if (error instanceof MachineFailure || error instanceof MachineLimitError) continue;
        throw error;
      }
      const precondition = tag === undefined ? undefined : specification.requires[tag];
      if (precondition !== undefined) {
        const found = preconditions.get(tag!)!;
        const kind = checks(precondition, { state: node.state, command }) ? "accepted" : "refused";
        if (!found.some(example => example.kind === kind)) found.push({ kind, state: node.state, commands: node.commands, command, after });
      }
      if (!add(after, [...node.commands, command])) exhaustive = false;
    }
  }
  const invariants = new Map<string, LawExample>();
  for (const law of specification.invariants) {
    // Only a state the law holds in is an allowed one, so a broken law gets the deepest state it still holds in, or none.
    const kept = nodes.filter(node => checks(law.holds, node.state));
    if (kept.length === 0) continue;
    const deepest = kept.reduce((best, node) => node.commands.length > best.commands.length ? node : best, kept[0]!);
    invariants.set(law.name, { kind: "allowed", state: deepest.state, commands: deepest.commands });
  }
  return { invariants, preconditions, states: nodes.length, exhaustive };
}
