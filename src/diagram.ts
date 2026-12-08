import { domainOf } from "./domain.js";
import { startsOf } from "./initial.js";
import { deepEqual } from "./equal.js";
import { MachineLimitError, runMachineOutcomes, positiveLimit } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { violationOf } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { textOf } from "./explain.js";
import { tagOf } from "./schema.js";
import type { AnySchema } from "./schema.js";
import { stateKeys } from "./state-key.js";

export interface DiagramOptions<State> {
  // Folds the states into the nodes drawn: two states with the same view are one node. A string is the node's text as it is; anything else is written as JSON.
  readonly view?: (state: State) => unknown;
  // The most nodes drawn (default 60); past it the diagram is refused, since a picture that large explains nothing.
  readonly maxNodes?: number;
  // The most states explored (default 10000), counted before the view folds them.
  readonly maxStates?: number;
  readonly domainLimit?: number;
  readonly maxCommands?: number;
  readonly maxOutcomes?: number;
  // Also draw a command that leaves the state as it was, as a loop marked `no change`.
  readonly showRefusals?: boolean;
}

export type Diagram =
  | { readonly status: "drawn"; readonly text: string; readonly nodes: number; readonly edges: number; readonly violations: readonly string[]; readonly notes: readonly string[] }
  | { readonly status: "refused"; readonly reason: string };

const json = (value: unknown): string => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` : item) ?? "undefined";

const compact = (value: unknown): string => {
  if (typeof value === "string") return value;
  if (value !== null && typeof value === "object" && !Array.isArray(value)) {
    return Object.entries(value).map(([key, item]) => `${key}=${typeof item === "string" ? item : json(item)}`).join(", ");
  }
  return json(value);
};

// Mermaid ends a line at `;` or a newline and a name at a double quote, so a label is written without them.
const label = (text: string): string => text.replace(/\s+/g, " ").replace(/"/g, "'").replace(/;/g, ",");

interface Edge {
  readonly from: number;
  readonly to: number;
  readonly text: string;
  readonly noChange: boolean;
  steps: number[];
}

export function diagramMachine<State, Command>(specification: MachineSpecification<State, Command>, options: DiagramOptions<State> = {}): Diagram {
  const maxNodes = positiveLimit(options.maxNodes, 60, "maxNodes");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const maxOutcomes = positiveLimit(options.maxOutcomes, 1000, "maxOutcomes");
  const machine = specification.machine;
  const notes: string[] = [];
  const starts = startsOf(machine, domainLimit);
  if (starts.status === "too many") return { status: "refused", reason: `${starts.reason}, so the diagram is not drawn` };
  const commands = domainOf(machine.command as AnySchema, domainLimit);
  if (!commands.exhaustive) notes.push(`the commands were not all listed (more than domainLimit ${domainLimit}), so a command the diagram lacks may exist`);
  const view = options.view ?? ((state: State) => state);
  const nodeTexts: string[] = [];
  const nodeOf = (state: State): number => {
    const text = compact(view(state));
    const found = nodeTexts.indexOf(text);
    if (found >= 0) return found;
    nodeTexts.push(text);
    return nodeTexts.length - 1;
  };
  const keys = stateKeys();
  const seen = new Map<string, { state: State; index: number }[]>();
  const known = (state: State): number | undefined => seen.get(keys.of(state).key)?.find(other => deepEqual(other.state, state))?.index;
  const states: State[] = [];
  // How each state was first reached, for the shortest path to a violation.
  const parent: ({ readonly from: number; readonly edge: number } | undefined)[] = [];
  const edges: Edge[] = [];
  const edgeIndex = new Map<string, number>();
  const stopped = new Set<number>();
  const violated = new Set<number>();
  const violations: string[] = [];
  let pathMarked = false;
  const add = (state: State, from: { readonly from: number; readonly edge: number } | undefined): number => {
    const index = states.length;
    states.push(state);
    parent.push(from);
    const key = keys.of(state).key;
    seen.set(key, [...seen.get(key) ?? [], { state, index }]);
    return index;
  };
  for (const start of starts.states) {
    if (known(start) === undefined) {
      if (states.length >= maxStates) return { status: "refused", reason: `the machine starts from more than ${maxStates} states, so the diagram is not drawn; raise maxStates` };
      add(start, undefined);
    }
    const broken = violationOf(specification, [{ command: undefined as Command, before: start, after: start }]);
    if (broken !== undefined) {
      if (!violations.includes(broken.reason)) violations.push(broken.reason);
      violated.add(nodeOf(start));
      pathMarked = true;
    }
  }
  const startNodes = [...new Set(starts.states.map(nodeOf))];
  let errors = 0;
  for (let at = 0; at < states.length; at++) {
    const state = states[at]!;
    const fromNode = nodeOf(state);
    for (const command of commands.values as Command[]) {
      const tag = tagOf(machine.command as never, command) ?? (typeof command === "string" ? command : "command");
      const precondition = specification.requires[tag];
      const name = precondition === undefined ? tag : `${tag} [when ${textOf(precondition)}]`;
      for (const outcome of runMachineOutcomes(machine, state, command, { maxCommands, maxOutcomes, crashes: specification.crashes })) {
        if (outcome.result === undefined) {
          if (outcome.error instanceof MachineLimitError) return { status: "refused", reason: `${outcome.error.message}, so the diagram would leave runs out; raise maxCommands or maxOutcomes (--max-commands, --max-outcomes)` };
          errors++;
          continue;
        }
        const steps: readonly MachineStep<State, Command>[] = outcome.result.steps;
        const after = outcome.result.state;
        const cut = steps.find(step => step.performed?.some(item => item.outcome === "failed") || step.died !== undefined);
        const failedEffect = cut?.performed?.find(item => item.outcome === "failed")?.name;
        const toNode = nodeOf(after);
        const noChange = cut === undefined && deepEqual(state, after);
        const how = cut === undefined ? name : cut.died !== undefined
          ? `${name}, died ${cut.died.after === 0 ? "before its first effect" : `after effect ${cut.died.after}`}`
          : `${name}, ${failedEffect} failed`;
        const text = noChange ? `${how} (no change)` : how;
        const id = `${fromNode}|${toNode}|${text}`;
        let edge = edgeIndex.get(id);
        if (edge === undefined) { edge = edges.length; edges.push({ from: fromNode, to: toNode, text, noChange, steps: [] }); edgeIndex.set(id, edge); }
        if (cut !== undefined) stopped.add(toNode);
        let target = known(after);
        if (target === undefined) {
          if (states.length >= maxStates) {
            return { status: "refused", reason: `more than ${maxStates} states were reached before the search ended, so the diagram is not drawn; give a view that folds them (for example state => state.phase) or raise maxStates` };
          }
          target = add(after, { from: at, edge });
        }
        const broken = violationOf(specification, steps);
        if (broken === undefined) continue;
        if (!violations.includes(broken.reason)) violations.push(broken.reason);
        violated.add(toNode);
        if (pathMarked) continue;
        pathMarked = true;
        const path = [edge];
        for (let walk = at; parent[walk] !== undefined; walk = parent[walk]!.from) path.unshift(parent[walk]!.edge);
        path.forEach((item, order) => { edges[item]!.steps.push(order + 1); });
      }
    }
  }
  if (errors > 0) notes.push(`${errors} runs ended in an error and are not drawn`);
  const nodeCount = nodeTexts.length;
  if (nodeCount > maxNodes) {
    return { status: "refused", reason: `the machine reaches ${states.length} states (${nodeCount} nodes as viewed), more than the ${maxNodes} a diagram can show; give a view that folds them (for example state => state.phase), or raise maxNodes` };
  }
  const shown = edges.filter(edge => options.showRefusals || !edge.noChange);
  const lines = ["stateDiagram-v2"];
  nodeTexts.forEach((text, index) => lines.push(`    state "${label(text) === "" ? " " : label(text)}" as s${index}`));
  for (const node of startNodes) lines.push(`    [*] --> s${node}`);
  for (const edge of shown) lines.push(`    s${edge.from} --> s${edge.to}: ${edge.steps.length === 0 ? "" : `counterexample ${edge.steps.join(", ")}: `}${label(edge.text)}`);
  if (violated.size > 0) {
    lines.push("    classDef violated fill:#fdd,stroke:#c00,color:#600");
    for (const node of violated) lines.push(`    class s${node} violated`);
  }
  const dashed = [...stopped].filter(node => !violated.has(node));
  if (dashed.length > 0) {
    lines.push("    classDef stopped stroke-dasharray: 4 4");
    for (const node of dashed) lines.push(`    class s${node} stopped`);
  }
  return { status: "drawn", text: `${lines.join("\n")}\n`, nodes: nodeCount, edges: shown.length, violations, notes };
}
