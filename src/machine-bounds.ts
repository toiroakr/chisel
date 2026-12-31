// The small values a specification checks its machine over, where the machine itself takes any id or amount in production.
import { domainOf } from "./domain.js";
import { SpecificationError } from "./errors.js";
import type { Machine } from "./machine.js";
import type { AnySchema, Schema } from "./schema.js";

export interface MachineBounds<State, Command> {
  // The states to go on from. One a step leads to that the machine takes and this refuses is still held to the laws, but nothing is run from it.
  readonly state?: Schema<State>;
  // The commands to run.
  readonly command?: Schema<Command>;
}

interface Bounded { readonly machine: Machine<any, any>; readonly bounds?: MachineBounds<any, any> }

const COMMANDS_TRIED = 1000;

export const commandSchemaOf = (specification: Bounded): AnySchema => (specification.bounds?.command ?? specification.machine.command) as AnySchema;

export const withinBounds = (specification: Bounded, state: unknown): boolean =>
  specification.bounds?.state === undefined || specification.bounds.state.parse(state).success;

const isSchema = (value: unknown): boolean => typeof (value as { parse?: unknown } | null | undefined)?.parse === "function";

// The machine a search starts: where its starts are drawn from its state schema, they are drawn from the bounded one. A proof reads the machine as declared, so this is never what `specifyMachine` keeps.
export function startingMachine<State, Command>(specification: { readonly machine: Machine<State, Command>; readonly bounds?: MachineBounds<State, Command> }): Machine<State, Command> {
  const { machine, bounds } = specification;
  return bounds?.state === undefined || machine.initialFrom === undefined ? machine : { ...machine, initialFrom: { ...machine.initialFrom, schema: bounds.state } };
}

// The specification a search lists the starts of. `withStarts` itself reads the machine as declared, since the proofs list their starts with it too.
export const bounded = <T extends Bounded>(specification: T): T => {
  const machine = startingMachine(specification);
  return machine === specification.machine ? specification : { ...specification, machine };
};

export function assertBounds<State, Command>(machine: Machine<State, Command>, bounds: MachineBounds<State, Command> | undefined): void {
  if (bounds === undefined) return;
  if (typeof bounds !== "object" || bounds === null || (bounds.state === undefined && bounds.command === undefined)) throw new SpecificationError(`Machine ${machine.name} bounds give a state schema, a command schema or both`);
  for (const key of Object.keys(bounds)) if (key !== "state" && key !== "command") throw new SpecificationError(`Machine ${machine.name} bounds have no ${key}: they give a state schema, a command schema or both`);
  for (const key of ["state", "command"] as const) if (bounds[key] !== undefined && !isSchema(bounds[key])) throw new SpecificationError(`Machine ${machine.name} bounds.${key} is not a schema`);
  if (bounds.command !== undefined) for (const command of domainOf(bounds.command as AnySchema, COMMANDS_TRIED).values) {
    const parsed = machine.command.parse(command);
    if (!parsed.success) throw new SpecificationError(`Machine ${machine.name} bounds.command holds a command the machine does not take: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
  }
  if (bounds.state === undefined) return;
  machine.initial.forEach((start, index) => {
    const parsed = bounds.state!.parse(start);
    if (!parsed.success) throw new SpecificationError(`Machine ${machine.name} initial state ${index + 1} is outside bounds.state: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
  });
  if (machine.initialFrom !== undefined && machine.initialFrom.schema !== machine.state) throw new SpecificationError(`Machine ${machine.name} draws its starts from a schema of its own, which bounds.state would replace: give initialFrom the state schema and write the rest in where`);
}
