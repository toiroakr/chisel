// Runs of one machine that share a single state. Each run reads the state when it starts a
// command and then performs that command's effects one step at a time, and every order in which
// the steps of the runs can interleave is explored.
import { externalWrites, type ExternalWrite } from "./external.js";
import { listedStarts } from "./initial.js";
import { SpecificationError } from "./behavior.js";
import { deepEqual } from "./equal.js";
import { EvaluationLimit } from "./exact.js";
import { evaluateCommand, positiveLimit } from "./machine.js";
import type { EvaluatedCommand } from "./machine.js";
import type { MachineSpecification } from "./machine-check.js";
import { checks, refusedBy } from "./world.js";
import { refuseAssumed } from "./machine-refine.js";
import type { Carrying } from "./carrying.js";

export interface InterleavingStep<State, Command, Faults extends boolean = false> {
  readonly copy: number;
  // `read` takes a snapshot of the shared state, `write` performs an effect, `run` is a command that
  // declared a state instead of effects, and `refused` is a guarded write that found the state changed.
  readonly action: "read" | "run" | "write" | "refused" | (Faults extends true ? "failed" | "crashed" | "writeCrash" : never);
  readonly command: Command;
  readonly effect?: string;
  readonly before: State;
  readonly after: State;
}

export interface ExternalStep<State> extends ExternalWrite<State> {
  readonly action: "external";
  /** Zero-based index in the supplied external writes. */
  readonly index: number;
}

type ObservedStep<S, C> = InterleavingStep<S, C, boolean> | ExternalStep<S>;

export interface InterleavingTrace<State, Command, Faults extends boolean = false, External extends boolean = false> {
  readonly start: State;
  readonly steps: readonly (InterleavingStep<State, Command, Faults> | (External extends true ? ExternalStep<State> : never))[];
  readonly reason: string;
}

export type InterleavingReport<State, Command, Faults extends boolean = false, External extends boolean = false> = Carrying<InterleavingReportFields<State, Command, Faults, External>, "broken", "counterexample">;
export interface InterleavingReportFields<State, Command, Faults extends boolean = false, External extends boolean = false> {
  readonly status: "held" | "broken" | "undetermined";
  readonly states: number;
  readonly reason?: string;
  readonly counterexample?: InterleavingTrace<State, Command, Faults, External>;
  // How each copy ended, with the shared state they left, for every interleaving that ran to the end.
  readonly terminals: readonly { readonly statuses: readonly ("finished" | "refused" | (Faults extends true ? "crashed" : never))[]; readonly state: State }[];
}

interface Active<State, Command> {
  readonly command: Command;
  readonly effects: NonNullable<EvaluatedCommand<State, Command>["effects"]>;
  readonly index: number;
  readonly seen: State;
  readonly readVersion: number;
  readonly commands: readonly Command[];
}

interface Copy<State, Command> {
  readonly queue: readonly Command[];
  readonly active?: Active<State, Command>;
  readonly status: "running" | "finished" | "refused" | "crashed";
  readonly started: number;
}

export interface Joint<State, Command> {
  // Only the translation check observes the previous write, as Trans does.
  readonly previous?: State;
  readonly state: State;
  readonly version: number;
  readonly copies: readonly Copy<State, Command>[];
}

interface Node<State, Command> {
  readonly joint: Joint<State, Command>;
  readonly start: State;
  readonly parent?: number;
  readonly step?: ObservedStep<State, Command>;
}

const isRecord = (value: unknown): value is Record<string, unknown> =>
  typeof value === "object" && value !== null && !Array.isArray(value) && Object.getPrototypeOf(value) === Object.prototype;

// What an effect writes onto the state as it is now: the fields it changed from what its run last saw
// (a field it left out is removed).
export function written<State>(seen: State, now: State, after: State, writes?: readonly string[]): { readonly state: State; readonly wrote: boolean } {
  if (isRecord(seen) && isRecord(now) && isRecord(after)) {
    const fields = writes ?? [...new Set([...Object.keys(seen), ...Object.keys(after)])].filter(key => !deepEqual(seen[key], after[key]));
    const next: Record<string, unknown> = { ...now };
    for (const key of fields) { if (Object.hasOwn(after, key)) next[key] = after[key]; else delete next[key]; }
    return { state: next as State, wrote: fields.length > 0 };
  }
  const wrote = writes !== undefined ? writes.length > 0 : !deepEqual(seen, after);
  return { state: wrote ? after : now, wrote };
}

interface EffectMove<State> {
  readonly action: "write" | "refused" | "crashed" | "failed" | "writeCrash";
  readonly state: State;
  readonly wrote: boolean;
}

// Keep the order of alternatives in sync with EffectTrace.choices. A dead
// process cannot recover. Only a successful final write can race delivery.
export function effectMoves<State>(seen: State, now: State, effect: NonNullable<EvaluatedCommand<State, unknown>["effects"]>[number],
  stale: boolean, last: boolean, faults: boolean): EffectMove<State>[] {
  const crash: EffectMove<State> = { action: "crashed", state: now, wrote: false };
  if (effect.ifUnchanged && stale) {
    const refused: EffectMove<State> = { action: "refused", state: now, wrote: false };
    return faults ? [refused, crash] : [refused];
  }
  const patch = written(seen, now, effect.state, effect.writes);
  const moves: EffectMove<State>[] = [{ action: "write", ...patch }];
  if (faults) {
    const declared = Object.hasOwn(effect, "failure");
    moves.push(crash, { action: "failed", state: declared ? effect.failure as State : now, wrote: declared });
    if (last) moves.push({ action: "writeCrash", ...patch });
  }
  return moves;
}

// JSON narrows the search but cannot decide equality. In particular, -0 and
// +0 have the same spelling and can produce different inferred write sets.
function isNew<T>(seen: Map<string, T[]>, value: T, remember = true): boolean {
  const key = JSON.stringify(value, (_key, item) => {
    if (typeof item === "bigint") return `${item}n`;
    return Object.is(item, -0) ? "-0" : item;
  }) ?? "undefined";
  const bucket = seen.get(key);
  if (bucket?.some(previous => deepEqual(previous, value))) return false;
  if (remember) {
    if (bucket) bucket.push(value);
    else seen.set(key, [value]);
  }
  return true;
}

interface InterleavingOptions<State, Command> {
  /** Explore failures and process death at effect boundaries. Defaults to false. */
  readonly faults?: boolean;
  readonly external?: readonly ExternalWrite<NoInfer<State>>[];
  // The command each copy runs, one copy per entry.
  readonly copies: readonly NoInfer<Command>[];
  // The shared states to start from; the machine's initial states by default.
  readonly starts?: readonly NoInfer<State>[];
  readonly maxStates?: number;
  readonly maxCopies?: number;
  readonly maxCommands?: number;
}

export function checkInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command> & { readonly faults?: false; readonly external?: never }): InterleavingReport<State, Command>;
export function checkInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command> & { readonly external?: never }): InterleavingReport<State, Command, boolean>;
export function checkInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command> & { readonly faults?: false }): InterleavingReport<State, Command, false, boolean>;
export function checkInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command>): InterleavingReport<State, Command, boolean, boolean>;
export function checkInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command>): InterleavingReport<State, Command, boolean, boolean> {
  return exploreInterleavings(specification, options);
}

// Validation needs the edges even when a law fails or the target was seen before.
export function exploreInterleavings<State, Command>(specification: MachineSpecification<State, Command>,
  options: InterleavingOptions<State, Command>,
  observe?: (before: Joint<State, Command> | undefined, after: Joint<State, Command>, step?: ObservedStep<State, Command>) => void,
): InterleavingReport<State, Command, boolean, boolean> {
  refuseAssumed(specification, "checkInterleavings");
  if (options.faults !== undefined && typeof options.faults !== "boolean") throw new SpecificationError("Expected faults to be a boolean");
  const maxStates = positiveLimit(options.maxStates, 10000, "maxStates");
  const maxCopies = positiveLimit(options.maxCopies, 2, "maxCopies");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const machine = specification.machine;
  if (options.copies.length === 0) throw new SpecificationError(`Machine ${machine.name} has no copy to run`);
  if (options.copies.length > maxCopies) {
    return { status: "undetermined", states: 0, reason: `${options.copies.length} copies exceed maxCopies (${maxCopies})`, terminals: [] };
  }
  if (options.starts?.length === 0) throw new SpecificationError(`Machine ${machine.name} has no state to start from`);
  const shape = (machine.state as { shape?: object }).shape;
  const fieldNames = shape === undefined ? undefined : Object.keys(shape);
  const commands = options.copies.map((command, index) => {
    const parsed = machine.command.parse(command);
    if (!parsed.success) throw new SpecificationError(`Copy ${index}: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return parsed.value;
  });
  const parseState = (value: unknown): State => {
    const parsed = machine.state.parse(value);
    if (!parsed.success) throw new SpecificationError(`${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
    return parsed.value;
  };

  const external = externalWrites(machine.state, options.external);
  const nodes: Node<State, Command>[] = [];
  const seen = new Map<string, Joint<State, Command>[]>();
  type Terminal = { statuses: ("finished" | "refused" | "crashed")[]; state: State };
  const terminalIndex = new Map<string, Terminal[]>();
  const terminals: Terminal[] = [];
  let incomplete: string | undefined;

  const trace = (index: number, extra: ObservedStep<State, Command> | undefined, reason: string): InterleavingTrace<State, Command, boolean, boolean> => {
    const steps: ObservedStep<State, Command>[] = extra === undefined ? [] : [extra];
    for (let current: number | undefined = index; current !== undefined; current = nodes[current]!.parent) {
      const step = nodes[current]!.step;
      if (step !== undefined) steps.unshift(step);
    }
    return { start: nodes[index]!.start, steps, reason };
  };

  const violation = (before: State, after: State): string | undefined => {
    const broken = specification.invariants.find(invariant => !checks(invariant.holds, after));
    if (broken) return `Invariant ${broken.name} failed`;
    for (const transition of specification.transitions) {
      const reason = refusedBy(transition, specification.name, before, after);
      if (reason !== undefined) return reason;
    }
    return undefined;
  };

  type Result = { joint: Joint<State, Command>; step: ObservedStep<State, Command>; wrote: boolean };
  const advance = (joint: Joint<State, Command>, index: number): Result[] => {
    const copy = joint.copies[index]!;
    const replace = (next: Copy<State, Command>, state: State, version: number): Joint<State, Command> =>
      ({ state, version, copies: joint.copies.map((item, position) => position === index ? next : item) });
    const ended = (queue: readonly Command[]): "running" | "finished" => queue.length === 0 ? "finished" : "running";
    const active = copy.active;
    if (active === undefined) {
      const command = copy.queue[0]!;
      const rest = copy.queue.slice(1);
      const evaluated = evaluateCommand(machine, joint.state, command);
      const started = copy.started + 1;
      if (evaluated.effects === undefined) {
        const next = written(joint.state, joint.state, evaluated.state as State);
        const queue = [...rest, ...evaluated.commands];
        return [{ joint: replace({ queue, status: ended(queue), started }, parseState(next.state), joint.version + (next.wrote ? 1 : 0)),
          step: { copy: index, action: "run", command, before: joint.state, after: next.state }, wrote: next.wrote }];
      }
      for (const declared of evaluated.effects) {
        const unknown = fieldNames === undefined ? undefined : declared.writes?.find(key => !fieldNames.includes(key));
        if (unknown !== undefined) throw new SpecificationError(`Effect ${declared.name} writes ${unknown}, which the state does not have`);
      }
      if (evaluated.effects.length === 0) {
        const queue = [...rest, ...evaluated.commands];
        return [{ joint: replace({ queue, status: ended(queue), started }, joint.state, joint.version),
          step: { copy: index, action: "read", command, before: joint.state, after: joint.state }, wrote: false }];
      }
      return [{ joint: replace({ queue: rest, status: "running", started,
        active: { command, effects: evaluated.effects, index: 0, seen: joint.state, readVersion: joint.version, commands: evaluated.commands } }, joint.state, joint.version),
        step: { copy: index, action: "read", command, before: joint.state, after: joint.state }, wrote: false }];
    }
    const effect = active.effects[active.index]!;
    const last = active.index === active.effects.length - 1;
    return effectMoves(active.seen, joint.state, effect, joint.version !== active.readVersion, last, options.faults ?? false)
      .map(({ action, state, wrote }) => {
        const started = copy.started;
        let next: Copy<State, Command>;
        if (action === "refused" || action === "crashed" || action === "writeCrash") {
          next = { queue: [], status: action === "refused" ? "refused" : "crashed", started };
        } else if (action === "failed" || last) {
          const queue = action === "failed" ? copy.queue : [...copy.queue, ...active.commands];
          next = { queue, status: ended(queue), started };
        } else {
          next = { queue: copy.queue, status: "running", started, active: { ...active, index: active.index + 1, seen: effect.state } };
        }
        const after = action === "write" || action === "writeCrash" ? parseState(state) : state;
        return { joint: replace(next, after, joint.version + (wrote ? 1 : 0)),
          step: { copy: index, action, command: active.command, effect: effect.name, before: joint.state, after }, wrote };
      });
  };

  const enqueue = (joint: Joint<State, Command>, start: State, parent: number | undefined, step: ObservedStep<State, Command> | undefined): number | undefined => {
    if (!isNew(seen, joint, nodes.length < maxStates)) return undefined;
    if (nodes.length === maxStates) {
      incomplete ??= `Reached maxStates (${maxStates}) before exploring every interleaving`;
      return undefined;
    }
    nodes.push({ joint, start, ...(parent === undefined ? {} : { parent }), ...(step === undefined ? {} : { step }) });
    return nodes.length - 1;
  };

  for (const initial of options.starts ?? listedStarts(machine, "checkInterleavings", 10000, { signedZero: true })) {
    const state = parseState(initial);
    let broken: string | undefined;
    try { broken = specification.invariants.find(invariant => !checks(invariant.holds, state))?.name; }
    catch (error) { if (!(error instanceof EvaluationLimit)) throw error; incomplete ??= error.message; continue; }
    if (broken !== undefined) return { status: "broken", states: 0, terminals: [],
      counterexample: { start: state, steps: [], reason: `Initial state violates ${broken}` } };
    const initialJoint = { state, version: 0, ...(observe ? { previous: state } : {}), copies: commands.map(command => ({ queue: [command], status: "running" as const, started: 0 })) };
    observe?.(undefined, initialJoint);
    enqueue(initialJoint, state, undefined, undefined);
  }

  for (let index = 0; index < nodes.length; index++) {
    const node = nodes[index]!;
    const running = node.joint.copies.flatMap((copy, position) => copy.status === "running" ? [position] : []);
    if (running.length === 0) {
      const statuses = node.joint.copies.map(copy => copy.status as "finished" | "refused" | "crashed");
      const terminal = { statuses, state: node.joint.state };
      if (isNew(terminalIndex, terminal)) terminals.push(terminal);
    }
    const follow = (result: Result): InterleavingReport<State, Command, boolean, boolean> | undefined => {
      if (result.wrote) {
        let reason: string | undefined;
        try { reason = violation(node.joint.state, result.joint.state); }
        catch (error) { if (!(error instanceof EvaluationLimit)) throw error; incomplete ??= error.message; return; }
        if (reason !== undefined) return { status: "broken", states: nodes.length, terminals,
          counterexample: trace(index, result.step, reason) };
      }
      let target = result.joint;
      if (observe) {
        const writes = result.wrote || result.step.action === "run" || result.step.action === "write" || result.step.action === "writeCrash";
        target = { ...target, previous: writes ? node.joint.state : node.joint.previous! };
        observe(node.joint, target, result.step);
      }
      enqueue(target, node.start, index, result.step);
      return undefined;
    };
    for (const position of running) {
      if (node.joint.copies[position]!.started >= maxCommands && node.joint.copies[position]!.active === undefined) {
        incomplete ??= `Copy ${position} exceeded ${maxCommands} commands`;
        continue;
      }
      let results: Result[];
      try { results = advance(node.joint, position); }
      catch (error) {
        if (error instanceof EvaluationLimit) { incomplete ??= error.message; continue; }
        if (!(error instanceof Error)) throw error;
        return { status: "broken", states: nodes.length, terminals,
          counterexample: trace(index, undefined, error.message) };
      }
      for (const result of results) {
        const broken = follow(result);
        if (broken) return broken;
      }
    }
    for (const [i, edge] of external.entries()) {
      if (!deepEqual(node.joint.state, edge.before)) continue;
      // An outside write invalidates ALL active snapshots, even on ABA.
      // Only version equality is observable. Renumbering here keeps cycles
      // finite without limiting the number of environment events.
      const copies = node.joint.copies.map(copy => copy.active === undefined ? copy :
        { ...copy, active: { ...copy.active, readVersion: 0 } });
      const broken = follow({ joint: { state: edge.after, version: 1, copies }, wrote: true,
        step: { action: "external", index: i, before: node.joint.state, after: edge.after } });
      if (broken) return broken;
    }
  }
  return incomplete === undefined
    ? { status: "held", states: nodes.length, terminals }
    : { status: "undetermined", states: nodes.length, reason: incomplete, terminals };
}
