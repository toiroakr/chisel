// The session behind `chisel repl`. CLI code only: nothing in the library entries imports it.
const withoutFrom = <T extends object>(machine: T & { readonly initialFrom?: unknown }): Omit<T, "initialFrom"> => { const { initialFrom: _from, ...rest } = machine; return rest; };
import { listedStarts } from "./initial.js";
import { decode, encode } from "./codec.js";
import { domainOf } from "./domain.js";
import { runMachine } from "./machine.js";
import type { Machine, MachineExecution } from "./machine.js";
import { checkMachine } from "./machine-check.js";
import type { MachineSpecification } from "./machine-check.js";
import { array, enumOf, int, isVariantsSchema, object, string, tagOf } from "./schema.js";
import type { AnySchema } from "./schema.js";
import { checks } from "./world.js";

type AnyMachine = Machine<unknown, unknown>;

// run-machine and the repl print an execution the same way, so a state read in one can be pasted into the other.
export function encodeExecution(declaration: AnyMachine, result: MachineExecution<unknown, unknown>): unknown {
  const output = encode(object({ state: declaration.state, steps: array(object({
    command: declaration.command, before: declaration.state, after: declaration.state,
    refused: string().optional(), events: array((declaration.event ?? object({})) as AnySchema).optional(),
    performed: array(object({ name: string(), outcome: enumOf(["succeeded", "failed"] as const) })).optional(),
    died: object({ after: int() }).optional(),
  })) }), result);
  if (!output.success) throw new Error(output.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
  return output.value;
}

const HELP = [
  "init [#<index>|<state json>]  pick the initial state (several initial states are listed by index)",
  "step <command> [--fail a,b] [--die-after n]   run one command and print the next state and the steps",
  "commands                      list the commands the current state accepts, by their preconditions",
  "back                          go back to the state before the last init or step",
  "state                         print the current state",
  "invariants                    say which invariants hold now",
  "reach <goal>                  the shortest commands from here to a state a declared reach goal names",
  "help, quit",
].join("\n");

const pretty = (value: unknown) => JSON.stringify(value, undefined, 2);
const compact = (value: unknown) => JSON.stringify(value);

class ReplError extends Error {}

function json(text: string, what: string): unknown {
  try { return JSON.parse(text); } catch { throw new ReplError(`${what} must be valid JSON`); }
}

// What `run` of the session is given: the machine, and the declared properties when a specification was found for it.
export interface ReplTarget {
  readonly machine: AnyMachine;
  readonly specification?: MachineSpecification<unknown, unknown>;
  readonly maxCommands?: number;
}

// Reads commands from `lines`, one per call, and writes through `out` and `err`. Returns the number of commands that failed.
export async function runRepl(target: ReplTarget, lines: AsyncIterable<string>, out: (text: string) => void, err: (text: string) => void): Promise<number> {
  const { machine, specification } = target;
  let history: unknown[] = [];
  let failures = 0;
  const current = () => {
    if (history.length === 0) throw new ReplError("No state yet. Pick one with init");
    return history[history.length - 1];
  };
  const stateOf = (value: unknown) => {
    const decoded = decode(machine.state, value);
    if (!decoded.success) throw new ReplError(decoded.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    return decoded.value;
  };
  const showState = (state: unknown) => {
    const encoded = encode(machine.state, state);
    if (!encoded.success) throw new ReplError(encoded.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    out(pretty(encoded.value));
  };
  const commandOf = (text: string) => {
    let value: unknown;
    try { value = JSON.parse(text); } catch {
      // A bare word names a command with no fields: a member of an enum, or a case of a sum.
      const schema = machine.command as AnySchema;
      value = isVariantsSchema(schema) ? { [schema.discriminant]: text } : text;
    }
    const decoded = decode(machine.command, value);
    if (!decoded.success) throw new ReplError(decoded.issues.map(issue => `${issue.path}: ${issue.message}`).join("\n"));
    return decoded.value;
  };
  const encodedCommand = (command: unknown) => {
    const encoded = encode(machine.command, command);
    return encoded.success ? compact(encoded.value) : String(command);
  };

  const commands: Record<string, (argument: string) => void> = {
    init: argument => {
      const listed = () => listedStarts(machine, "the repl");
      const choices = argument === "" || /^#\d+$/.test(argument) ? listed() : [];
      if (argument === "") {
        if (choices.length !== 1) {
          choices.forEach((state, index) => { const encoded = encode(machine.state, state); out(`${index}: ${compact(encoded.success ? encoded.value : state)}`); });
          throw new ReplError(`${choices.length} initial states: pick one with init #<index>`);
        }
        history.push(choices[0]);
      } else if (/^#\d+$/.test(argument)) {
        const chosen = choices[Number(argument.slice(1))];
        if (chosen === undefined) throw new ReplError(`No initial state ${argument}; there are ${choices.length}`);
        history.push(chosen);
      } else history.push(stateOf(json(argument, "The state")));
      showState(current());
    },
    step: argument => {
      const state = current();
      const flags = { fail: new Set<string>(), die: undefined as number | undefined };
      // Options are read from the end only, so a command whose text holds "--fail" is left as written.
      let text = argument;
      for (;;) {
        const fail = /\s--fail\s+(\S+)$/.exec(text);
        const die = /\s--die-after\s+(\d+)$/.exec(text);
        const found = fail ?? die;
        if (found === null) break;
        if (fail !== null) for (const name of fail[1]!.split(",")) { if (name.trim()) flags.fail.add(name.trim()); }
        else flags.die = Number(die![1]);
        text = text.slice(0, found.index);
      }
      text = text.trim();
      if (text === "") throw new ReplError("step needs a command, such as step {\"type\":\"submit\"}");
      const command = commandOf(text);
      const result = runMachine(machine, state, command, {
        ...(target.maxCommands === undefined ? {} : { maxCommands: target.maxCommands }),
        fails: effect => flags.fail.has(effect.name),
        ...(flags.die === undefined ? {} : { dies: point => point.completed === flags.die }),
      });
      history.push(result.state);
      out(pretty(encodeExecution(machine, result)));
    },
    commands: () => {
      const state = current();
      const domain = domainOf(machine.command as AnySchema, 10000);
      for (const command of domain.values) {
        const tag = tagOf(machine.command as never, command);
        const precondition = tag === undefined ? undefined : specification?.requires[tag];
        const status = precondition === undefined ? "no precondition" : checks(precondition, { state, command }) ? "accepted" : "refused";
        out(`${encodedCommand(command)}  ${status}`);
      }
      if (!domain.exhaustive) out("(more commands than listed: the command schema is not exhaustively enumerable)");
    },
    back: () => {
      if (history.length <= 1) throw new ReplError("Nothing to go back to");
      history.pop();
      showState(current());
    },
    state: () => showState(current()),
    invariants: () => {
      const state = current();
      if (specification === undefined || specification.invariants.length === 0) { out("No invariants declared"); return; }
      for (const invariant of specification.invariants) out(`${invariant.name}: ${checks(invariant.holds, state) ? "holds" : "fails"}`);
    },
    reach: argument => {
      const state = current();
      const goals = specification?.reaches ?? [];
      if (specification === undefined || goals.length === 0) throw new ReplError("No reach goals declared");
      const goal = goals.find(item => item.name === argument);
      if (goal === undefined) throw new ReplError(`${argument === "" ? "reach needs a goal" : `No reach goal ${argument}`}. Declared: ${goals.map(item => item.name).join(", ")}`);
      // The search starts from the session's state: the specification is checked as if the machine began there, with its own invariants left out.
      const { interleavings: _interleavings, terminal: _terminal, ...declared } = specification;
      const from: MachineSpecification<unknown, unknown> = { ...declared, machine: { ...withoutFrom(machine), initial: [state] }, invariants: [], transitions: [], reaches: [goal], liveness: [], fair: [] };
      const report = checkMachine(from, { ...(target.maxCommands === undefined ? {} : { maxCommands: target.maxCommands }) });
      const found = report.reached?.[0];
      if (found?.status === "reached") {
        const path = found.trace?.commands ?? [];
        out(path.length === 0 ? `${goal.name}: reached now` : `${goal.name}: reached after ${path.map(encodedCommand).join(" ")}`);
      } else out(`${goal.name}: ${found?.status ?? report.status}${report.reason ?? report.counterexample?.reason ? ` (${report.reason ?? report.counterexample?.reason})` : ""}`);
    },
    help: () => out(HELP),
  };

  for await (const raw of lines) {
    const line = raw.trim();
    if (line === "" || line.startsWith("#")) continue;
    if (line === "quit" || line === "exit") break;
    const space = line.search(/\s/);
    const name = space === -1 ? line : line.slice(0, space);
    const handler = Object.hasOwn(commands, name) ? commands[name] : undefined;
    try {
      if (handler === undefined) throw new ReplError(`Unknown command ${name}. Type help`);
      handler(space === -1 ? "" : line.slice(space + 1).trim());
    } catch (error) {
      failures++;
      err(`error: ${error instanceof Error ? error.message : String(error)}`);
    }
  }
  return failures;
}
