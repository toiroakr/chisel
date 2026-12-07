import { SpecificationError } from "./errors.js";
import { MachineFailure, runMachine } from "./machine.js";
import type { Machine, MachineExecution, MachineStep } from "./machine.js";
import { describeRule } from "./rule.js";
import type { TermOf } from "./rule.js";
import { checks, invariant } from "./world.js";

type RunOptions<Command> = Parameters<typeof runMachine<unknown, Command>>[3];

export class ScenarioFailure<State = unknown, Command = unknown> extends SpecificationError {
  constructor(message: string, readonly steps: readonly MachineStep<State, Command>[]) {
    super(message);
    this.name = "ScenarioFailure";
  }
}

type Item<State, Command> =
  | { readonly kind: "then"; readonly command: Command; readonly options: RunOptions<Command> }
  | { readonly kind: "expect"; readonly name: string; readonly holds: unknown };

const show = (value: unknown) => JSON.stringify(value, (_key, item) => typeof item === "bigint" ? `${item}n` : item);

export interface Scenario<State, Command> {
  then(command: NoInfer<Command>, options?: RunOptions<NoInfer<Command>>): Scenario<State, Command>;
  expect<T = State>(name: string, condition: (state: TermOf<T>) => unknown): Scenario<State, Command>;
  run(): MachineExecution<State, Command>;
}

// Quint's `init.then(up).then(up).expect(n == 2)`: the commands run one after another from `start`, and an expectation holds of the state after the command written before it.
export function scenario<State, Command>(machine: Machine<State, Command>, start: NoInfer<State>): Scenario<State, Command> {
  const build = (items: readonly Item<State, Command>[]): Scenario<State, Command> => ({
    then: (command, options = {}) => build([...items, { kind: "then", command, options: options as RunOptions<Command> }]),
    expect: (name, condition) => build([...items, { kind: "expect", name, holds: invariant<never>(name, condition as never).holds }]),
    run() {
      const parsed = machine.state.parse(start);
      if (!parsed.success) throw new SpecificationError(`Scenario start state: ${parsed.issues.map(issue => `${issue.path}: ${issue.message}`).join("; ")}`);
      let state = parsed.value;
      let steps: readonly MachineStep<State, Command>[] = [];
      let place = 0;
      let last: string | undefined;
      for (const item of items) {
        if (item.kind === "then") {
          place++;
          last = `after command ${place} ${show(item.command)}`;
          try {
            const result = runMachine(machine, state, item.command, item.options as never);
            state = result.state;
            steps = [...steps, ...result.steps];
          } catch (error) {
            throw new ScenarioFailure(`Scenario command ${place} ${show(item.command)} did not run: ${error instanceof Error ? error.message : String(error)}`, [...steps, ...(error instanceof MachineFailure ? error.steps : [])]);
          }
        } else if (!checks(item.holds, state)) {
          const rule = item.holds as Parameters<typeof describeRule>[0];
          throw new ScenarioFailure(`Scenario expectation "${item.name}" failed ${last ?? "at the start"}: state ${show(state)}${typeof rule === "object" && rule !== null && "kind" in rule ? ` breaks ${describeRule(rule)}` : ""}`, steps);
        }
      }
      return { state, steps };
    },
  });
  return build([]);
}
