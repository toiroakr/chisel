import { runMachine, runMachineOutcomes } from "./machine.js";
import type { Machine, MachineOutcome } from "./machine.js";

interface OutcomeLimits {
  readonly maxCommands: number;
  readonly maxOutcomes: number;
  readonly crashes: boolean;
  readonly parsed?: boolean;
}

// The outcomes selected by a verification run: every fault outcome, or the one successful execution.
export function selectedOutcomes<State, Command>(machine: Machine<State, Command>, state: State, command: Command,
  limits: OutcomeLimits, faults: boolean): MachineOutcome<State, Command>[] {
  if (faults) return runMachineOutcomes(machine, state, command, limits);
  try {
    return [{ result: runMachine(machine, state, command, {
      maxCommands: limits.maxCommands,
      ...limits.parsed === undefined ? {} : { parsed: limits.parsed },
    }) }];
  } catch (error) {
    return [{ error }];
  }
}
