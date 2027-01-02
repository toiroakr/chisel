import { domainOf } from "./domain.js";
import { MachineFailure, MachineLimitError, positiveLimit, runMachineOutcomes } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { checks } from "./world.js";
import type { MachineSpecification } from "./machine-check.js";
import type { Invariant } from "./world.js";

// A state that satisfies every invariant and a command whose next state breaks `invariant`: why Lean could not close that invariant's obligation.
// It says nothing of the state being reachable: `reached` is `false` only where the bounded checker (which ran first) explored every state and found it nowhere,
// and `"unknown"` where it was cut off or skipped. Either way the invariant may be true of every run and only too weak to be preserved:
// strengthen it with one more `invariant`, or the machine is wrong.
export interface InductionCounterexample {
  readonly invariant: string;
  readonly state: unknown;
  readonly command: unknown;
  readonly next: unknown;
  readonly reached: false | "unknown";
  readonly reason: string;
}

export function inductionCounterexample(specification: MachineSpecification<unknown, unknown>, unproved: readonly string[], reachability: "held" | "undetermined" | "skipped", options: { readonly domainLimit?: number }): InductionCounterexample | undefined {
  const open = specification.invariants.filter(item => unproved.includes(item.name));
  if (open.length === 0) return undefined;
  const limit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  // A law worked out by an expression may throw on a state no run reaches, which neither keeps the law nor shows where a command breaks it.
  const holds = (invariant: Invariant, state: unknown) => {
    try { return checks(invariant.holds, state); } catch { return undefined; }
  };
  const states = domainOf(specification.machine.state as never, limit).values.filter(state => specification.invariants.every(item => holds(item, state) === true));
  const commands = domainOf(specification.machine.command as never, limit).values;
  for (const state of states) for (const command of commands) {
    for (const outcome of runMachineOutcomes(specification.machine, state, command, { crashes: specification.crashes })) {
      const steps = outcome.result?.steps ?? (outcome.error instanceof MachineFailure || outcome.error instanceof MachineLimitError ? outcome.error.steps as readonly MachineStep<unknown, unknown>[] : []);
      for (const step of steps) for (const invariant of open) {
        if (holds(invariant, step.after) !== false || !specification.invariants.every(item => holds(item, step.before) === true)) continue;
        const reached = reachability === "held" ? false : "unknown";
        return { invariant: invariant.name, state: step.before, command: step.command, next: step.after, reached, reason: `${invariant.name} holds in the state and fails after the command; the state is ${reached === false ? "not a settled state of any run the bounded search explored" : "not known to be reached (the bounded search was cut off or skipped)"}, so either the invariant needs strengthening with one more invariant or the machine is wrong` };
      }
    }
  }
  return undefined;
}
