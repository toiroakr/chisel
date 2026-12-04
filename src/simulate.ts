import { domainOf } from "./domain.js";
import { EvaluationLimit } from "./exact.js";
import { MachineFailure, MachineLimitError, positiveLimit, runMachine } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { notesOfLaw, violationOf } from "./machine-check.js";
import type { MachineSpecification, MachineTrace } from "./machine-check.js";
import type { LawNotes } from "./world.js";
import { SpecificationError } from "./behavior.js";
import type { AnySchema } from "./schema.js";
import { checks, mulberry32 } from "./world.js";

export interface SimulationReport<State, Command> {
  // Sampling proves nothing, so there is no `held`: a run that found nothing is `undetermined`.
  readonly status: "broken" | "undetermined";
  readonly runs: number;
  readonly steps: number;
  readonly seed: number;
  readonly reason: string;
  readonly reproduce: string;
  readonly counterexample?: MachineTrace<State, Command>;
}

// Samples random runs of a machine, for a state space too large to enumerate with `checkMachine`.
// One seeded stream drives every choice (the start, each command, each failing effect and death),
// so the same seed gives the same runs.
export function simulateMachine<State, Command>(specification: MachineSpecification<State, Command>, options: {
  readonly runs?: number;
  readonly steps?: number;
  readonly seed?: number;
  readonly maxCommands?: number;
  readonly domainLimit?: number;
  // The chance that an effect fails (and, for a machine that declares `crashes`, that the process dies at a point), from 0 to 1. Default 0.2.
  readonly faultRate?: number;
} = {}): SimulationReport<State, Command> {
  const runs = positiveLimit(options.runs, 100, "runs");
  const length = positiveLimit(options.steps, 20, "steps");
  const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
  const domainLimit = positiveLimit(options.domainLimit, 10000, "domainLimit");
  const seed = options.seed ?? 1;
  // The random source reads a seed as 32 unsigned bits, so any other number would draw the runs of another seed.
  if (!Number.isInteger(seed) || seed < 0 || seed > 0xffffffff) {
    throw new SpecificationError(`seed must be an integer from 0 to 4294967295, but was ${seed}`);
  }
  const faultRate = options.faultRate ?? 0.2;
  if (!(faultRate >= 0 && faultRate <= 1)) throw new SpecificationError(`faultRate must be from 0 to 1, but was ${faultRate}`);
  if (specification.liveness.length > 0) throw new SpecificationError(`Machine ${specification.name} declares liveness, which only checkMachine reads`);
  if (specification.terminal !== undefined) throw new SpecificationError(`Machine ${specification.name} declares terminal, which only checkMachine reads`);
  const reproduce = `Use seed=${seed} to reproduce`;
  const random = mulberry32(seed);
  const commands = domainOf(specification.machine.command as AnySchema, domainLimit).values as Command[];
  let incomplete: string | undefined;
  let total = 0;
  const report = (completed: number): SimulationReport<State, Command> => ({
    status: "undetermined", runs: completed, steps: total, seed, reproduce,
    reason: incomplete === undefined ? `sampled ${completed} runs, no violation` : `sampled ${completed} runs, no violation, but ${incomplete}`,
  });
  // `commands` are the ones the simulation drew; the steps also hold the commands a machine emitted.
  const broken = (completed: number, start: State, commands: readonly Command[], steps: readonly MachineStep<State, Command>[], reason: string, law?: LawNotes): SimulationReport<State, Command> => ({
    status: "broken", runs: completed, steps: total, seed, reason, reproduce,
    counterexample: { start, commands, steps, reason, ...notesOfLaw(law) },
  });
  for (const start of specification.machine.initial) {
    let failed;
    try { failed = specification.invariants.find(item => !checks(item.holds, start)); }
    catch (error) {
      if (!(error instanceof EvaluationLimit)) throw error;
      incomplete ??= error.message;
      continue;
    }
    if (failed) return broken(0, start, [], [], `Initial state violates ${failed.name}`, failed);
  }
  if (commands.length === 0) {
    incomplete = "the command schema has no value to draw";
    return report(0);
  }
  const pick = <T>(items: readonly T[]) => items[Math.floor(random() * items.length)] as T;
  for (let run = 0; run < runs; run++) {
    const start = pick(specification.machine.initial);
    let state = start;
    const steps: MachineStep<State, Command>[] = [];
    const drawn: Command[] = [];
    for (let step = 0; step < length; step++) {
      const command = pick(commands);
      total++;
      drawn.push(command);
      let taken: readonly MachineStep<State, Command>[];
      try {
        const result = runMachine(specification.machine, state, command, { maxCommands,
          fails: () => random() < faultRate, ...(specification.crashes ? { dies: () => random() < faultRate } : {}) });
        taken = result.steps;
        state = result.state;
      } catch (error) {
        if (error instanceof MachineLimitError) {
          // The steps completed before the limit may already break a property.
          const done = error.steps as MachineStep<State, Command>[];
          let found: ReturnType<typeof violationOf>;
          try { found = violationOf(specification, done); }
          catch (inner) { if (!(inner instanceof EvaluationLimit)) throw inner; }
          if (found !== undefined) return broken(run + 1, start, drawn, [...steps, ...done], found.reason, found.law);
          incomplete ??= error.message;
          break;
        }
        if (!(error instanceof MachineFailure)) throw error;
        return broken(run + 1, start, drawn, [...steps, ...error.steps as MachineStep<State, Command>[]], error.message);
      }
      steps.push(...taken);
      let found: ReturnType<typeof violationOf>;
      try { found = violationOf(specification, taken); }
      catch (error) {
        if (!(error instanceof EvaluationLimit)) throw error;
        incomplete ??= error.message;
        break;
      }
      if (found !== undefined) return broken(run + 1, start, drawn, steps, found.reason, found.law);
    }
  }
  return report(runs);
}
