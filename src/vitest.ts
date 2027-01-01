import { expect } from "vitest";
import { verify } from "./proof.js";
import type { AnyImplementation } from "./behavior.js";
import type { ProofReport } from "./proof.js";
import type { MachineReport } from "./machine-check.js";
import type { SimulationReport } from "./simulate.js";
import { whyMachineBroken, whyMutantsSurvived, whyNotPassed, whyNotReached, whyNotVerified, whyViolated } from "./matchers.js";

// `import "@toiroakr/chisel/vitest"` once (a setup file, or a test file) registers the matchers; the plain functions are in `@toiroakr/chisel/matchers`.
const isImplementation = (value: unknown): value is AnyImplementation => (value as { kind?: unknown } | null)?.kind === "implementation";

expect.extend({
  toBeVerified(received: AnyImplementation | ProofReport) {
    const report = isImplementation(received) ? verify(received) : received;
    const why = whyNotVerified(report);
    return { pass: why === undefined, message: () => why ?? "expected the model not to be verified, but it is" };
  },
  toBeHeld(received: MachineReport<unknown, unknown>) {
    const why = whyMachineBroken(received);
    return { pass: why === undefined, message: () => why ?? "expected the machine not to hold, but it held" };
  },
  toKillAllMutants(received: MachineReport<unknown, unknown>) {
    const why = whyMutantsSurvived(received);
    return { pass: why === undefined, message: () => why ?? `expected some mutant to survive, but all ${received.mutants?.length ?? 0} were killed` };
  },
  toHavePassed(received: Parameters<typeof whyNotPassed>[0]) {
    const why = whyNotPassed(received);
    return { pass: why === undefined, message: () => why ?? "expected the check not to pass, but it passed" };
  },
  toFindNoViolation(received: SimulationReport<unknown, unknown>) {
    const why = whyViolated(received);
    return { pass: why === undefined, message: () => why ?? `expected a run to break the machine, but ${received.runs} did not` };
  },
  toReachEveryGoal(received: Parameters<typeof whyNotReached>[0], options: { readonly atLeast?: number } = {}) {
    const why = whyNotReached(received, options.atLeast);
    return { pass: why === undefined, message: () => why ?? `expected a goal not to be reached, but all ${received.reached?.length ?? 0} were` };
  },
});

declare module "vitest" {
  interface Matchers<R extends void | Promise<void> = void | Promise<void>, T = unknown> {
    toBeVerified(): R;
    toBeHeld(): R;
    toKillAllMutants(): R;
    toHavePassed(): R;
    toFindNoViolation(): R;
    toReachEveryGoal(options?: { readonly atLeast?: number }): R;
  }
}
