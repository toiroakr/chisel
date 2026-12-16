import { expect } from "vitest";
import { verify } from "./proof.js";
import type { AnyImplementation } from "./behavior.js";
import type { ProofReport } from "./proof.js";
import type { MachineReport } from "./machine-check.js";
import { survivingMutants, whyMachineBroken, whyMutantsSurvived, whyNotVerified } from "./matchers.js";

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
});

declare module "vitest" {
  interface Matchers<R extends void | Promise<void> = void | Promise<void>, T = unknown> {
    toBeVerified(): R;
    toBeHeld(): R;
    toKillAllMutants(): R;
  }
}
export { survivingMutants };
