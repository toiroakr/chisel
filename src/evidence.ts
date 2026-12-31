import { SpecificationError } from "./errors.js";
import type { AnyImplementation } from "./behavior.js";
import type { ProtocolReport } from "./conformance.js";
import type { Symmetry } from "./machine-symmetry.js";
import type { MachineReport } from "./machine-check.js";
import type { SimulationReport } from "./simulate.js";
import type { MachineReplayReport } from "./replay.js";
import type { LeanProofResult, PropertyResult } from "./lean-prove.js";

export type VerificationSource =
  | { readonly kind: "machine"; readonly report: MachineReport<unknown, unknown>; readonly symmetry?: readonly Symmetry[] }
  | { readonly kind: "simulation"; readonly report: SimulationReport<unknown, unknown> }
  | { readonly kind: "replay"; readonly report: MachineReplayReport<unknown, unknown> }
  | { readonly kind: "protocol"; readonly report: ProtocolReport }
  | { readonly kind: "lean"; readonly report: LeanProofResult | PropertyResult }
  | { readonly kind: "external"; readonly implementation: AnyImplementation }
  | { readonly kind: "assumption"; readonly reason: string };

export interface TrustEntry {
  readonly subject: string;
  readonly kind: string;
  readonly reason: string;
}

export interface EvidenceReport {
  readonly kind: "verification-evidence";
  readonly checks: readonly {
    readonly subject: string;
    readonly kind: VerificationSource["kind"];
    readonly status: string;
    readonly scope: string;
  }[];
  readonly assumptions: readonly TrustEntry[];
}

const nonempty = (value: unknown): value is string => typeof value === "string" && value.trim().length > 0;

// Keep each result in its own terms. A replay can fail even when a Lean proof succeeds.
export function verificationEvidence(sources: Readonly<Record<string, VerificationSource>>): EvidenceReport {
  const assumptions: TrustEntry[] = [];
  const checks: EvidenceReport["checks"][number][] = [];
  if (!Object.keys(sources).length) throw new SpecificationError("Provide at least one verification source");
  for (const [subject, source] of Object.entries(sources)) {
    if (!nonempty(subject)) throw new SpecificationError("Each verification source needs a name");
    const trust = (kind: string, reason: string) => {
      if (!nonempty(reason)) throw new SpecificationError(subject + " needs a reason");
      assumptions.push({ subject, kind, reason });
    };
    const record = (status: string, scope: string) => checks.push({ subject, kind: source.kind, status, scope });
    switch (source.kind) {
      case "external": {
        const { external, behavior } = source.implementation;
        if (!external) throw new SpecificationError(subject + " requires an external implementation");
        trust("external " + behavior.name, external.reason);
        record("assumed", behavior.name);
        break;
      }
      case "assumption":
        trust("assumption", source.reason);
        record("assumed", source.reason);
        break;
      case "machine": {
        const r = source.report;
        if (r.symmetry) {
          if (!source.symmetry?.length) throw new SpecificationError(subject + " needs the symmetry declaration");
          trust("symmetry", JSON.stringify(source.symmetry) + " assumed to preserve behavior");
        }
        if (r.fingerprint) trust("fingerprint", r.fingerprint.bits + "-bit state hashes are assumed collision free");
        for (const a of r.assumes ?? []) {
          if (a.status !== "held") trust("refinement " + a.name, a.detailed + " refines " + a.coarse + " (" + a.status + ")");
        }
        for (const m of r.mutants ?? []) if (m.accepted !== undefined) trust("accepted gap " + m.description, m.accepted);
        const scope = [r.states + " states", r.transitions + " transitions"];
        if (r.faults === false) scope.push("effect failures and process deaths excluded");
        if (r.leftOut !== undefined) scope.push(r.leftOut + " steps left out");
        if (r.beyondBounds !== undefined) scope.push("declared bounds only, " + r.beyondBounds + " steps led out of them");
        if (r.sample) scope.push("sample of " + r.sample.starts + " starts with seed " + r.sample.seed);
        if (r.mutants) scope.push(r.mutants.filter(m => m.status === "gap" && !m.accepted).length + " open gaps",
          r.mutants.filter(m => m.status === "undetermined").length + " undetermined", (r.mutantsOmitted ?? 0) + " omitted");
        for (const goal of r.reached ?? []) scope.push(goal.name + " " + goal.status);
        if (r.reason) scope.push(r.reason);
        record(r.status, scope.join(", "));
        break;
      }
      case "simulation": {
        const r = source.report;
        record(r.status, r.runs + " sampled runs, seed " + r.seed + ", " + r.reason);
        break;
      }
      case "replay": {
        const r = source.report;
        record(r.status, r.replayed + (r.resetTo === "state" ? " individual commands from modeled states (preceding command sequences not replayed), calibration " : " sequences, calibration ") + (r.calibration?.status ?? "not run") +
          (r.leftOut === undefined ? "" : ", " + r.leftOut + " steps left out") +
          (r.beyondBounds === undefined ? "" : ", declared bounds only, " + r.beyondBounds + " steps led out of them"));
        break;
      }
      case "protocol": {
        const r = source.report;
        record(r.status, r.checked + (r.exhaustive ? " inputs, exhaustive" : " selected inputs"));
        break;
      }
      case "lean": {
        const r = source.report;
        if (r.status === "proved") {
          for (const axiom of r.axioms) trust("Lean axiom", axiom);
          if (r.assumptions.length !== (r.hypotheses?.length ?? 0)) throw new SpecificationError(subject + " needs Lean hypothesis statements");
          r.assumptions.forEach((label, index) => trust("Lean hypothesis", label + " (" + r.hypotheses![index] + ")"));
          trust("signed zero", r.signedZero);
          record(r.status, r.scope);
        } else record(r.status, r.status === "undetermined" ? r.reason : "counterexample in Chisel");
        break;
      }
      default: throw new SpecificationError("Unknown verification source for " + subject);
    }
  }
  return { kind: "verification-evidence", checks, assumptions };
}

export function compareTrust(current: EvidenceReport, baseline: unknown) {
  if (typeof baseline !== "object" || !baseline || !("kind" in baseline) || baseline.kind !== "verification-evidence" ||
      !("assumptions" in baseline) || !Array.isArray(baseline.assumptions) || !baseline.assumptions.every(
        a => a && nonempty(a.subject) && nonempty(a.kind) && nonempty(a.reason))) {
    throw new SpecificationError("Expected a verification evidence baseline with named assumptions and reasons");
  }
  const key = (entry: TrustEntry) => JSON.stringify([entry.subject, entry.kind, entry.reason]);
  const difference = (a: readonly TrustEntry[], b: readonly TrustEntry[]) => {
    const counts = new Map<string, number>();
    for (const id of b.map(key)) counts.set(id, (counts.get(id) ?? 0) + 1);
    return a.filter(item => {
      const id = key(item), count = counts.get(id) ?? 0;
      if (!count) return true;
      counts.set(id, count - 1);
      return false;
    });
  };
  return {
    added: difference(current.assumptions, baseline.assumptions),
    removed: difference(baseline.assumptions, current.assumptions),
  };
}
