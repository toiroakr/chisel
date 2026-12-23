// Integration fixture, not the Tailor API: conditional deletion is a required port.
import * as c from "../../src/index.js";
import { protocol } from "../../src/lean/index.js";
import { decideExpiry } from "./decision.js";
import { decodeLabel } from "./expiry.js";
import { withReadDeadline } from "./read-deadline.js";

const Candidate = c.object({
  requestedId: c.string(), observedId: c.string(), revision: c.string(),
  dryRun: c.boolean(), confirmed: c.boolean(), requestKey: c.string(),
});
const Permit = c.object({ id: c.string(), revision: c.string(), requestKey: c.string() });
const gate = c.behavior("gate-pruning", {
  input: c.variants("verdict", { candidate: Candidate }),
  result: c.variants("verdict", { permitted: Permit, blocked: c.object({}) }),
  ensures: e => [
    e.always("permission iff confirmed matching target outside dry run", (input, result) =>
      c.iff(result.verdict.$eq("permitted"), c.and(input.requestedId.$eq(input.observedId), input.confirmed.$eq(true), input.dryRun.$eq(false)))),
    e.when("permission preserves target, revision, and request key", ["permitted"], (input, result) =>
      c.and(result.id.$eq(input.requestedId), result.revision.$eq(input.revision), result.requestKey.$eq(input.requestKey))),
  ],
});
export const gateImplementation = c.implement(gate, {
  cases: {
    candidate: c.model("permission", input => ({
      result: c.choose(c.and(input.requestedId.$eq(input.observedId), input.confirmed.$eq(true), input.dryRun.$eq(false)),
        { verdict: "permitted" as const, id: input.requestedId, revision: input.revision, requestKey: input.requestKey },
        { verdict: "blocked" as const }),
    })),
  },
});
const plan = c.behavior("plan-conditional-delete", {
  input: c.variants("verdict", { permitted: Permit }),
  result: c.variants("verdict", { planned: Permit }),
  effects: c.variants("type", { conditionalDelete: Permit }),
  protocol: protocol(p => [p.atMostOnce("conditionalDelete")]),
  ensures: e => [
    e.always("planned identity and revision preserved", (input, output) =>
      c.and(input.id.$eq(output.id), input.revision.$eq(output.revision), input.requestKey.$eq(output.requestKey))),
  ],
});
export const planImplementation = c.implement(plan, {
  cases: {
    permitted: c.model("one-conditional-intent", input => ({
      result: { verdict: "planned", id: input.id, revision: input.revision, requestKey: input.requestKey },
      effects: [{ type: "conditionalDelete", id: input.id, revision: input.revision, requestKey: input.requestKey }],
    })),
  },
  controls: { conditionalDelete: { execution: "outbox", idempotency: "required", compensation: "none" } },
});
export const [, deletionPlan] = c.compose("authorized-conditional-delete", [gateImplementation, planImplementation]);

export type Request = { id: string; dryRun: boolean; confirmed: boolean; requestKey: string };
export type Snapshot = { id: string; revision: string; label?: string };
type ConditionalDelete = c.Infer<typeof Permit>;
export type DeleteOutcome = "deleted" | "conflict" | "duplicate";
export interface WorkspacePort {
  // Persistent operation lookup must bind the key to the original target.
  // A completed operation remains discoverable after the workspace disappears.
  operationStatus(operation: { id: string; requestKey: string }): Promise<"unseen" | "completed" | "conflict">;
  read(id: string): Promise<Snapshot>;
  // Must atomically compare the revision, delete only this ID, and deduplicate
  // the request key across retries. A separate read then unconditional delete
  // does NOT fulfill this interface.
  deleteIfRevision(intent: ConditionalDelete): Promise<DeleteOutcome>;
}

export async function pruneOne(port: WorkspacePort, request: Request, now: Date): Promise<DeleteOutcome | "kept" | "blocked"> {
  request = { ...request };
  now = new Date(now.getTime());
  async function read(): Promise<Snapshot | undefined> {
    try { return { ...await withReadDeadline(() => port.read(request.id), "workspace read") }; }
    catch { return undefined; }
  }
  const canonical = (value: string) => value.length > 0 && value.isWellFormed() && value === value.normalize("NFC");
  if (request.dryRun || !request.confirmed || !canonical(request.id) || !canonical(request.requestKey)) return "blocked";
  const operation = { id: request.id, requestKey: request.requestKey };
  const previous = await withReadDeadline(() => port.operationStatus(operation), "operation lookup");
  if (previous === "completed") return "duplicate";
  if (previous === "conflict") return "conflict";
  const first = await read();
  if (!first || first.id !== request.id || !canonical(first.revision) || decideExpiry({ expiry: decodeLabel(first.label) }, now).verdict !== "candidate") return "kept";
  const fresh = await read();
  if (!fresh || fresh.id !== request.id || fresh.revision !== first.revision ||
      decideExpiry({ expiry: decodeLabel(fresh.label) }, now).verdict !== "candidate") return "kept";
  const execution = c.performSync(deletionPlan, {
    verdict: "candidate",
    requestedId: request.id, observedId: fresh.id, revision: fresh.revision,
    dryRun: request.dryRun, confirmed: request.confirmed, requestKey: request.requestKey,
  });
  if (execution.result.verdict === "blocked") {
    if (execution.effects.length !== 0) throw new Error("Blocked plan emitted effects");
    return "blocked";
  }
  const [intent] = execution.effects;
  if (execution.effects.length !== 1 || !intent ||
      intent.id !== request.id || intent.revision !== fresh.revision || intent.requestKey !== request.requestKey ||
      intent.id !== execution.result.id || intent.revision !== execution.result.revision ||
      intent.requestKey !== execution.result.requestKey) throw new Error("Invalid conditional-delete intent");
  const { id, revision, requestKey } = intent;
  // A rejected destructive operation can be ambiguous. Propagate, do not
  // classify it as a harmless keep or automatically issue another delete.
  return port.deleteIfRevision({ id, revision, requestKey });
}
