import { expect, it, vi } from "vitest";
import * as c from "../src/index.js";
import { deletionPlan, gateImplementation, planImplementation, pruneOne, type Request, type Snapshot, type WorkspacePort } from "../examples/expiry-pruning/deletion.js";

const request: Request = { id: "workspace-1", dryRun: false, confirmed: true, requestKey: "operation-1" };
const now = new Date(2000);
const expired: Snapshot = { id: request.id, revision: "r1", label: "s-1" };
const candidate = { verdict: "candidate" as const, requestedId: request.id, observedId: request.id, revision: "r1", requestKey: request.requestKey, dryRun: false, confirmed: true };
const mockPort = (...snapshots: Snapshot[]): WorkspacePort => ({
  read: vi.fn(async (id: string) => {
    expect(id).toBe(request.id);
    const value = snapshots.shift();
    if (!value) throw Error("read failed");
    return value;
  }),
  operationStatus: vi.fn(async () => "unseen" as const),
  deleteIfRevision: vi.fn(async () => "deleted" as const),
});

it("verifies the two stages and the exact boundary of the composition", () => {
  const report = c.verify(deletionPlan);
  expect(report.status).toBe("verified");
  expect(report.decisions).toHaveLength(3);
  expect(report.decisions.every(decision => decision.status === "verified")).toBe(true);
  expect(c.performSync(deletionPlan, candidate)).toMatchObject({
    result: { verdict: "planned", id: request.id, revision: "r1", requestKey: request.requestKey },
    effects: [{ type: "conditionalDelete", id: request.id, revision: "r1", requestKey: request.requestKey }],
  });
  for (const input of [{ ...candidate, observedId: "other" }, { ...candidate, dryRun: true }, { ...candidate, confirmed: false }]) {
    expect(c.performSync(deletionPlan, input)).toMatchObject({ result: { verdict: "blocked" }, effects: [] });
  }
});

it("refutes permission mutations and duplicate intentions", () => {
  for (const omitted of ["target", "confirm", "dryRun"] as const) {
    const mutant = c.implement(gateImplementation.behavior, {
      cases: {
        candidate: c.model("omit-check", input => ({
          result: c.choose(c.and(
            ...(omitted === "target" ? [] : [input.requestedId.$eq(input.observedId)]),
            ...(omitted === "confirm" ? [] : [input.confirmed.$eq(true)]),
            ...(omitted === "dryRun" ? [] : [input.dryRun.$eq(false)]),
          ), { verdict: "permitted" as const, id: input.requestedId, revision: input.revision, requestKey: input.requestKey },
          { verdict: "blocked" as const }),
        })),
      },
    });
    expect(c.verify(mutant).status).toBe("refuted");
  }
  const duplicate = c.implement(planImplementation.behavior, {
    cases: {
      permitted: c.model("duplicate", input => ({
        result: { verdict: "planned", id: input.id, revision: input.revision, requestKey: input.requestKey },
        effects: [
          { type: "conditionalDelete", id: input.id, revision: input.revision, requestKey: input.requestKey },
          { type: "conditionalDelete", id: input.id, revision: input.revision, requestKey: input.requestKey },
        ],
      })),
    },
    controls: planImplementation.controls,
  });
  expect(c.verify(duplicate).status).toBe("refuted");
});

it("blocks reads that fail or do not confirm the same expired workspace", async () => {
  const variants = [
    [], [expired], [{ ...expired, id: "other" }], [{ ...expired, label: "" }], [{ ...expired, label: "bad" }],
    [expired, { ...expired, id: "other" }], [expired, { ...expired, label: "s-3", revision: "r2" }],
    [expired, { ...expired, revision: "r2" }], [expired, { ...expired, label: "s-3" }],
  ];
  for (const snapshots of variants) {
    const port = mockPort(...snapshots);
    expect(await pruneOne(port, request, now)).toBe("kept");
    expect(port.read).toHaveBeenCalledWith(request.id);
    expect(vi.mocked(port.read).mock.calls.every(([id]) => id === request.id)).toBe(true);
    expect(port.deleteIfRevision).not.toHaveBeenCalled();
  }
  for (const requestVariant of [{ ...request, dryRun: true }, { ...request, confirmed: false }, { ...request, id: "e\u0301" }, { ...request, requestKey: "e\u0301" }]) {
    const port = mockPort(expired, expired);
    expect(await pruneOne(port, requestVariant, now)).toBe("blocked");
    expect(port.operationStatus).not.toHaveBeenCalled();
    expect(port.read).not.toHaveBeenCalled();
    expect(port.deleteIfRevision).not.toHaveBeenCalled();
  }
});

it("sends only a target/revision/key-bound intention and propagates ambiguous delete errors", async () => {
  const port = mockPort(expired, expired);
  expect(await pruneOne(port, request, now)).toBe("deleted");
  expect(port.read).toHaveBeenCalledTimes(2);
  expect(port.read).toHaveBeenNthCalledWith(1, request.id);
  expect(port.read).toHaveBeenNthCalledWith(2, request.id);
  expect(port.deleteIfRevision).toHaveBeenCalledExactlyOnceWith({ id: request.id, revision: expired.revision, requestKey: request.requestKey });
  const unavailable = mockPort(expired, expired);
  unavailable.deleteIfRevision = vi.fn(async () => { throw new Error("connection lost"); });
  await expect(pruneOne(unavailable, request, now)).rejects.toThrow("connection lost");
  expect(unavailable.deleteIfRevision).toHaveBeenCalledTimes(1);
});

it("uses the conditional port's atomic revision comparison and cross-request deduplication", async () => {
  // In-memory integration port: no claim about the actual downstream service.
  let current: Snapshot | undefined = expired;
  let deleted = 0;
  const seen = new Map<string, string>();
  const port: WorkspacePort = {
    async operationStatus({ id, requestKey }) {
      const target = seen.get(requestKey);
      return target === undefined ? "unseen" : target === id ? "completed" : "conflict";
    },
    async read(id) { expect(id).toBe(request.id); if (!current) throw Error("missing"); return { ...current }; },
    async deleteIfRevision(intent) {
      if (seen.has(intent.requestKey)) return seen.get(intent.requestKey) === intent.id ? "duplicate" : "conflict";
      if (!current || current.id !== intent.id || current.revision !== intent.revision) return "conflict";
      seen.set(intent.requestKey, intent.id);
      current = undefined;
      deleted++;
      return "deleted";
    },
  };
  const baseDelete = port.deleteIfRevision;
  port.deleteIfRevision = async intent => {
    current = { ...expired, revision: "renewed", label: "s-3" }; // race after final read
    return baseDelete(intent);
  };
  expect(await pruneOne(port, request, now)).toBe("conflict");
  expect(deleted).toBe(0);
  current = expired;
  port.deleteIfRevision = baseDelete;
  const results = await Promise.all([pruneOne(port, request, now), pruneOne(port, request, now)]);
  expect(results.toSorted()).toEqual(["deleted", "duplicate"]);
  expect(deleted).toBe(1);
  expect(await pruneOne(port, request, now)).toBe("duplicate");
  expect(await pruneOne(port, { ...request, id: "other" }, now)).toBe("conflict");
  expect(deleted).toBe(1);
});

it("fails closed before workspace reads when operation lookup fails", async () => {
  const port = mockPort(expired, expired);
  port.operationStatus = vi.fn(async () => { throw new Error("operation ledger unavailable"); });
  await expect(pruneOne(port, request, now)).rejects.toThrow("operation ledger unavailable");
  expect(port.read).not.toHaveBeenCalled();
  expect(port.deleteIfRevision).not.toHaveBeenCalled();
});

it("bounds stalled read-only lookups and never acts on a late read", async () => {
  vi.useFakeTimers();
  try {
    for (const secondRead of [false, true]) {
      const port = mockPort(expired, expired);
      let deliver!: (snapshot: Snapshot) => void;
      const pending = new Promise<Snapshot>(resolve => { deliver = resolve; });
      const read = vi.fn<WorkspacePort["read"]>(() => pending);
      if (secondRead) read.mockResolvedValueOnce(expired);
      port.read = read;
      const result = pruneOne(port, request, now);
      await vi.advanceTimersByTimeAsync(0);
      expect(read).toHaveBeenCalledTimes(secondRead ? 2 : 1);
      await vi.advanceTimersByTimeAsync(5_000);
      expect(await result).toBe("kept");
      deliver(expired);
      await vi.advanceTimersByTimeAsync(0);
      expect(port.deleteIfRevision).not.toHaveBeenCalled();
      expect(vi.getTimerCount()).toBe(0);
    }
    const unavailable = mockPort(expired, expired);
    unavailable.operationStatus = vi.fn(() => new Promise<"unseen">(() => {}));
    const lookup = expect(pruneOne(unavailable, request, now)).rejects.toThrow("operation lookup timed out");
    await vi.advanceTimersByTimeAsync(5_000);
    await lookup;
    expect(unavailable.read).not.toHaveBeenCalled();
    expect(unavailable.deleteIfRevision).not.toHaveBeenCalled();
    expect(vi.getTimerCount()).toBe(0);
  } finally {
    vi.useRealTimers();
  }
});
