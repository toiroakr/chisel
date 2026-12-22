import { describe, expect, it } from "vitest";
import * as full from "../src/index.js";
import * as c from "../src/lean/index.js";
import { checkProtocol, perform, verify } from "../src/index.js";

const day = (n: number) => new Date(Date.UTC(2025, 0, n));
const Input = c.variants("state", {
  listed: c.object({ expiresAt: c.jsDate(), recheckedExpiry: c.jsDate(), now: c.jsDate() }),
  unlisted: c.object({}),
});
const Result = c.variants("verdict", { deleted: c.object({}), kept: c.object({}) });
const Calls = c.variants("type", { recheckExpiry: c.object({}), deleteWorkspace: c.object({}) });

const prune = c.behavior("prune one workspace", {
  input: Input, result: Result, effects: Calls,
  protocol: c.protocol(rule => [
    rule.before("recheckExpiry", "deleteWorkspace"),
    rule.only("deleteWorkspace", read => c.and(c.eq(read.state, "listed"), c.lte(read.recheckedExpiry, read.now))),
    rule.atMostOnce("deleteWorkspace"),
  ]),
});

const recheck = { type: "recheckExpiry" as const }, remove = { type: "deleteWorkspace" as const };
type Plan = "right" | "no recheck" | "recheck ignored" | "delete first";
const model = (plan: Plan) => c.implement(prune, {
  cases: {
    unlisted: c.model("unlisted", () => ({ result: { verdict: "kept" as const }, effects: [] })),
    listed: c.model("listed", read => {
      const decided = plan === "recheck ignored" ? c.lte(read.expiresAt, read.now) : c.lte(read.recheckedExpiry, read.now);
      const calls = plan === "no recheck" ? [remove] : plan === "delete first" ? [remove, recheck] : [recheck, remove];
      return {
        result: c.choose(decided, { verdict: "deleted" as const }, { verdict: "kept" as const }),
        effects: c.choose(decided, calls, plan === "no recheck" ? [] : [recheck]),
      };
    }),
  },
  controls: {},
});

const expired = { state: "listed" as const, expiresAt: day(1), recheckedExpiry: day(1), now: day(5) };
const renewed = { state: "listed" as const, expiresAt: day(1), recheckedExpiry: day(30), now: day(5) };

describe("a protocol declared on a behavior", () => {
  it("is refused when it names a call the behavior does not declare, or puts a call before itself", () => {
    expect(() => c.behavior("x", { input: Input, result: Result, effects: Calls, protocol: c.protocol(rule => [rule.before("recheckExpiry", "formatDisk" as never)]) })).toThrow(/formatDisk, which is not a declared effect/);
    expect(() => c.behavior("x", { input: Input, result: Result, effects: Calls, protocol: c.protocol(rule => [rule.before("recheckExpiry", "recheckExpiry")]) })).toThrow(/before itself/);
  });

  it("names each rule by what it says", () => {
    expect(prune.protocol?.map(rule => rule.name)).toStrictEqual([
      "recheckExpiry before every deleteWorkspace",
      "deleteWorkspace only when and(input.state == \"listed\", input.recheckedExpiry <= input.now)",
      "deleteWorkspace at most once",
    ]);
  });
});

describe("a model run under its protocol", () => {
  it("runs the right plan, and answers the calls in order", () => {
    expect(c.performSync(model("right"), expired).effects).toStrictEqual([recheck, remove]);
    expect(c.performSync(model("right"), renewed).effects).toStrictEqual([recheck]);
  });

  it("refuses a deletion with no recheck before it", () => {
    expect(() => c.performSync(model("no recheck"), expired)).toThrow(/Protocol recheckExpiry before every deleteWorkspace does not hold of the effects deleteWorkspace/);
  });

  it("refuses a deletion made before the recheck", () => {
    expect(() => c.performSync(model("delete first"), expired)).toThrow(/Protocol recheckExpiry before every deleteWorkspace does not hold of the effects deleteWorkspace, recheckExpiry/);
  });

  it("refuses a deletion decided on the value read before the recheck, once the recheck says the expiry moved", () => {
    expect(() => c.performSync(model("recheck ignored"), renewed)).toThrow(/Protocol deleteWorkspace only when/);
  });
});

describe("the method-based runtime under the same protocol", () => {
  it("refuses effects that break it, and answers those that keep it", async () => {
    expect((await perform(model("right") as never, expired as never)).effects).toStrictEqual([recheck, remove]);
    await expect(perform(model("no recheck") as never, expired as never)).rejects.toThrow(/Protocol recheckExpiry before every deleteWorkspace does not hold/);
  });
});

describe("verify of a behavior with a protocol", () => {
  it("proves the right plan over every way", () => {
    expect(verify(model("right")).status).toBe("verified");
  });

  it.each(["no recheck", "delete first"] as const)("refutes the %s plan", plan => {
    const report = verify(model(plan));
    expect(report.status).toBe("refuted");
    expect(report.decisions.find(decision => decision.status === "refuted")?.reason).toMatch(/^Protocol recheckExpiry before every deleteWorkspace does not hold/);
  });

  it("refutes a deletion decided on the first read, naming the input where the recheck says the expiry moved", () => {
    const report = verify(model("recheck ignored"));
    expect(report.status).toBe("refuted");
    const refuted = report.decisions.find(decision => decision.status === "refuted")!;
    expect(refuted.reason).toMatch(/^Protocol deleteWorkspace only when/);
    const found = refuted.counterexample as { expiresAt: Date; recheckedExpiry: Date; now: Date };
    expect(found.expiresAt.getTime()).toBeLessThanOrEqual(found.now.getTime());
    expect(found.recheckedExpiry.getTime()).toBeGreaterThan(found.now.getTime());
  });

  it("is never verified when nothing proves the protocol, even where the answers are fine", () => {
    const opaque = c.implement(prune, {
      cases: {
        unlisted: c.model("unlisted", () => ({ result: { verdict: "kept" as const }, effects: [] })),
        listed: c.model("listed", read => ({ result: { verdict: "kept" as const }, effects: c.map(Calls, Calls, [] as never, () => recheck) as never })),
      },
      controls: {},
    });
    expect(verify(opaque as never).status).not.toBe("verified");
  });
});

describe("code that makes its own calls, checked against the declaration", () => {
  const answers = { recheckExpiry: (input: { recheckedExpiry?: Date }) => input.recheckedExpiry };
  const run = (code: (api: Record<string, (fields?: object) => unknown>, input: any) => unknown) => checkProtocol(prune, code as never, { inputs: [expired, renewed, { state: "unlisted" }], answers: answers as never });

  it("records the call whose name it was made under, whatever the fields claim", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      await api.deleteWorkspace!({ type: "recheckExpiry" });
    });
    expect(report.status).toBe("failed");
    expect(report.failures[0]!.calls).toStrictEqual(["deleteWorkspace"]);
  });

  it("holds an only rule to the input as it was given, not as the code rewrote it", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      await api.recheckExpiry!();
      input.recheckedExpiry = day(1);
      await api.deleteWorkspace!();
    });
    expect(report.failures.map(failure => failure.input)).toStrictEqual([renewed]);
  });

  it("passes the right code", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      const again = (await api.recheckExpiry!()) as Date;
      if (again <= input.now) await api.deleteWorkspace!();
    });
    expect(report).toStrictEqual({ status: "passed", checked: 3, exhaustive: false, failures: [] });
  });

  it("fails code that deletes without a recheck", async () => {
    const report = await run(async (api, input) => { if (input.state === "listed" && input.expiresAt <= input.now) await api.deleteWorkspace!(); });
    expect(report.status).toBe("failed");
    expect(report.failures.map(failure => [failure.calls, failure.reason])).toStrictEqual([
      [["deleteWorkspace"], "Protocol recheckExpiry before every deleteWorkspace does not hold"],
      [["deleteWorkspace"], "Protocol recheckExpiry before every deleteWorkspace does not hold"],
    ]);
  });

  it("fails code that rechecks and then ignores what the recheck answered", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      await api.recheckExpiry!();
      if (input.expiresAt <= input.now) await api.deleteWorkspace!();
    });
    expect(report.failures.map(failure => [(failure.input as { recheckedExpiry: Date }).recheckedExpiry.getUTCDate(), failure.calls, failure.reason.startsWith("Protocol deleteWorkspace only when")])).toStrictEqual([[30, ["recheckExpiry", "deleteWorkspace"], true]]);
  });

  it("fails code that deletes and then rechecks", async () => {
    const report = await run(async (api, input) => { if (input.state === "listed" && input.expiresAt <= input.now) { await api.deleteWorkspace!(); await api.recheckExpiry!(); } });
    expect(report.failures.map(failure => failure.calls)).toStrictEqual([["deleteWorkspace", "recheckExpiry"], ["deleteWorkspace", "recheckExpiry"]]);
  });

  it("fails code that makes a call the behavior does not declare, even when the code swallows the refusal", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      try { await api.dropDatabase!(); } catch { /* the code hides it */ }
    });
    expect(report.status).toBe("failed");
    expect(report.failures[0]!.reason).toMatch(/dropDatabase is not a call prune one workspace declares/);
  });

  it("fails code that deletes twice", async () => {
    const report = await run(async (api, input) => {
      if (input.state !== "listed") return;
      if (((await api.recheckExpiry!()) as Date) <= input.now) { await api.deleteWorkspace!(); await api.deleteWorkspace!(); }
    });
    expect(report.failures.map(failure => failure.reason)).toStrictEqual(["Protocol deleteWorkspace at most once does not hold"]);
  });

  it("runs the inputs the schema and the protocol give when none are written, and says whether they were all", async () => {
    const report = await checkProtocol(prune, (async () => {}) as never, { answers: answers as never });
    expect(report.status).toBe("passed");
    expect(report.exhaustive).toBe(false);
    expect(report.checked).toBeGreaterThan(1);
  });
});


describe("a root protocol on a full behavior", () => {
  const definition = full.behavior("delete", {
    input: full.object({ expired: full.boolean() }),
    result: full.boolean(),
    effects: full.variants("type", { check: full.object({}), remove: full.object({}) }),
    protocol: c.protocol(rule => [
      rule.before("check", "remove"),
      rule.only("remove", input => c.eq(input.expired, true)),
    ]),
  });

  it("enforces both the order and the condition on every input", async () => {
    const bad = await checkProtocol(definition, api => api.remove());
    expect(bad.status).toBe("failed");
    expect(bad.failures).toHaveLength(2);
    expect(bad.failures[0]!.reason).toMatch(/check before every remove/);
    const second = await checkProtocol(definition, api => { api.check(); api.remove(); });
    expect(second.failures.map(item => item.input)).toStrictEqual([{ expired: false }]);
    const good = await checkProtocol(definition, (api, input) => {
      api.check();
      if (input.expired) api.remove();
    }, { coverage: true });
    expect(good.status).toBe("passed");
    expect(good.coverage?.map(row => row.triggered)).toStrictEqual([1, 1]);
    const idle = await checkProtocol(definition, () => {}, { coverage: true });
    expect(idle.coverage?.map(row => row.triggered)).toStrictEqual([0, 0]);
  });

  it("does not certify a missing protocol", async () => {
    const empty = full.behavior("empty", { input: full.object({}), result: full.boolean() });
    await expect(checkProtocol(empty, () => {})).rejects.toThrow(/no protocol rules/);
  });
});

it("uses the protocol evaluator for both signs of zero", async () => {
  const b = full.behavior("zero", {
    input: full.object({ n: full.int().min(0).max(0) }), result: full.boolean(),
    effects: full.variants("type", { remove: full.object({}) }),
    protocol: c.protocol(p => [p.only("remove", i => c.eq(i.n, 0))]),
  });
  const implementation = full.implement(b, {
    model: () => ({ result: true, effects: [{ type: "remove" as const }] }),
    controls: {},
  });
  expect(() => full.performSync(implementation, { n: -0 })).toThrow(/Protocol/);
  const report = await checkProtocol(b, api => api.remove());
  expect(report.failures.map(item => item.input)).toStrictEqual([{ n: -0 }]);
  expect(verify(implementation).status).toBe("refuted");
  expect(verify(implementation, { candidates: 1 }).status).not.toBe("verified");
});

it("does not skip a call guarded by root equality at negative zero", () => {
  const b = c.behavior("zero", {
    input: c.object({ n: c.pipe(c.int(), c.min(0), c.max(0)) }), result: c.boolean(),
    effects: c.variants("type", { remove: c.object({}) }),
    protocol: c.protocol(p => [p.only("remove", i => c.eq(i.n, 0))]),
  });
  const implementation = c.implement(b, {
    model: i => ({ result: true, effects: c.choose(c.eq(i.n, 0), [], [{ type: "remove" as const }]) }),
  });
  expect(() => c.performSync(implementation, { n: -0 })).toThrow(/Protocol/);
  expect(verify(implementation).status).toBe("refuted");
  expect(verify(implementation, { candidates: 1 }).status).toBe("undetermined");
});
