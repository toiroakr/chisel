import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";

// What a rotation of a secret tells the person: after an unknown rotation whose vault write failed, how to recover.
const Rotation = c.behavior("rotation", {
  input: c.object({ rotated: c.enum(["ok", "refused", "unknown"]), vault: c.enum(["written", "failed", "none"]) }),
  result: c.enum(["done", "resync", "show"]),
  ensures: clause => [
    clause.always("unknown rotation with a failed vault write says resync", (input, value) =>
      c.or(c.not(c.and(input.rotated.$eq("unknown"), input.vault.$eq("failed"))), value.$eq("resync"))),
  ],
});
type Facts = { readonly rotated: "ok" | "refused" | "unknown"; readonly vault: "written" | "failed" | "none" };
type Answer = "done" | "resync" | "show";
const answering = (decide: (facts: Facts) => Answer) =>
  c.implement(Rotation, { model: { kind: "callback", id: "rotation", run: (facts: Facts) => ({ result: decide(facts), effects: [] }) } });

const fixed = (facts: Facts): Answer => facts.rotated === "unknown" && facts.vault === "failed" ? "resync" : facts.vault === "failed" ? "show" : "done";
const forgotten = (facts: Facts): Answer => facts.vault === "failed" ? "show" : "done";

describe("verify of a function implementation", () => {
  it("runs the function on every input and verifies one that keeps its clauses", () => {
    expect(c.verify(answering(fixed))).toMatchObject({ status: "verified", decisions: [{ decision: "rotation", status: "verified" }] });
  });

  it("refutes a function that breaks a clause, with the input it broke it on", () => {
    const report = c.verify(answering(forgotten));
    expect(report.status).toBe("refuted");
    expect(report.decisions[0]).toMatchObject({ status: "refuted", counterexample: { rotated: "unknown", vault: "failed" } });
    expect(report.decisions[0]!.reason).toContain("unknown rotation with a failed vault write says resync");
  });

  it("refutes a function that throws, with the input it threw on", () => {
    const report = c.verify(answering(facts => { if (facts.rotated === "refused") throw new Error("no such code"); return fixed(facts); }));
    expect(report.decisions[0]).toMatchObject({ status: "refuted", counterexample: { rotated: "refused" } });
    expect(report.decisions[0]!.reason).toContain("no such code");
  });

  it("refutes a function whose answer the result schema refuses", () => {
    expect(c.verify(answering(() => "gone" as Answer)).decisions[0]).toMatchObject({ status: "refuted" });
  });

  it("leaves a function that answers a promise undetermined, and leaves no rejection unhandled", () => {
    const rejected = c.implement(Rotation, { model: { kind: "callback", id: "rotation", run: async (): Promise<never> => { throw new Error("later"); } } });
    expect(c.verify(rejected).decisions[0]).toMatchObject({ status: "undetermined" });
  });

  it("does not verify where the inputs cannot all be listed, but still refutes on one it finds", () => {
    const Named = c.behavior("named", {
      input: c.object({ name: c.string(), loud: c.boolean() }),
      result: c.enum(["quiet", "loud"]),
      ensures: clause => [clause.always("a loud input is answered loud", (input, value) => c.or(c.not(input.loud.$eq(true)), value.$eq("loud")))],
    });
    const decided = (kept: boolean) => c.implement(Named, { model: { kind: "callback", id: "named", run: (input: { loud: boolean }) => ({ result: input.loud || !kept ? "loud" : "quiet", effects: [] }) } });
    expect(c.verify(decided(true)).decisions[0]).toMatchObject({ status: "undetermined" });
    const broken = c.implement(Named, { model: { kind: "callback", id: "named", run: () => ({ result: "quiet", effects: [] }) } });
    expect(c.verify(broken).decisions[0]).toMatchObject({ status: "refuted" });
  });
  it("leaves a function undetermined where the behavior declares a function dependency it must call", () => {
    const Looked = c.behavior("looked", {
      input: c.object({ id: c.boolean() }),
      result: c.enum(["found", "missing", "gone"]),
      dependencies: { look: c.dependency(c.object({ id: c.boolean() }), c.enum(["found", "missing"])) },
      ensures: clause => [clause.always("any answer", (input, value) => c.or(input.id.$eq(true), value.$ne("gone")))],
    });
    const implementation = c.implement(Looked, { model: { kind: "callback", id: "looked", run: () => ({ result: "found" as const, effects: [] }) } });
    expect(c.verify(implementation).decisions[0]).toMatchObject({ status: "undetermined" });
    expect(c.verify(implementation).decisions[0]!.reason).toContain("look");
  });

  it("hands a function the value dependencies and names them in the counterexample", () => {
    const Rated = c.behavior("rated", {
      input: c.object({ vip: c.boolean() }),
      result: c.enum(["cheap", "full"]),
      dependencies: { season: c.dependency(c.enum(["low", "high"])) },
      ensures: clause => [clause.always("a guest who is not a vip is never answered cheap", (input, value) => c.or(input.vip.$eq(true), value.$ne("cheap")))],
    });
    const implementation = c.implement(Rated, { model: { kind: "callback", id: "rated", run: (_input: { vip: boolean }, deps: { season: "low" | "high" }) => ({ result: deps.season === "high" ? "cheap" as const : "full" as const, effects: [] }) } });
    expect(c.verify(implementation).decisions[0]).toMatchObject({ status: "refuted", counterexample: { deps: { season: "high" } } });
  });
  it("also runs a function on a negative zero, which an integer between 0 and 0 takes", () => {
    const Zero = c.behavior("zero", {
      input: c.object({ n: c.int().min(0).max(0) }),
      result: c.enum(["ok", "bad"]),
      ensures: clause => [clause.always("an integer of 0 is answered ok", (input, value) => c.or(input.n.$ne(0), value.$eq("ok")))],
    });
    const implementation = c.implement(Zero, { model: { kind: "callback", id: "zero", run: (input: { n: number }) => ({ result: Object.is(input.n, -0) ? "bad" as const : "ok" as const, effects: [] }) } });
    expect(c.verify(implementation).decisions[0]).toMatchObject({ status: "refuted" });
  });
});
