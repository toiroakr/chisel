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
});
