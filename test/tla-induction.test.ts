import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an invariant that is not inductive, proved with the default tla backend", () => {
  // From 0 in steps of 2 the state is never 3, but 1 (which satisfies "never three") steps to 3.
  const evens = () => c.machine("evens", { state: c.int().min(0).max(10), command: c.boolean(), initial: [0],
    update: state => ({ state: c.choose(state.$lte(8), state.$plus(2), state) }) });
  const notThree = c.invariant<number>("never three", state => state.$ne(3));

  it("names the invariant that is not inductive instead of failing every obligation on the length of a string", async () => {
    const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree] }));
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => [item.name, item.status])).toStrictEqual([
      ["initial", "undetermined"], ["state contract", "undetermined"], ["emitted commands", "undetermined"], ["never three", "undetermined"]]);
    expect(proof.obligations.map(item => item.reason)).toStrictEqual([
      expect.stringContaining("skipped"), expect.stringContaining("skipped"), expect.stringContaining("skipped"), expect.stringContaining("never three is not inductive")]);
    expect(JSON.stringify(proof)).not.toContain("Invalid string length");
  });

  it("carries a counterexample to induction, a state that keeps the invariant and a command that breaks it", async () => {
    const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree] }));
    if (proof.status !== "undetermined") throw new Error(proof.status);
    expect(proof.induction).toMatchObject({ invariant: "never three", state: 1, next: 3, reached: false });
  });

  it("is proved, with no counterexample, once the invariant is strengthened by one more", async () => {
    const proof = await v.proveMachine(v.specifyMachine(evens(), { invariants: [notThree, c.invariant<number>("never one", state => state.$ne(1))] }));
    expect(proof.status).toBe("proved");
  }, 120_000);

  it("says why the prover gave up where no counterexample to induction exists, instead of the length of a string", async () => {
    const increment = c.machine("increment", { state: c.int().min(0).max(2), command: c.boolean(), initial: [0],
      update: state => ({ state: state.$plus(1) }) });
    const proof = await v.proveMachine(v.specifyMachine(increment, { invariants: [c.invariant<number>("nonnegative", state => state.$gte(0))] }));
    expect(proof.status).toBe("undetermined");
    expect(proof.reason).toMatch(/some obligation is probably not provable/);
    expect(JSON.stringify(proof)).not.toContain("Invalid string length");
  }, 120_000);
});
