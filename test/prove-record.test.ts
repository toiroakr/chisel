import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

describe("an inductive proof of a transition that pairs the entries of a record by key", () => {
  const Item = c.object({ n: c.int().min(0).max(2) });
  const State = c.object({ items: c.record(Item) });
  const Command = c.object({ items: c.record(Item) });
  const neverLowers = c.transition<c.Infer<typeof Item>>("never lowers", { each: "items" }, (before, after) => after.n.$gte(before.n));
  const refused = (proof: v.InductiveProof) => {
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.map(item => item.name)).toStrictEqual(["initial", "state contract", "emitted commands", "never lowers"]);
    for (const item of proof.obligations) {
      expect(item.status).toBe("undetermined");
      expect(item.reason).toEqual(expect.any(String));
      expect(item.reason).not.toBe("");
    }
  };
  const prove = (name: string, update: never) =>
    v.proveMachine(v.specifyMachine(c.machine(name, { state: State, command: Command, initial: [{ items: { a: { n: 1 } } }], update }), { transitions: [neverLowers] }));

  it("proves a step that leaves the record as it is", async () => {
    expect(await prove("record kept", ((state: { items: unknown }) => ({ state: { items: state.items } })) as never)).toMatchObject({ status: "proved" });
  }, 60_000);

  it("proves a step that writes a record whose entry never goes below the one before", async () => {
    expect(await prove("record raised", (() => ({ state: { items: { a: { n: 2 } } } })) as never)).toMatchObject({ status: "proved" });
  }, 60_000);

  it("does not claim a proof of a step that writes an entry below the one before", async () => {
    const proof = await prove("record lowered", (() => ({ state: { items: { a: { n: 0 } } } })) as never);
    refused(proof);
  }, 180_000);

  it("does not claim a proof of a step that copies a record the command may fill with lower entries", async () => {
    const proof = await prove("record copied", ((_state: unknown, command: { items: unknown }) => ({ state: { items: command.items } })) as never);
    refused(proof);
  }, 180_000);

  it("proves a step from and to a record with no entry: no key is paired", async () => {
    const empty = (update: never, initial: readonly unknown[]) =>
      v.proveMachine(v.specifyMachine(c.machine("record empty", { state: State, command: Command, initial: initial as never, update }), { transitions: [neverLowers] }));
    expect(await empty(((state: { items: unknown }) => ({ state: { items: state.items } })) as never, [{ items: {} }])).toMatchObject({ status: "proved" });
    expect(await empty((() => ({ state: { items: {} } })) as never, [{ items: { a: { n: 2 } } }])).toMatchObject({ status: "proved" });
  }, 120_000);

  it("refuses to pair the entries of a record by a field: refusedBy pairs them by that field, and TLA+ would pair by key", async () => {
    const byField = c.transition<c.Infer<typeof Item>>("by field", { each: "items", by: "n" }, (before, after) => after.n.$gte(before.n));
    const declaration = c.machine("record by field", { state: State, command: Command, initial: [{ items: { a: { n: 1 } } }], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(declaration, { transitions: [byField] }))).toMatchObject({
      status: "undetermined", reason: "TLA+ translation pairs the entries of a record by their key: write each without by, or pair an array" });
  }, 60_000);

  it("leaves a record out of the finite translation: TLC cannot enumerate its keys", async () => {
    const declaration = c.machine("record finite", { state: State, command: Command, initial: [{ items: { a: { n: 1 } } }], update: state => ({ state }) });
    expect(await v.checkMachineTla(v.specifyMachine(declaration, { transitions: [neverLowers] }))).toMatchObject({
      status: "undetermined", reason: "TLA+ translation requires finite, exhaustively enumerated state and command schemas" });
  }, 60_000);
});

describe("an inductive proof of a record of records", () => {
  it("binds a key for each level", async () => {
    const Inner = c.record(c.int().min(0).max(2));
    const State = c.object({ groups: c.record(Inner) });
    const declaration = c.machine("nested", { state: State, command: c.enum(["go"] as const), initial: [{ groups: { a: { x: 1 } } }], update: state => ({ state }) });
    expect(await v.proveMachine(v.specifyMachine(declaration))).toMatchObject({ status: "proved" });
  }, 60_000);
});
