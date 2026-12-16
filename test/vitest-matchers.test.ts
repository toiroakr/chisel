import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { survivingMutants, whyMachineBroken, whyNotVerified } from "../src/matchers.js";
import { verify } from "../src/proof.js";
import "../src/vitest.js";

const Facts = c.object({ owner: c.enum(["workspace", "application"]), labelled: c.boolean() });
const Outcome = c.variants("outcome", { own: c.object({}), unmanaged: c.object({}) });
const B = c.behavior("ownership", {
  input: c.variants("question", { desired: Facts }),
  result: Outcome,
  effects: c.variants("type", { none: c.object({}) }),
  ensures: clause => [clause.always("an unlabelled resource is never owned", (input, answer) => c.implies(input.labelled.$eq(false), answer.outcome.$eq("own").$not()) as c.Rule)],
});
const implement = (rule: (i: c.TermOf<{ owner: string; labelled: boolean }>) => c.Rule) => c.implement(B, {
  cases: { desired: c.model("desired", i => ({ result: c.choose(rule(i as never), { outcome: "own" as const }, { outcome: "unmanaged" as const }), effects: [] })) },
  controls: {},
});
const sound = implement(i => i.labelled.$eq(true));
const unsound = implement(i => i.owner.$eq("workspace"));

describe("toBeVerified", () => {
  it("passes for a model that is verified, given the implementation or its report", () => {
    expect(sound).toBeVerified();
    expect(verify(sound)).toBeVerified();
  });
  it("names the decision, the reason and the counterexample one field per line when a clause is refuted", () => {
    const message = whyNotVerified(verify(unsound));
    expect(message).toContain("desired");
    expect(message).toContain("an unlabelled resource is never owned");
    expect(message).toMatch(/owner: "workspace"/);
    expect(message).toMatch(/labelled: false/);
    expect(message?.split("\n").some(line => line.trim() === "labelled: false")).toBe(true);
  });
  it("fails the matcher with that message", () => {
    expect(() => expect(unsound).toBeVerified()).toThrow(/an unlabelled resource is never owned[\s\S]*labelled: false/);
  });
  it("is silent for a verified report", () => {
    expect(whyNotVerified(verify(sound))).toBeUndefined();
  });
});

type Order = { placed: boolean; amount: number };
const Command = c.variants("type", { place: c.object({ amount: c.int().min(0).max(2) }) });
const OrderState = c.object({ placed: c.boolean(), amount: c.int().min(0).max(2) });
const order = (invariants: readonly c.Invariant[]) => v.specifyMachine(
  c.machine("order", { state: OrderState, command: Command, initial: [{ placed: false, amount: 0 }],
    update: (state, command) => c.matchValue(Command, command, {
      place: placing => ({ state: c.mutationSite("guard", c.choose(placing.amount.$gt(0), { placed: true as const, amount: placing.amount }, state)) }),
    }) as never }),
  { invariants });
const needsGuard = v.invariant<Order>("a placed order has an amount", state => state.placed.$eq(false).$or(state.amount.$gt(0)));
const nothingElse = v.invariant<Order>("amount is not negative", state => state.amount.$gte(0));
const records = { "records every order": { guard: { placed: true as const, amount: 0 } } };

describe("toBeHeld and toKillAllMutants", () => {
  it("pass for a report that held and killed its mutants", () => {
    const report = v.checkMachine(order([needsGuard]), { mutants: records });
    expect(report).toBeHeld();
    expect(report).toKillAllMutants();
  });
  it("print the counterexample of a machine that broke, command by command", () => {
    const broken = v.checkMachine(order([v.invariant<Order>("never placed", state => state.placed.$eq(false))]), {});
    const message = whyMachineBroken(broken);
    expect(message).toContain("never placed");
    expect(message).toMatch(/place/);
    expect(() => expect(broken).toBeHeld()).toThrow("never placed");
  });
  it("list the mutants that survived, with the commands that show the difference", () => {
    const report = v.checkMachine(order([nothingElse]), { mutants: records });
    expect(survivingMutants(report)).toStrictEqual(["records every order"]);
    expect(() => expect(report).toKillAllMutants()).toThrow(/records every order[\s\S]*amount/);
  });
  it("leave out a gap the caller accepted", () => {
    const report = v.checkMachine(order([nothingElse]), { mutants: records, accepted: { "records every order": "known" } });
    expect(survivingMutants(report)).toStrictEqual([]);
    expect(report).toKillAllMutants();
  });
});
