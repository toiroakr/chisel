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

describe("how a counterexample is written", () => {
  const refuted = (counterexample: unknown) => whyNotVerified({ status: "refuted", decisions: [{ decision: "d", status: "refuted", reason: "r", counterexample }] }) ?? "";
  it("writes Temporal values, Maps, Sets, bigints and the numbers JSON cannot write", () => {
    const text = refuted({ day: Temporal.PlainDate.from("2026-01-02"), at: Temporal.Instant.from("2026-01-02T00:00:00Z"), big: 10n, inf: Infinity, nan: NaN, zero: -0, map: new Map([["k", 1]]), set: new Set([1]) });
    expect(text).toContain("day: 2026-01-02");
    expect(text).toContain("at: 2026-01-02T00:00:00Z");
    expect(text).toContain("big: 10n");
    expect(text).toContain("inf: Infinity");
    expect(text).toContain("nan: NaN");
    expect(text).toContain("zero: -0");
    expect(text).toMatch(/map:\n\s+\[0\]:\n\s+\[0\]: "k"/);
    expect(text).toMatch(/set:\n\s+\[0\]: 1/);
  });
  it("marks a cycle instead of running out of stack", () => {
    const cycle: Record<string, unknown> = { a: 1 };
    cycle.self = cycle;
    expect(refuted(cycle)).toContain("self: [Circular]");
  });
});

describe("what the matchers say of the other states", () => {
  const report = (status: "equivalent" | "undetermined" | "gap" | "killed") => ({ status: "held" as const, states: 1, transitions: 1, mutants: [{ description: "m", status }] });
  it("says what a mutant that is equivalent or undetermined means, and counts only a killed one as killed", () => {
    expect(() => expect(report("equivalent")).toKillAllMutants()).toThrow("same states");
    expect(() => expect(report("undetermined")).toKillAllMutants()).toThrow("limit");
    expect(survivingMutants(report("killed"))).toStrictEqual([]);
  });
  it("refuses a report with no mutants instead of passing, and says so", () => {
    expect(() => expect({ status: "held" as const, states: 1, transitions: 1 }).toKillAllMutants()).toThrow("No mutants were tried");
    expect(() => expect({ status: "held" as const, states: 1, transitions: 1, mutants: [] }).toKillAllMutants()).toThrow("No mutants were tried");
  });
  it("fails an undetermined model, and names what it was handed when it is neither an implementation nor a report", () => {
    expect(() => expect({ status: "undetermined", decisions: [{ decision: "d", status: "undetermined", reason: "limit" }] }).toBeVerified()).toThrow("undetermined");
    expect(() => expect(undefined as never).toBeVerified()).toThrow("an implementation or a verify report");
    expect(() => expect({} as never).toBeHeld()).toThrow("a checkMachine report");
    expect(() => expect({} as never).toKillAllMutants()).toThrow("a checkMachine report");
  });
});

describe("what a limit leaves out", () => {
  it("fails toKillAllMutants when mutants were left untried past maxMutants, saying how many", () => {
    const report = { status: "held" as const, states: 1, transitions: 1, mutants: [{ description: "m", status: "killed" as const }], mutantsOmitted: 3 };
    expect(() => expect(report).toKillAllMutants()).toThrow("3 mutants were not tried");
  });
  it("writes the commands of a counterexample that stopped before any step", () => {
    const text = whyMachineBroken({ status: "broken", states: 1, transitions: 0, counterexample: { start: { n: 0 }, commands: [{ type: "place", amount: 2 }], steps: [], reason: "update threw" } }) ?? "";
    expect(text).toContain("update threw");
    expect(text).toMatch(/commands:[\s\S]*amount: 2/);
  });

  it("refuses a truncated report instead of passing it as held", () => {
    expect(() => expect({ status: "held", states: 0 } as never).toBeHeld()).toThrow("a checkMachine report");
  });
});
