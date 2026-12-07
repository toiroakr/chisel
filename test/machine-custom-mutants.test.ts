import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { Decimal } from "decimal.js";
import { mutatedMachine } from "../src/mutate.js";
import { siteOf } from "../src/mutation-site.js";

type Order = { placed: boolean; amount: number };
const Command = c.variants("type", { place: c.object({ amount: c.int().min(0).max(2) }) });
const OrderState = c.object({ placed: c.boolean(), amount: c.int().min(0).max(2) });

// `place` records an order only when its amount is above zero; the choice is named `guard`.
const order = (invariants: readonly c.Invariant[]) => v.specifyMachine(
  c.machine("order", { state: OrderState, command: Command, initial: [{ placed: false, amount: 0 }],
    update: (state, command) => c.matchValue(Command, command, {
      place: placing => ({ state: c.mutationSite("guard", c.choose(placing.amount.$gt(0), { placed: true as const, amount: placing.amount }, state)) }),
    }) as never }),
  { invariants });

const needsGuard = v.invariant<Order>("a placed order has an amount", state => state.placed.$eq(false).$or(state.amount.$gt(0)));
const nothingElse = v.invariant<Order>("amount is not negative", state => state.amount.$gte(0));

describe("a mutant written by hand", () => {
  it("is killed when an invariant fails once the named site is replaced", () => {
    const report = v.checkMachine(order([needsGuard]), { mutants: { "records every order": { guard: { placed: true as const, amount: 0 } } } });
    expect(report.status).toBe("held");
    expect(report.mutants).toMatchObject([{ description: "records every order", status: "killed", reason: "Invariant a placed order has an amount failed" }]);
  });
  it("is a gap when every invariant still holds, with the commands that show the difference", () => {
    const report = v.checkMachine(order([nothingElse]), { mutants: { "records every order": { guard: { placed: true as const, amount: 0 } } } });
    expect(report.mutants).toMatchObject([{ description: "records every order", status: "gap", counterexample: { commands: [{ type: "place", amount: 0 }] } }]);
  });
  it("is equivalent when the replacement changes nothing reachable, which means it was written wrong", () => {
    const resets = v.specifyMachine(c.machine("resets", { state: OrderState, command: Command, initial: [{ placed: false, amount: 0 }],
      update: () => ({ state: c.mutationSite("reset", { placed: false as const, amount: 0 }) }) as never }), { invariants: [nothingElse] });
    const report = v.checkMachine(resets, { mutants: { "the same reset": { reset: { placed: false, amount: 0 } } } });
    expect(report.mutants).toMatchObject([{ description: "the same reset", status: "equivalent" }]);
  });
  it("replaces several sites at once and lists the mutants in the order written", () => {
    const report = v.checkMachine(order([needsGuard]), { mutants: {
      first: { guard: { placed: true as const, amount: 0 } },
      second: { guard: { placed: true as const, amount: 0 } } } });
    expect(report.mutants?.map(item => item.description)).toStrictEqual(["first", "second"]);
  });
  it("refuses a mutant naming a site the machine does not declare, and lists the ones it does", () => {
    expect(() => v.checkMachine(order([needsGuard]), { mutants: { broken: { nowhere: { placed: false, amount: 0 } } } }))
      .toThrow("Mutant broken replaces nowhere, which the machine does not declare as a mutation site (it declares: guard)");
  });
  it("refuses a mutant that replaces nothing", () => {
    expect(() => v.checkMachine(order([needsGuard]), { mutants: { empty: {} } })).toThrow("Mutant empty replaces no mutation site");
  });
  it("is not tried when the machine itself is broken", () => {
    const broken = v.invariant<Order>("nothing is placed", state => state.placed.$eq(false));
    const report = v.checkMachine(order([broken]), { mutants: { x: { guard: { placed: true as const, amount: 0 } } } });
    expect(report.status).toBe("broken");
    expect(report.mutants).toStrictEqual([]);
  });
  it("runs together with the automatic changes only when mutate is also given", () => {
    const only = v.checkMachine(order([nothingElse]), { mutants: { x: { guard: { placed: true as const, amount: 0 } } } });
    expect(only.mutants).toHaveLength(1);
    const both = v.checkMachine(order([nothingElse]), { mutate: true, mutants: { x: { guard: { placed: true as const, amount: 0 } } } });
    expect(both.mutants![0]!.description).toBe("x");
    expect(both.mutants!.length).toBeGreaterThan(1);
  });
  it("replaces every place that carries the name, each from the context written beside it", () => {
    const Step = c.object({ n: c.int().min(0).max(3) });
    const stepping = v.specifyMachine(c.machine("stepping", { state: Step, command: c.enum(["go"] as const), initial: [{ n: 0 }],
      update: state => ({ state: c.choose(state.n.$eq(0), c.mutationSite("next", { n: 1 as const }, { to: 1 }),
        c.choose(state.n.$eq(1), c.mutationSite("next", { n: 2 as const }, { to: 2 }), state)) }) as never }),
      { invariants: [v.invariant<{ n: number }>("n stays below 3", state => state.n.$lt(3))] });
    const skipped = v.checkMachine(stepping, { mutants: { "jumps to three": { next: () => ({ n: 3 }) } } });
    expect(skipped.mutants).toMatchObject([{ status: "killed", counterexample: { commands: ["go"] } }]);
    const fromContext = v.checkMachine(stepping, { mutants: { "keeps its own target": { next: (context: { to: number }) => ({ n: context.to }) } } });
    expect(fromContext.mutants).toMatchObject([{ status: "equivalent" }]);
  });
  it("replaces the condition of a choice, a rule, as a whole", () => {
    const Toggle2 = c.variants("type", { toggle: c.object({}) });
    const toggling = v.specifyMachine(c.machine("toggling", { state: c.object({ on: c.boolean() }), command: Toggle2, initial: [{ on: false }],
      update: state => ({ state: c.choose(c.mutationSite("when off", state.on.$eq(false), { never: state.on.$eq(true).$and(state.on.$eq(false)) }), { on: true as const }, state) }) as never }),
      { invariants: [v.invariant<{ on: boolean }>("never on", state => state.on.$eq(false))] });
    const report = v.checkMachine(toggling, { mutants: { "never switches": { "when off": (context: { never: unknown }) => context.never } } });
    expect(report.status).toBe("broken");
    const holding = v.specifyMachine(toggling.machine, { invariants: [] });
    expect(v.checkMachine(holding, { mutants: { "never switches": { "when off": (context: { never: unknown }) => context.never } } }).mutants).toMatchObject([{ status: "gap" }]);
  });
  it("refuses one place given two names", () => {
    const place = { placed: true as const, amount: 1 };
    c.mutationSite("one", place);
    expect(() => c.mutationSite("two", place)).toThrow("Mutation site two wraps what mutation site one already wraps");
  });
  it("refuses a replacement that gives nothing, naming the site", () => {
    expect(() => v.checkMachine(order([needsGuard]), { mutants: { empty: { guard: () => undefined } } })).toThrow("The replacement of guard is undefined");
  });
  it("refuses the same record named again with another context", () => {
    const shared = { n: 1 };
    c.mutationSite("shared", shared, { a: 1 });
    expect(() => c.mutationSite("shared", shared, { a: 2 })).toThrow("Mutation site shared wraps what it already wraps with another context");
  });
  it("refuses a constant, which has no place to replace", () => {
    expect(() => c.mutationSite("number", 3 as never)).toThrow("A mutation site wraps an expression, a record or a rule, not 3");
  });
});

describe("a mutation site in a machine that is run", () => {
  it("changes nothing: the machine answers as it does without the name", () => {
    const named = c.mutationSite("x", { placed: true as const, amount: 1 });
    expect(named).toStrictEqual({ placed: true, amount: 1 });
  });
});

describe("a mutant that changes where the machine starts", () => {
  const Flags = c.object({ a: c.boolean(), b: c.boolean() });
  type Flags = c.Infer<typeof Flags>;
  const idle = c.enum(["noop"] as const);
  // `b` is not drawn but copied from `a`; the copy is named.
  const copying = (invariants: readonly c.Invariant[]) => v.specifyMachine(
    c.machine("copying", { state: Flags, command: idle, initialFrom: { schema: Flags, derive: { b: s => c.mutationSite("copy", s.a) } }, update: state => ({ state }) }), { invariants });
  const agree = c.invariant<Flags>("a and b agree", state => state.a.$eq(state.b));

  it("is killed when an invariant needs the derived field to follow the drawn one", () => {
    const report = v.checkMachine(copying([agree]), { mutants: { "b ignores a": { copy: true } } });
    expect(report.mutants).toMatchObject([{ description: "b ignores a", status: "killed", reason: "Initial state violates a and b agree" }]);
  });
  it("is a gap, shown by the start the original does not have, when nothing relies on the copy", () => {
    const report = v.checkMachine(copying([]), { mutants: { "b ignores a": { copy: true } } });
    expect(report.mutants).toMatchObject([{ description: "b ignores a", status: "gap", counterexample: { commands: [] } }]);
  });
});

describe("accepting a gap of the automatic changes", () => {
  const Toggle = c.variants("type", { toggle: c.object({}) });
  const toggling = () => v.specifyMachine(c.machine("toggle", { state: c.object({ on: c.boolean() }), command: Toggle, initial: [{ on: false }],
    update: (state) => ({ state: c.choose(state.on.$eq(false), { on: true as const }, state) }) as never }), {});
  const flip = (report: v.MachineReport<unknown, unknown>) => report.mutants!.find(item => item.description.includes("== becomes !="))!;

  it("keeps the gap but records the reason written for it, so it is not counted as a failure", () => {
    const gap = flip(v.checkMachine(toggling(), { mutate: true }));
    const report = v.checkMachine(toggling(), { mutate: true, accepted: { [gap.description]: "no property is declared for this machine yet" } });
    expect(flip(report)).toMatchObject({ status: "gap", accepted: "no property is declared for this machine yet" });
    expect(report.mutants!.filter(item => item.accepted !== undefined)).toHaveLength(1);
  });
  it("refuses a reason that is empty", () => {
    expect(() => v.checkMachine(toggling(), { mutate: true, accepted: { "x": "  " } })).toThrow("Accepted change x needs a reason");
  });
  it("says nothing of an entry where no change was tried, as a broken machine tries none", () => {
    const broken = v.specifyMachine(toggling().machine, { invariants: [v.invariant<{ on: boolean }>("never on", state => state.on.$eq(false))] });
    expect(v.checkMachine(broken, { mutate: true, accepted: { "a change": "a reason" } }).acceptedNotUsed).toBeUndefined();
  });
  it("lists a change accepted that is no gap any more, so a stale entry does not stay", () => {
    const report = v.checkMachine(toggling(), { mutate: true, accepted: { "a change nobody makes": "it was a gap once" } });
    expect(report.acceptedNotUsed).toStrictEqual(["a change nobody makes"]);
  });
});

describe("a mutant written by hand, where the starts are too many to list", () => {
  const Wide = c.object({ k: c.int().min(0).max(99), seq: c.int().min(0).max(0) });
  const below = (limit: number) => v.invariant<{ k: number }>(`k is below ${limit}`, s => s.k.$lt(limit));
  const wide = (invariants: readonly c.Invariant[]) => v.specifyMachine(c.machine("wide", { state: Wide, command: c.enum(["go"] as const), initialFrom: { schema: Wide },
    update: s => ({ state: { k: c.mutationSite("k", s.k, { plusOne: s.k.$plus(1) }), seq: s.seq } }) as never }), { invariants });
  const sampled = { domainLimit: 50, sampleStarts: 100, seed: 1 };

  it("reports a machine that is broken on its sampled starts as it is, and tries no mutant", () => {
    const report = v.checkMachine(wide([below(50)]), { ...sampled, mutants: { "k grows": { k: (context: { plusOne: unknown }) => context.plusOne } } });
    expect(report.status).toBe("broken");
    expect(report.mutants).toStrictEqual([]);
  });
  it("is killed by a violation of the sampled starts, and undetermined, never a gap, when none shows", () => {
    const report = v.checkMachine(wide([below(100)]), { ...sampled, mutants: {
      "k grows": { k: (context: { plusOne: unknown }) => context.plusOne }, "k is zero": { k: 0 } } });
    expect(report.status).toBe("undetermined");
    expect(report.mutants).toMatchObject([{ description: "k grows", status: "killed" }, { description: "k is zero", status: "undetermined" }]);
  });
});

describe("a mutation site inside a rule, whatever the position", () => {
  const Toggle = c.variants("type", { toggle: c.object({}) });
  const Two = c.object({ on: c.boolean(), other: c.boolean() });
  const named = (build: (state: any) => any) => v.specifyMachine(c.machine("rule", { state: Two, command: Toggle, initial: [{ on: false, other: false }],
    update: state => ({ state: c.choose(build(state), { on: true as const, other: state.other }, state) }) as never }), { invariants: [] });
  it("replaces the left side of a comparison", () => {
    const report = v.checkMachine(named(state => c.mutationSite("flag", state.on).$eq(false)), { mutants: { "reads true": { flag: true } } });
    expect(report.mutants).toMatchObject([{ status: "gap" }]);
  });
  it("replaces the right side of a comparison", () => {
    const report = v.checkMachine(named(state => state.on.$eq(c.mutationSite("rhs", state.other))), { mutants: { "compares with true": { rhs: true } } });
    expect(report.mutants).toMatchObject([{ status: "gap" }]);
  });
});

describe("replacing sites in one walk", () => {
  const first = { n: 1 };
  const second = { n: 2 };
  const sites = new Map([["one", [{ key: first, context: undefined, paths: [undefined] }]], ["two", [{ key: second, context: undefined, paths: [undefined] }]]]);
  it("never rewrites what an earlier replacement put in", () => {
    const machine = { update: { a: first, b: second } };
    const result = mutatedMachine(machine, sites, { one: { k: second }, two: { n: 9 } });
    expect(result.update).toStrictEqual({ a: { k: second }, b: { n: 9 } });
  });
  it("takes one value for a leaf held in two fields, or refuses", () => {
    const shared = { n: 1 };
    const both = new Map([["pair", [{ key: shared, context: undefined, paths: [["x"], ["y"]] }]]]);
    const machine = { update: { x: shared, y: shared } };
    expect(mutatedMachine(machine, both, { pair: { x: { n: 2 }, y: { n: 2 } } }).update).toStrictEqual({ x: { n: 2 }, y: { n: 2 } });
    expect(() => mutatedMachine(machine, both, { pair: { x: { n: 2 }, y: { n: 3 } } })).toThrow("gives different values to one leaf held in two fields");
  });
  it("takes a record held whole and also as a field of itself without comparing the two", () => {
    const record = { n: 1 };
    const held = new Map([["rec", [{ key: record, context: undefined, paths: [undefined, ["n"]] }]]]);
    expect(mutatedMachine({ update: record }, held, { rec: { n: 2 } }).update).toStrictEqual({ n: 2 });
  });
  it("replaces a record held whole by an expression without reading its fields, and refuses where only its leaves are held", () => {
    const whole = { n: 1 };
    const leaf = { m: 1 };
    const held = new Map([["rec", [{ key: whole, context: undefined, paths: [undefined] }, { key: leaf, context: undefined, paths: [["m"]] }]]]);
    expect(mutatedMachine({ update: whole }, held, { rec: 5 }).update).toBe(5);
    const leaves = new Map([["rec", [{ key: leaf, context: undefined, paths: [["m"]] }]]]);
    expect(() => mutatedMachine({ update: { m: leaf } }, leaves, { rec: 5 })).toThrow("is not a record, but the machine holds the record leaf by leaf");
  });
});

describe("what a site may wrap", () => {
  it("names no constant object such as a Decimal held in a record", () => {
    const amount = new Decimal("1.5");
    c.mutationSite("price", { amount });
    expect(siteOf(amount)).toBeUndefined();
  });
});

describe("a mutant that changes the where of initialFrom", () => {
  const Flag = c.object({ a: c.boolean() });
  const idle = c.enum(["noop"] as const);
  const starting = (invariants: readonly c.Invariant[]) => v.specifyMachine(
    c.machine("where", { state: Flag, command: idle, initialFrom: { schema: Flag, where: s => c.mutationSite("only true", s.a.$eq(true), { other: s.a.$eq(false) }) }, update: state => ({ state }) }), { invariants });
  const swap = { "only true": (context: { other: unknown }) => context.other };
  it("is killed when an invariant needs the start the original keeps", () => {
    const report = v.checkMachine(starting([c.invariant<{ a: boolean }>("a holds", s => s.a.$eq(true))]), { mutants: { "starts false": swap } });
    expect(report.mutants).toMatchObject([{ status: "killed", reason: "Initial state violates a holds" }]);
  });
  it("is a gap when nothing relies on it", () => {
    expect(v.checkMachine(starting([]), { mutants: { "starts false": swap } }).mutants).toMatchObject([{ status: "gap" }]);
  });
});
