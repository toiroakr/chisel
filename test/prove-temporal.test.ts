import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { leanInternals } from "../src/lean-prove.js";

import "./support/temporal.js";
const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 170_000);
const at = (text: string) => Temporal.Instant.from(text);
const START = at("2020-01-01T00:00:00Z");

// The count n is bounded, so the model checker can enumerate the states and the proofs read the one whole number every instant is.
const Untouched = c.object({ at: c.instant(), n: c.int().min(0).max(5) });
type U = c.Infer<typeof Untouched>;
const untouched = c.machine("untouched", {
  state: Untouched, command: c.enum(["add"] as const), initial: [{ at: START, n: 0 }],
  update: state => ({ state: { at: state.at, n: c.choose(state.n.$lt(5), state.n.$plus(1), state.n) } }),
});
const notNegative = c.invariant<U>("n is not negative", state => state.n.$gte(0));

const Span = c.object({ from: c.instant(), to: c.instant() });
type Sp = c.Infer<typeof Span>;
const ordered = c.invariant<Sp>("from is not after to", state => state.from.$lte(state.to));
const LATE = at("2100-01-01T00:00:00Z");
// `to` only ever moves later, by a command that names an instant or by an hour while it is before 2100 (so it stays among the instants).
const span = (name: string, later: (state: c.TermOf<Sp>, command: c.TermOf<Command>) => unknown) => c.machine(name, {
  state: Span, command: Command, initial: [{ from: START, to: START }],
  update: (state, command) => ({ state: { from: state.from, to: later(state, command) as never } }),
});
const Command = c.object({ when: c.instant() });
type Command = c.Infer<typeof Command>;
const latest = (state: c.TermOf<Sp>, command: c.TermOf<Command>) => c.choose(command.when.$gt(state.to), command.when, state.to);
const hourLater = (state: c.TermOf<Sp>) => c.choose(state.to.$lt(LATE), c.plus(state.to, 1, "hours"), state.to);
describe("proveMachine of a machine that carries an instant", () => {
  it("is undetermined no more on the tla backend where the instant is never read", async () => {
    const proof = await v.proveMachine(v.specifyMachine(untouched, { invariants: [notNegative] }));
    expect(proof, JSON.stringify(proof).slice(0, 700)).toMatchObject({ status: "proved" });
  }, 170_000);

  it("proves an invariant that compares two instants, as the later of the two is kept", async () => {
    const proof = await v.proveMachine(v.specifyMachine(span("latest", latest), { invariants: [ordered] }));
    expect(proof, JSON.stringify(proof).slice(0, 700)).toMatchObject({ status: "proved" });
  }, 170_000);

  it("proves a move by an hour that a guard keeps among the instants, and not one nothing keeps there", async () => {
    const guarded = await v.proveMachine(v.specifyMachine(span("hour", hourLater), { invariants: [ordered] }));
    expect(guarded, JSON.stringify(guarded).slice(0, 500)).toMatchObject({ status: "proved" });
    const bare = await v.proveMachine(v.specifyMachine(span("bare", state => c.plus(state.to, 1, "hours")), { invariants: [ordered] }));
    expect(bare.status).toBe("undetermined");
  }, 170_000);

  it("proves it against an instant written in the invariant", async () => {
    const after = c.invariant<Sp>("to is not before 2020", state => state.to.$gte(START));
    const proof = await v.proveMachine(v.specifyMachine(span("hour", hourLater), { invariants: [after] }));
    expect(proof, JSON.stringify(proof).slice(0, 700)).toMatchObject({ status: "proved" });
  }, 170_000);

  it("does not claim a proof of a step that moves the later instant back", async () => {
    const declaration = span("earlier", (state, command) => command.when);
    const specification = v.specifyMachine(declaration, { invariants: [ordered] });
    expect(v.checkMachine(specification).status).toBe("broken");
    // The tla backend only ever answers a refuted theorem as undetermined (see prove-literal-int64.test.ts); the model checker's trace is what says broken.
    expect((await v.proveMachine(specification)).status).toBe("undetermined");
  }, 170_000);

  it("names the kind a proof cannot carry, as before for nothing else", async () => {
    const Dated = c.object({ day: c.date(), n: c.int().min(0).max(5) });
    const dated = c.machine("dated", { state: Dated, command: c.enum(["add"] as const), initial: [{ day: Temporal.PlainDate.from("2020-01-01"), n: 0 }], update: state => ({ state: { day: state.day, n: state.n } }) });
    const proof = await v.proveMachine(v.specifyMachine(dated, { invariants: [c.invariant<c.Infer<typeof Dated>>("n", state => state.n.$gte(0))] }));
    expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("date (Temporal keeps the calendar") });
  }, 170_000);

  it("refuses a move that has no fixed length, naming the unit", async () => {
    const proof = await v.proveMachine(v.specifyMachine(span("months", state => c.plus(state.to as never, 1, "months" as never)), { invariants: [ordered] }));
    expect(proof).toMatchObject({ status: "undetermined", reason: expect.stringContaining("months") });
  }, 170_000);

  it("moves an instant written in the model, not only one read from the state", async () => {
    const fixed = span("fixed", state => c.choose(state.to.$lt(LATE), c.plus(START, 1, "hours"), state.to));
    const proof = await v.proveMachine(v.specifyMachine(fixed, { invariants: [c.invariant<Sp>("to is not before the start", state => state.to.$gte(START))] }));
    expect(proof, JSON.stringify(proof).slice(0, 500)).toMatchObject({ status: "proved" });
    // The written instant is read: an hour past the start is not at most the start.
    const wrong = v.specifyMachine(fixed, { invariants: [c.invariant<Sp>("to is not after the start", state => state.to.$lte(START))] });
    expect(v.checkMachine(wrong).status).toBe("broken");
    expect((await v.proveMachine(wrong)).status).not.toBe("proved");
  }, 170_000);
});

describe("a time of day and a Date are carried like an instant", () => {
  const Clock = c.object({ opens: c.time(), closes: c.time(), made: c.jsDate(), n: c.int().min(0).max(3) });
  type K = c.Infer<typeof Clock>;
  const clock = c.machine("clock", {
    state: Clock, command: c.enum(["tick"] as const),
    initial: [{ opens: Temporal.PlainTime.from("09:00"), closes: Temporal.PlainTime.from("17:00"), made: new Date(0), n: 0 }],
    update: state => ({ state: { opens: state.opens, closes: state.closes, made: state.made, n: c.choose(state.n.$lt(3), state.n.$plus(1), state.n) } }),
  });
  const invariants = [c.invariant<K>("opens before closes", state => state.opens.$lt(state.closes)), c.invariant<K>("made in 1970 or later", state => state.made.$gte(new Date(0)))];
  it("proves invariants over two times and a Date on the tla backend", async () => {
    const proof = await v.proveMachine(v.specifyMachine(clock, { invariants }));
    expect(proof, JSON.stringify(proof).slice(0, 500)).toMatchObject({ status: "proved" });
  }, 170_000);
  withLean("proves them on the Lean backend", async () => {
    const proof = await v.proveMachine(v.specifyMachine(clock, { invariants }), { backend: "lean", lean });
    expect(proof, JSON.stringify(proof).slice(0, 500)).toMatchObject({ status: "proved", backend: "lean" });
  });
});

describe("the Lean translation of the temporal kinds", () => {
  const scope = (schema: c.AnySchema) => leanInternals.newScope(c.object({ at: schema }) as never);
  it.each([["instant", c.instant(), "Int"], ["time", c.time(), "Int"], ["jsDate", c.jsDate(), "Int"]] as const)("writes a %s as an Int", (_name, schema, type) => {
    expect(leanInternals.tyText(schema as never)).toBe(type);
  });
  it.each(["date", "datetime"] as const)("refuses a %s by name, since its calendar would be lost", kind => {
    expect(() => leanInternals.tyText((kind === "date" ? c.date() : c.datetime()) as never)).toThrow(/Temporal keeps the calendar/);
  });
  it("writes an instant as its nanoseconds, a time as those since midnight and a Date as its milliseconds", () => {
    const text = (schema: unknown, value: unknown) => leanInternals.constructed(schema as never, value, scope(schema as never) as never);
    expect(text(c.instant(), at("1970-01-01T00:00:01Z"))).toBe("1000000000");
    expect(text(c.instant(), at("1969-12-31T23:59:59Z"))).toBe("(-1000000000)");
    expect(text(c.time(), Temporal.PlainTime.from("00:00:01.000000002"))).toBe("1000000002");
    expect(text(c.jsDate(), new Date(5))).toBe("5");
  });
});

describe("proveMachine with the Lean backend of a machine that carries an instant", () => {
  withLean("proves a machine whose instant is never read, which was undetermined", async () => {
    const proof = await v.proveMachine(v.specifyMachine(untouched, { invariants: [notNegative] }), { backend: "lean", lean });
    expect(proof).toMatchObject({ status: "proved", backend: "lean" });
  });

  withLean("proves an invariant that compares two instants across a move later", async () => {
    const proof = await v.proveMachine(v.specifyMachine(span("latest", latest), { invariants: [ordered] }), { backend: "lean", lean });
    expect(proof).toMatchObject({ status: "proved", backend: "lean" });
  });

  withLean("is broken, with the trace, where the order fails", async () => {
    const proof = await v.proveMachine(v.specifyMachine(span("earlier", (state, command) => command.when), { invariants: [ordered] }), { backend: "lean", lean });
    expect(proof.status).toBe("broken");
    if (proof.status === "broken") expect(proof.counterexample.commands).toHaveLength(1);
  });

  withLean("proves a move by an hour that a guard keeps among the instants", async () => {
    const proof = await v.proveMachine(v.specifyMachine(span("hour", hourLater), { invariants: [ordered] }), { backend: "lean", lean });
    expect(proof, JSON.stringify(proof).slice(0, 500)).toMatchObject({ status: "proved", backend: "lean" });
  });

  withLean("does not prove a step that can leave the instants' range", async () => {
    const unbounded = c.machine("unbounded", {
      state: Span, command: c.int().min(0), initial: [{ from: START, to: START }],
      update: (state, command) => ({ state: { from: state.from, to: c.plus(state.to, command, "hours") } }),
    });
    const proof = await v.proveMachine(v.specifyMachine(unbounded, { invariants: [ordered] }), { backend: "lean", lean });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations).toEqual(expect.arrayContaining([expect.objectContaining({ name: "state contract", status: "undetermined" })]));
  });
});
