import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { SpecificationError } from "../src/behavior.js";
import { spaceTracker } from "../src/machine-space.js";

const Phase = c.enum(["idle", "done"] as const);
const Command = c.enum(["bump", "finish"] as const);

// `retries` counts from 0 to 9 and nothing but its own update reads it, so the machine has ten times the states it needs.
const withRetries = (laws: Parameters<typeof v.specifyMachine>[1] = {}) => v.specifyMachine(c.machine("retrying", {
  state: c.object({ retries: c.int().min(0).max(9), phase: Phase }), command: Command, initial: [{ retries: 0, phase: "idle" }],
  update: (state, command) => ({ state: {
    retries: c.choose<number>(command.$eq("bump").$and(state.retries.$lt(9)), state.retries.$plus(1), state.retries),
    phase: c.choose<"idle" | "done">(command.$eq("finish"), "done", state.phase) } }),
}) as never, laws);
const withoutRetries = () => v.specifyMachine(c.machine("plain", {
  state: c.object({ phase: Phase }), command: Command, initial: [{ phase: "idle" }],
  update: (state, command) => ({ state: { phase: c.choose<"idle" | "done">(command.$eq("finish"), "done", state.phase) } }),
}) as never);

const about = (space: { readonly advice: readonly string[] }, field: string) => space.advice.filter(line => line.startsWith(`${field} `));

describe("the state space of a machine", () => {
  it("is not reported unless asked for, and asking changes no answer or count", () => {
    const plain = v.checkMachine(withRetries());
    expect(plain.stateSpace).toBeUndefined();
    const asked = v.checkMachine(withRetries(), { stateSpace: true });
    const { stateSpace: _space, ...rest } = asked;
    expect(rest).toStrictEqual(plain);
  });
  it("names an unread counter, its values and how much it multiplies the states, and the states drop by that factor without it", () => {
    const report = v.checkMachine(withRetries({ invariants: [v.invariant<{ phase: string }>("phase named", state => state.phase.$ne("never"))] }), { stateSpace: true });
    expect(report.status).toBe("held");
    expect(report.states).toBe(20);
    const retries = report.stateSpace!.fields.find(field => field.name === "retries")!;
    expect(retries).toMatchObject({ values: 10, growth: 10, read: "unread", constant: false });
    expect(report.stateSpace!.advice).toStrictEqual(["retries takes 10 values and no rule reads it, so it multiplies the states by 10: leave it out of the state or give it fewer values"]);
    expect(v.checkMachine(withoutRetries()).states).toBe(2);
  });
  it("gives no advice for a field an invariant reads, a requires reads, or a goal reads", () => {
    const read = (laws: Parameters<typeof v.specifyMachine>[1]) => v.checkMachine(withRetries(laws), { stateSpace: true }).stateSpace!;
    const byInvariant = read({ invariants: [v.invariant<{ retries: number }>("bounded", state => state.retries.$lte(9))] });
    expect(about(byInvariant, "retries")).toStrictEqual([]);
    expect(byInvariant.fields.find(field => field.name === "retries")).toMatchObject({ read: "read", readBy: ["invariant bounded"] });
    expect(about(read({ reaches: [v.reach<{ retries: number }>("many", state => state.retries.$gte(9))] }), "retries")).toStrictEqual([]);
    const guarded = v.checkMachine(v.specifyMachine(c.machine("guarded", {
      state: c.object({ retries: c.int().min(0).max(3) }), command: c.variants("kind", { bump: c.object({}), stop: c.object({}) }), initial: [{ retries: 0 }],
      update: (state, command) => ({ state: { retries: c.choose<number>(command.kind.$eq("bump"), state.retries.$plus(1), state.retries) } }),
    }) as never, { requires: { bump: (state: any) => state.retries.$lt(3) } as never }), { stateSpace: true }).stateSpace!;
    expect(guarded.advice).toStrictEqual([]);
    expect(guarded.fields[0]).toMatchObject({ read: "read", readBy: ["requires bump"] });
    expect(about(read({ transitions: [v.transition<{ retries: number }>("never down", (before, after) => after.retries.$gte(before.retries as never))] }), "retries")).toStrictEqual([]);
  });
  it("counts a field the update of another field reads, or a guard of the whole update, as read", () => {
    const space = v.checkMachine(v.specifyMachine(c.machine("gated", {
      state: c.object({ retries: c.int().min(0).max(3), phase: Phase }), command: Command, initial: [{ retries: 0, phase: "idle" }],
      update: (state, command) => ({ state: {
        retries: c.choose<number>(command.$eq("bump").$and(state.retries.$lt(3)), state.retries.$plus(1), state.retries),
        phase: c.choose<"idle" | "done">(command.$eq("finish").$and(state.retries.$gte(2)), "done", state.phase) } }),
    }) as never), { stateSpace: true }).stateSpace!;
    expect(about(space, "retries")).toStrictEqual([]);
    expect(space.fields.find(field => field.name === "retries")).toMatchObject({ read: "read", readBy: ["the update of another field"] });
  });
  it("says nothing of a field when something that could read it cannot be read", () => {
    // A callback never reaches a search (a law is built from terms), so the reading is asked of the tracker directly.
    const spec = withRetries();
    const tracker = spaceTracker({ ...spec, invariants: [{ name: "opaque", holds: () => true }] })!;
    for (const retries of [0, 1, 2]) tracker.add({ retries, phase: "idle" } as never);
    const space = tracker.report(true)!;
    expect(space.advice).toStrictEqual([]);
    expect(space.fields.map(field => field.read)).toStrictEqual(["unknown", "unknown"]);
    // a law that takes the whole state leaves every field unknown
    const whole = v.checkMachine(withRetries({ invariants: [v.invariant<unknown>("whole", state => (state as any).$ne({ retries: 99, phase: "idle" }))] }), { stateSpace: true }).stateSpace!;
    expect(whole.advice).toStrictEqual([]);
    expect(whole.fields.map(field => field.read)).toStrictEqual(["unknown", "unknown"]);
  });
  it("reports a constant field, and one the search left unfinished", () => {
    const flat = v.specifyMachine(c.machine("labelled", {
      state: c.object({ label: c.string(), phase: Phase }), command: Command, initial: [{ label: "a", phase: "idle" }, { label: "b", phase: "idle" }],
      update: (state, command) => ({ state: { label: state.label, phase: c.choose<"idle" | "done">(command.$eq("finish"), "done", state.phase) } }),
    }) as never);
    const space = v.checkMachine(flat, { stateSpace: true }).stateSpace!;
    expect(space.fields.find(field => field.name === "label")).toMatchObject({ values: 2, growth: 2, constant: true, read: "unread" });
    const cut = v.checkMachine(withRetries(), { stateSpace: true, maxStates: 5 });
    expect(cut.status).toBe("undetermined");
    expect(cut.stateSpace).toMatchObject({ states: 5, exhaustive: false });
    expect(cut.stateSpace!.advice[0]).toContain("in the states reached");
  });
  it("is refused with sampleStarts", () => {
    const drawn = v.specifyMachine(c.machine("drawn", {
      state: c.object({ n: c.int().min(0).max(99) }), command: Command, initialFrom: { schema: c.object({ n: c.int().min(0).max(99) }) },
      update: state => ({ state: { n: state.n } }),
    }) as never);
    expect(() => v.checkMachine(drawn, { stateSpace: true, sampleStarts: 2, domainLimit: 10 })).toThrow(SpecificationError);
  });
  it("counts what initialFrom, the state schema's invariants and a #-named field read", () => {
    const Source = c.object({ source: c.boolean(), copy: c.boolean() });
    const drawn = v.specifyMachine(c.machine("derived", {
      state: Source, command: Command, initialFrom: { schema: Source, derive: { copy: s => s.source } },
      update: state => ({ state: { source: state.source, copy: state.copy } }),
    }) as never);
    const derived = v.checkMachine(drawn, { stateSpace: true }).stateSpace!;
    expect(about(derived, "source")).toStrictEqual([]);
    expect(derived.fields.find(field => field.name === "source")).toMatchObject({ read: "read", readBy: ["the starts"] });

    const Related = c.object({ a: c.boolean(), b: c.boolean() }).refine(v => v.a.$eq(v.b));
    const related = v.checkMachine(v.specifyMachine(c.machine("related", {
      state: Related, command: Command, initial: [{ a: false, b: false }, { a: true, b: true }],
      update: state => ({ state: { a: state.a, b: state.b } }),
    }) as never), { stateSpace: true }).stateSpace!;
    expect(related.advice).toStrictEqual([]);
    expect(related.fields.map(field => field.readBy)).toStrictEqual([["the state's schema"], ["the state's schema"]]);

    const hashed = v.checkMachine(v.specifyMachine(c.machine("hashed", {
      state: c.object({ "#count": c.int().min(0).max(2) }), command: Command, initial: [{ "#count": 0 }],
      update: (state, command) => ({ state: { "#count": c.choose<number>(command.$eq("bump").$and(state["#count"].$lt(2)), state["#count"].$plus(1), state["#count"]) } }),
    }) as never, { invariants: [v.invariant<{ "#count": number }>("small", state => state["#count"].$lte(2))] }), { stateSpace: true }).stateSpace!;
    expect(hashed.advice).toStrictEqual([]);
    expect(hashed.fields[0]).toMatchObject({ read: "read", readBy: ["invariant small"] });
  });
  it("reads #deps and #each only as the internal roots, not as the start of a field name", () => {
    const named = v.checkMachine(v.specifyMachine(c.machine("named", {
      state: c.object({ "#depsCount": c.int().min(0).max(2) }), command: Command, initial: [{ "#depsCount": 0 }],
      update: (state, command) => ({ state: { "#depsCount": c.choose<number>(command.$eq("bump").$and(state["#depsCount"].$lt(2)), state["#depsCount"].$plus(1), state["#depsCount"]) } }),
    }) as never, { invariants: [v.invariant<{ "#depsCount": number }>("small", state => state["#depsCount"].$lte(2))] }), { stateSpace: true }).stateSpace!;
    expect(named.advice).toStrictEqual([]);
    expect(named.fields[0]).toMatchObject({ read: "read", readBy: ["invariant small"] });
  });
  it("includes a field that is absent from the first states", () => {
    const tracker = spaceTracker(withRetries())!;
    tracker.add({ phase: "idle" } as never);
    tracker.add({ phase: "idle", n: 0 } as never);
    tracker.add({ phase: "idle", n: 1 } as never);
    const space = tracker.report(true)!;
    expect(space.fields.map(field => [field.name, field.values, field.growth])).toStrictEqual([["phase", 1, 1], ["n", 3, 3]]);
  });
});
