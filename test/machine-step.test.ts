import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { checkMachine, invariant, reach, specifyMachine, transition } from "../src/verification.js";
import { compiledSteps } from "../src/machine-step.js";
import { domainOf } from "../src/domain.js";
import { runMachine } from "../src/machine.js";

// A machine whose update reads lists, sums, sums of integers and what a command holds, and writes the fields of a case in another order than the schema.
const Line = c.object({ item: c.enum(["a", "b"]), count: c.int().min(0).max(1) });
const Doc = c.variants("is", { none: c.object({}), some: c.object({ status: c.enum(["draft", "active"]), lines: c.array(Line).max(2) }) });
const State = c.object({ on: c.boolean(), total: c.int().min(0).max(3), doc: Doc });
const Command = c.variants("op", {
  toggle: c.object({}), create: c.object({ line: Line }), add: c.object({ line: Line }), plan: c.object({}), drop: c.object({ item: c.enum(["a", "b"]) }), bump: c.object({ by: c.int().min(1).max(2) }),
});
type State = c.Infer<typeof State>;
type Command = c.Infer<typeof Command>;
const shop = (change: { readonly planOff?: boolean; readonly past?: boolean } = {}) => c.machine<State, Command>("shop", {
  state: State, command: Command, initial: [{ on: false, total: 0, doc: { is: "none" } }],
  update: (state, command) => {
    const stay = { state };
    const some = (then: (doc: any) => any) => c.matchValue<typeof Doc, any>(Doc, state.doc, { none: () => stay, some: then });
    return c.matchValue<typeof Command, any>(Command, command, {
      toggle: () => ({ state: { ...state, on: c.choose(state.on, false, true) } }),
      create: ({ line }) => c.choose(state.doc.is.$eq("none"), { state: { doc: { lines: [line], status: "draft", is: "some" }, total: line.count, on: state.on } }, stay) as never,
      add: ({ line }) => some(doc => c.choose(c.and(doc.status.$eq("draft"), doc.lines.$length().$lt(2), state.total.$plus(line.count).$lte(2)),
        { state: { ...state, total: c.arithmetic("add", state.total, line.count), doc: { is: "some", status: doc.status, lines: c.append(doc.lines, line) } } }, stay)),
      plan: () => some(doc => c.choose(c.and(change.planOff ? doc.status.$eq("draft") : c.and(doc.status.$eq("draft"), state.on), doc.lines.$all((line: any) => line.count.$gt(0))),
        { state: { ...state, doc: { status: "active", is: "some", lines: doc.lines } } }, stay)),
      drop: ({ item }) => some(doc => c.choose(doc.lines.$any((line: any) => line.item.$eq(item)),
        { state: { ...state, total: 0, doc: { is: "some", status: doc.status, lines: c.fold(Line, c.array(Line) as never, doc.lines, [], (kept: any, line: any) => c.choose(line.item.$eq(item), kept, c.append(kept, line)) as never) } } }, stay)),
      bump: ({ by }) => c.choose(change.past ? state.on : c.and(state.on, state.total.$plus(by).$lte(3)), { state: { ...state, total: c.arithmetic("add", state.total, by) } }, stay) as never,
    });
  },
});
const active = (state: c.TermOf<State>) => state.doc.is.$eq("some").$and((state.doc as any).status.$eq("active"));

// Columns keep the search off the compiled steps, so the two reports are of the two paths.
const both = (specification: ReturnType<typeof specifyMachine<State, Command>>, options: Parameters<typeof checkMachine>[1] = {}) => {
  const { matrix: _matrix, ...run } = checkMachine({ ...specification, columns: ["on"] }, options as never) as any;
  return { compiled: checkMachine(specification, options as never), run };
};

describe("the compiled steps of a search", () => {
  const goals = [reach<State>("planned", active), reach<State>("never", state => state.total.$gt(3))];
  const grows = transition<State>("an active document stays", (before, after) => c.implies(active(before), active(after)));
  // One test for each way of searching: all of them in one test took about as long as a test may on a busy machine.
  const searches = [{}, { maxStates: 40 }, { maxDepth: 2 }, { counterexamples: "each law" }, { counterexamples: "each state", maxCounterexamples: 5 }, { faults: false }, { where: ({ command }: any) => command.op !== "drop" }]
    .map(options => ({ search: Object.entries(options).map(([key, value]) => typeof value === "function" ? key : `${key}: ${value}`).join(", ") || "no options", options }));
  describe.each([
    ["held", specifyMachine(shop(), { invariants: [invariant<State>("bounded", state => state.total.$lte(3))], transitions: [grows], reaches: goals })],
    ["a broken invariant", specifyMachine(shop(), { invariants: [invariant<State>("small", state => state.total.$lt(3))] })],
    ["a broken transition", specifyMachine(shop(), { transitions: [transition<State>("never less", (before, after) => after.total.$gte(before.total))] })],
    ["a precondition that forbids", specifyMachine(shop({ planOff: true }), { requires: { plan: state => state.on.$eq(true) } })],
    ["a precondition that requires", specifyMachine(shop(), { requires: { toggle: () => c.and(true, false) as never, bump: state => state.on.$eq(true) } })],
    ["a state the schema refuses", specifyMachine(shop({ past: true }), {})],
    ["a stuck state", specifyMachine(shop(), { terminal: state => state.on.$eq(true) })],
  ])("report as the run of every step does: %s", (_name, specification) => {
    it.each(searches)("$search", ({ options }) => {
      const { compiled, run } = both(specification as never, options as never);
      expect(compiled).toStrictEqual(run);
    });
  });

  it("answer each command of each state as runMachine does, before the state is parsed", () => {
    const machine = shop(), commands = domainOf(Command as never, 1000).values as Command[], step = compiledSteps(machine, commands);
    const seen = new Map<string, State>([["", machine.initial[0]!]]);
    let kept = 0, moved = 0;
    for (const state of seen.values()) for (const [index, command] of commands.entries()) {
      const after = runMachine(machine, state, command).state, read = step(state, index);
      expect(read).toStrictEqual(after);
      if (read === state) kept++; else moved++;
      if (!seen.has(JSON.stringify(after)) && seen.size < 200) seen.set(JSON.stringify(after), after);
    }
    expect(kept).toBeGreaterThan(moved);
  });

  it("leave effects, emitted commands and a walk past the budget to runMachine", () => {
    const N = c.int().min(0).max(1);
    const build = (update: any) => compiledSteps(c.machine("m", { state: N, command: c.enum(["go"]), initial: [0], update }), ["go"])(0, 0);
    expect(build((_s: any, _c: any) => ({ state: 1 }))).toBe(1);
    expect(build((_s: any, _c: any) => ({ effects: [c.effect("e", 1)] }))).toBeUndefined();
    expect(build((_s: any, _c: any) => ({ state: 1, commands: [] }))).toBeUndefined();
    const long = Array.from({ length: 60000 }, () => 0);
    expect(build((_s: any, _c: any) => ({ state: c.fold(N, N, long as never, 0, (acc: any) => acc) }))).toBeUndefined();
  });

  it("tell zero from the negative zero an update leaves", () => {
    const flipped = c.machine("flipped", { state: c.int().min(-1).max(1), command: c.enum(["go"]), initial: [0], update: (value, _command) => ({ state: c.arithmetic("multiply", value, -1) }) as never });
    expect(checkMachine(specifyMachine(flipped, {}))).toMatchObject({ status: "held", states: 2 });
  });

  it("compare a text as the schema reads it", () => {
    const S = c.object({ at: c.enum(["K", "é"]), hit: c.boolean() });
    const machine = c.machine("text", { state: S, command: c.enum(["go"]), initial: [{ at: "é", hit: false }], update: (state, _command) => ({ state: { ...state, hit: c.choose(state.at.$eq("e\u0301" as never), true, false) } }) as never });
    expect(compiledSteps(machine as never, ["go"])({ at: "é", hit: false }, 0)).toStrictEqual({ at: "é", hit: true });
  });
});
