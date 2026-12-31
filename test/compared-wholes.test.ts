import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Line = c.object({ item: c.enum(["a", "b"]), count: c.int().min(0).max(1) });
const Doc = c.variants("is", { none: c.object({}), some: c.object({ line: Line }) });
const State = c.object({ now: Line, then: Line, lines: c.array(Line).max(2), more: c.array(Line).max(2), by: c.record(c.int()), doc: Doc, ok: c.boolean() });
type State = c.Infer<typeof State>;
const line = { item: "a", count: 1 } as const;
const start: State = { now: line, then: line, lines: [line], more: [], by: { k: 1 }, doc: { is: "some", line }, ok: false };
const reads = (rule: (state: c.TermOf<State>) => c.Rule, state = start) => c.runMachine(c.machine("reads", {
  state: State, command: c.enum(["go"]), initial: [state], update: (state, _command) => ({ state: { ...state, ok: rule(state) } }),
}), state, "go").state.ok;

describe("a comparison of a whole list or object", () => {
  it("holds of two places, or a place and a value, that hold the same", () => {
    expect(reads(state => state.now.$eq(state.then))).toBe(true);
    expect(reads(state => state.now.$eq({ count: 1, item: "a" }))).toBe(true);
    expect(reads(state => state.now.$ne({ item: "b", count: 1 }))).toBe(true);
    expect(reads(state => state.lines.$eq(state.more))).toBe(false);
    expect(reads(state => state.lines.$eq([{ item: "a", count: 1 }]))).toBe(true);
    expect(reads(state => state.more.$eq([]))).toBe(true);
    expect(reads(state => state.by.$eq({ k: 1 }))).toBe(true);
    expect(reads(state => state.doc.$eq({ is: "none" }))).toBe(false);
    expect(reads(state => c.and(state.now.$eq(state.then), state.lines.$ne([])))).toBe(true);
  });

  it("is typed by what the place holds", () => {
    const typed = (state: c.TermOf<State>) => [
      // @ts-expect-error a line has a count
      state.now.$eq({ item: "a" }),
      // @ts-expect-error c is no item
      state.lines.$eq([{ item: "c", count: 1 }]),
      // @ts-expect-error a list is no line
      state.now.$eq(state.lines),
      // @ts-expect-error a list has no order
      () => state.lines.$lt(state.more),
    ];
    expect(typed).toBeTypeOf("function");
  });

  it("is refused with a value that holds a place, which would never be read", () => {
    expect(() => reads(state => state.now.$eq({ item: "a", count: state.then.count } as never))).toThrow("state.now is compared with an object that holds a place, which is not read there: compare each part with its own $eq, or compare two places");
    expect(() => reads(state => state.now.$ne({ ...state.then } as never))).toThrow("is compared with an object that holds a place");
    expect(() => reads(state => state.lines.$eq([state.now] as never))).toThrow("is compared with a list that holds a place");
  });
});

describe("a condition inside an expression a law answers", () => {
  const machine = c.machine("law", { state: State, command: c.enum(["swap", "clear"]), initial: [start],
    update: (state, command) => c.choose(command.$eq("clear"), { state: { ...state, doc: { is: "none" } } }, { state: { ...state, now: { ...state.now, item: c.choose(state.now.item.$eq("a"), "b", "a") } } }) });
  it("is the boolean it holds as", () => {
    const laws = v.specifyMachine(machine, {
      invariants: [
        c.invariant<State>("one", state => c.matchValue(Doc, state.doc, { none: () => true, some: doc => doc.line.count.$eq(1) })),
        c.invariant<State>("bound", state => c.bind(Line, state.now, line => line.count.$lte(1).$and(line.count.$gte(1)))),
      ],
      transitions: [c.transition<State>("kept", (before, after) => c.matchValue(Doc, before.doc, { none: () => true, some: was => c.matchValue(Doc, after.doc, { none: () => true, some: is => was.line.$eq(is.line) }) }))],
      reaches: [v.reach<State>("b", state => c.matchValue(Doc, state.doc, { none: () => false, some: () => state.now.item.$eq("b") }))],
      terminal: state => c.matchValue(Doc, state.doc, { none: () => true, some: () => state.now.item.$eq("a") }),
    });
    expect(v.checkMachine(laws)).toMatchObject({ status: "held", reached: [{ status: "reached" }] });
    const broken = v.specifyMachine(machine, { invariants: [c.invariant<State>("never b", state => c.matchValue(Doc, state.doc, { none: () => true, some: () => state.now.item.$ne("b") }))] });
    expect(v.checkMachine(broken)).toMatchObject({ status: "broken", counterexample: { commands: ["swap"] } });
  });
});
