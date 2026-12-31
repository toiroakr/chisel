import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { abstracts, checkMachine, checkRefinement, invariant, specifyMachine } from "../src/verification.js";

const State = c.object({ n: c.int().min(0).max(3), big: c.boolean(), seen: c.array(c.boolean()).max(2), note: c.int().optional() });
type State = c.Infer<typeof State>;
type S = c.TermOf<State>;
const Command = c.enum(["go"]);
const start = { n: 0, big: false, seen: [] };

describe("a condition written into a boolean field", () => {
  it("is a template of the field, alone, in a list, chosen and bound", () => {
    const flags = (state: S): c.Template<{ big: boolean; seen: readonly boolean[] }> => ({ big: state.n.$gte(2), seen: [state.n.$eq(0), c.or(state.big, state.n.$eq(1))] });
    const chosen = (state: S): c.Template<State> => c.choose(state.big, state, { n: state.n, big: c.not(state.big), seen: [state.n.$gte(1)] });
    const cond = (state: S): c.Template<State> => c.cond([[state.big, state]], { n: 3, big: state.n.$eq(2), seen: [] });
    const run = (write: (state: S) => c.Template<State>, state: State) =>
      c.runMachine(c.machine("written", { state: State, command: Command, initial: [start], update: s => c.bind(State, write(s), next => ({ state: next })) }), state, "go").state;
    expect(run(state => ({ n: state.n, ...flags(state) as { big: c.Template<boolean>; seen: c.Template<readonly boolean[]> } }) as c.Template<State>, { n: 1, big: false, seen: [] })).toStrictEqual({ n: 1, big: false, seen: [false, true] });
    expect(run(chosen, { n: 1, big: false, seen: [] })).toStrictEqual({ n: 1, big: true, seen: [true] });
    expect(run(cond, { n: 2, big: false, seen: [] })).toStrictEqual({ n: 3, big: true, seen: [] });
  });

  it("is refused where the field is no boolean", () => {
    // @ts-expect-error a condition is no number
    const wrong = (state: S): c.Template<{ n: number }> => ({ n: state.n.$eq(1) });
    expect(wrong).toBeTypeOf("function");
  });

  it("is read by a behavior's model and by the proof of what it answers", async () => {
    const Input = c.variants("type", { order: c.object({ total: c.int().min(0).max(100) }) });
    const Result = c.variants("is", { priced: c.object({ total: c.int(), free: c.boolean() }) });
    const price = c.behavior("price", { input: Input, result: Result, effects: c.variants("type", {}),
      ensures: clause => [clause.always("free from 50", (input, result) => c.iff(result.free, input.total.$gte(50)))] });
    const priced = c.implement(price, { cases: { order: c.model("price", input => ({ result: { is: "priced", total: input.total, free: input.total.$gte(50) }, effects: [] })) }, controls: {} });
    expect(await c.perform(priced, { type: "order", total: 50 })).toStrictEqual({ result: { is: "priced", total: 50, free: true }, effects: [] });
    expect(c.verify(priced).status).toBe("verified");
  });

  it("is derived for a starting state, and written by an effect", () => {
    const machine = c.machine("derived", {
      state: c.object({ n: c.int().min(0).max(3), big: c.boolean() }), command: Command,
      initialFrom: { schema: c.object({ n: c.int().min(0).max(3), big: c.boolean() }), derive: { big: drawn => drawn.n.$gte(2) } },
      update: state => ({ effects: [c.effect("send", { n: 0, big: state.n.$eq(9) })] }),
    });
    const report = checkMachine(specifyMachine(machine, { invariants: [invariant<{ n: number; big: boolean }>("big from 2", s => c.iff(s.big, s.n.$gte(2)))] }));
    expect([report.status, report.states]).toStrictEqual(["held", 4]);
  });
});

describe("the map of a refinement", () => {
  it("writes a condition of the detailed state into a field of the coarse one", () => {
    const counter = c.machine("counter", { state: c.object({ n: c.int().min(0).max(2) }), command: Command, initial: [{ n: 0 }], update: s => ({ state: { n: c.choose(s.n.$lt(2), s.n.$plus(1), s.n) } }) });
    const lamp = c.machine("lamp", { state: c.object({ full: c.boolean() }), command: Command, initial: [{ full: false }], update: _s => ({ state: { full: true } }) });
    const report = checkRefinement(abstracts("full at 2", counter, lamp, { map: s => ({ full: s.n.$eq(2) }) }));
    expect(report.status).toBe("held");
  });
});

describe("a helper that returns one branch of an update", () => {
  it("binds a value, leaves out an optional field and refuses, under the type the update answers", () => {
    type Next = c.WrittenUpdate<State, "go">;
    const bound = (state: S): Next => c.bind(c.int(), state.n.$plus(1), n => ({ state: { ...state, n, big: n.$gte(2) } }));
    const without = (state: S): Next => c.bind(c.int(), 3, n => ({ state: { n, big: state.big, seen: state.seen } }));
    const emitting = (state: S): Next => c.bind(c.int(), 1, n => ({ state: { ...state, n }, commands: ["go"] }));
    const nested = (state: S): Next => c.choose(state.n.$lt(3), bound(state), { refused: "full" });
    // @ts-expect-error a value the field does not take
    const wrong = (state: S): Next => c.bind(c.int(), 1, n => ({ state: { ...state, n, big: n } }));
    // @ts-expect-error a command there is none of
    const stray = (state: S): Next => c.bind(c.int(), 1, n => ({ state: { ...state, n }, commands: ["stop"] }));
    const run = (update: (state: S) => Next, state: State) => c.runMachine(c.machine("helper", { state: State, command: Command, initial: [start], update: s => update(s) }), state, "go");
    expect(run(bound, { n: 1, big: false, seen: [] }).state).toStrictEqual({ n: 2, big: true, seen: [] });
    expect(run(without, { n: 1, big: true, seen: [], note: 4 }).state).toStrictEqual({ n: 3, big: true, seen: [] });
    expect(run(nested, { n: 3, big: true, seen: [] }).steps[0]?.refused).toBe("full");
    // The same field written wrong in a template that is no update: a spread term is an object like any other, each of its fields held to its type.
    // @ts-expect-error a value the field does not take
    const plain = (state: S): c.Template<{ state: State }> => c.bind(c.int(), 1, n => ({ state: { ...state, n, big: 3 } }));
    expect([wrong, stray, emitting, plain]).toHaveLength(4);
  });

  it("reads a field by its own type whatever it is named", () => {
    const read = (state: c.TermOf<{ place: string }>) => {
      // @ts-expect-error a string is not compared with a number
      return state.place.$eq(123);
    };
    expect(read).toBeTypeOf("function");
  });
});
