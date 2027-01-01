import { describe, expect, it } from "vitest";
import { Decimal } from "decimal.js";
import { textOf } from "../src/explain.js";
import { proveMachineWithLean } from "../src/lean-machine.js";
import { machineDocs } from "../src/machine-docs.js";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { each, effect, fields, keep, machine, same, set, specify } from "../src/plain.js";
import type { Given, Whole } from "../src/plain.js";

const State = c.object({ status: c.enum(["open", "paid", "shipped"]), count: c.int().min(0).max(3), note: c.object({ by: c.enum(["a", "b"]) }).optional() });
const Command = c.variants("type", { add: c.object({}), pay: c.object({ by: c.enum(["a", "b"]) }), ship: c.object({}) });
type State = c.Infer<typeof State>;
const start = { status: "open", count: 0 } as const;

const plain = (limit = 3) => machine("order", {
  state: State, command: Command, initial: [start],
  update: (state, command) => {
    switch (command.type) {
      case "add": return state.status === "open" && state.count < limit ? { state: { ...state, count: state.count + 1 } } : { refused: "not open, or full" };
      case "pay": return state.status === "open" && state.count > 0 ? { state: { ...state, status: "paid", note: { by: command.by } } } : { state };
      case "ship": return state.status === "paid" ? { effects: [effect("send", { ...state, status: "shipped" })] } : { state };
    }
  },
});
const terms = c.machine("order", {
  state: State, command: Command, initial: [start],
  update: ((state: any, command: any) => c.cond<any>([
    [command.type.$eq("add"), c.choose(c.and(state.status.$eq("open"), state.count.$lt(3)), { state: { ...state, count: c.arithmetic("add", state.count, 1) } }, { refused: "not open, or full" })],
    [c.and(command.type.$eq("pay"), state.status.$eq("open"), state.count.$gt(0)), { state: { status: "paid", count: state.count, note: { by: command.by } } }],
    [c.and(command.type.$eq("ship"), state.status.$eq("paid")), { effects: [c.effect("send", { ...state, status: "shipped" })] }],
  ], { state })) as never,
});

describe("a machine written with values", () => {
  it("reaches the states the same machine written with terms reaches", () => {
    const options = { invariants: [v.invariant<c.Infer<typeof State>>("paid has items", state => c.or(state.status.$eq("open"), state.count.$gt(0)))] };
    const a = v.checkMachine(specify(plain(), { invariants: { "paid has items": state => state.status === "open" || state.count > 0 } }));
    const b = v.checkMachine(v.specifyMachine(terms, options));
    expect([a.status, a.states, a.transitions]).toStrictEqual([b.status, b.states, b.transitions]);
    expect(a.status).toBe("held");
  });

  it("answers the shortest run to a broken law, and the reason a command is refused for", () => {
    const report = v.checkMachine(specify(plain(), { invariants: { "at most two": state => state.count <= 2 } }));
    expect(report.status === "broken" && report.counterexample.commands).toStrictEqual([{ type: "add" }, { type: "add" }, { type: "add" }]);
    expect(c.decideMachine(plain(), { status: "paid", count: 1 }, { type: "add" })).toStrictEqual({ accepted: false, reason: "not open, or full" });
  });

  it("holds a transition to what changed, and a terminal state", () => {
    const only = specify(plain(), { transitions: { "never fewer": (before, after) => after.count >= before.count }, terminal: state => state.status === "shipped" });
    expect(v.checkMachine(only).status).toBe("held");
  });

  it("holds commands to their preconditions, and finds the states that must be reached", () => {
    const only = (count: number) => specify(plain(), {
      reaches: { "is shipped": state => state.status === "shipped", "four of them": state => state.count === 4 },
      requires: { pay: (state, command) => state.status === "open" && state.count > count && (command.by === "a" || command.by === "b") },
    });
    const report = v.checkMachine(only(0));
    expect(report.reached?.map(goal => [goal.name, goal.status])).toStrictEqual([["is shipped", "reached"], ["four of them", "unreached"]]);
    const early = v.checkMachine(only(1));
    expect(early.status === "broken" && early.counterexample.commands).toStrictEqual([{ type: "add" }, { type: "pay", by: "a" }]);
    // @ts-expect-error no such command
    expect(() => specify(plain(), { requires: { cancel: () => true } })).toThrow("declares no command cancel");
  });

  it("runs, is simulated, replayed and interleaved as any machine", async () => {
    const spec = specify(plain(), { invariants: { "paid has items": state => state.status === "open" || state.count > 0 } });
    expect(v.simulateMachine(spec, { runs: 20 }).status).toBe("undetermined");
    let held: State = start;
    const replayed = await v.replayMachine(spec, { reset: state => { held = state; }, read: () => held,
      run: command => { const decided = c.runMachine(plain(), held, command); if (decided.steps[0]!.refused !== undefined) throw new Error("refused"); held = decided.state; } }, { faults: false });
    expect(replayed.status).toBe("passed");
    expect(v.checkInterleavings(spec, { copies: [{ type: "add" }, { type: "pay", by: "a" }] }).status).toBe("held");
  });

  it("refuses a law that answers no boolean, and a state changed in place", () => {
    expect(() => v.checkMachine(specify(plain(), { invariants: { odd: ((state: { note?: { by: string } }) => state.note?.by) as never } }))).toThrow("Invariant odd answers undefined, not true or false");
    const changing = machine("in place", { state: State, command: Command, initial: [start], update: state => { (state as { count: number }).count = 2; return { state }; } });
    const report = v.checkMachine(specify(changing, { invariants: { any: () => true } }));
    expect(report.status).toBe("broken");
    expect(report.status === "broken" && report.counterexample.reason).toContain("read only property 'count'");
  });

  it("draws the start from a schema of its own", () => {
    const drawn = machine("drawn", { state: State, command: Command,
      initialFrom: { schema: c.object({ size: c.int().min(0).max(5) }), where: ({ size }) => size > 1 && size < 4, state: ({ size }) => ({ status: "open", count: size }) },
      update: state => ({ state }) });
    const report = v.checkMachine(specify(drawn, {}));
    expect([report.status, report.states]).toStrictEqual(["held", 2]);
    const refused = machine("refused", { state: State, command: Command, initialFrom: { schema: c.object({ size: c.int().min(4).max(5) }), state: ({ size }) => ({ status: "open", count: size }) }, update: state => ({ state }) });
    expect(() => v.checkMachine(specify(refused, {}))).toThrow("Machine refused makes a start its state refuses: $.count");
  });

  it("reads a field that may be left out as one", () => {
    const Tables = fields(["A", "B"], c.object({ n: c.int() }).optional());
    const none: c.Infer<typeof Tables> = {};
    expect(Tables.parse(each(["A", "B"], name => name === "A" ? { n: 1 } : undefined))).toStrictEqual({ success: true, value: { A: { n: 1 } } });
    expect(Tables.parse(none).success).toBe(true);
  });

  it("is refused by what reads a model, and never read as one that holds nothing", async () => {
    const spec = specify(plain(), { invariants: { any: state => state.count >= 0 } });
    expect(() => v.toTla(spec)).toThrow("does not support native");
    for (const backend of ["auto", "smt", "lean"] as const) expect(await v.proveMachine(spec, { backend } as { backend: "lean" })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("nothing in it to prove") });
    expect(() => v.checkMachine(spec, { mutate: true })).toThrow("nothing in it to mutate");
    const sliced = v.checkMachine(spec, { slice: true } as never) as { slice?: { dropped: readonly string[] } };
    expect(sliced.slice?.dropped ?? []).toStrictEqual([]);
    const whole = v.checkMachine(spec), space = v.checkMachine(spec, { stateSpace: true });
    expect(space.states).toBe(whole.states);
    expect(space.stateSpace?.advice ?? []).toStrictEqual([]);
  });
});

describe("set and each over values", () => {
  it("answer booleans", () => {
    const Names = set(["X", "Y"]);
    expect(Names.isSubset(Names.of("X"), Names.of("X", "Y"))).toBe(true);
    expect(Names.isSubset(Names.of("X", "Y"), Names.of("X"))).toBe(false);
    expect(Names.members(Names.union(Names.of("X"), Names.of("Y")))).toStrictEqual(["X", "Y"]);
    expect(same(each(["a", "b"], name => name), { a: "a", b: "b" })).toBe(true);
    expect([same({ n: 1, note: undefined }, { n: 1 }), same([{ n: 1 }], [{ n: 2 }])]).toStrictEqual([true, false]);
  });

  it("refuses a next state written from scratch that leaves a field out", () => {
    const write = (state: Given<State>) => {
      const whole: Whole<Given<State>> = { ...keep(state, ["note"]), status: "paid", count: state.count };
      // @ts-expect-error count is neither kept nor written
      const required: Given<State> = { ...keep(state, ["note"]), status: "paid" };
      // @ts-expect-error note may be absent, and is neither kept nor written
      const optional: Whole<Given<State>> = { ...keep(state, ["count"]), status: "paid" };
      // @ts-expect-error a state has no such field
      keep(state, ["total"]);
      return [whole, required, optional];
    };
    expect(write({ status: "open", count: 1, note: { by: "a" } })).toStrictEqual([
      { status: "paid", count: 1, note: { by: "a" } }, { status: "paid", note: { by: "a" } }, { status: "paid", count: 1 },
    ]);
    expect(write({ status: "open", count: 1 })[0]).toStrictEqual({ status: "paid", count: 1 });
  });
});

describe("what a review found", () => {
  const Dated = c.object({ at: c.jsDate(), n: c.int().min(0).max(2) });
  const Go = c.variants("type", { go: c.object({}) });
  const counting = (update: (state: { readonly n: number }) => unknown) => machine("m", { state: c.object({ n: c.int().min(0).max(2) }), command: Go, initial: [{ n: 0 }], update: update as never });

  it("keeps a Date of the state from being changed in place", () => {
    const dated = machine("dated", { state: Dated, command: Go, initial: [{ at: new Date(1000), n: 0 }], update: state => {
      if (state.n >= 1) return { state };
      state.at.setTime(0);
      return { state: { ...state, n: state.n + 1 } };
    } });
    const report = v.checkMachine(specify(dated, { transitions: { "never back": (before, after) => after.at.getTime() >= before.at.getTime() } }));
    expect(report.status).toBe("broken");
    expect(JSON.stringify(report)).toContain("not changed in place (setTime)");
  });

  it("refuses an answer of two forms, which would drop one of them without a word", () => {
    for (const answer of [{ state: { n: 1 }, refused: "no" }, { state: { n: 1 }, effects: [] }, { refused: "no", commands: [] }]) expect(() => c.runMachine(counting(() => answer), { n: 0 }, { type: "go" })).toThrow(/together|emits commands/);
    // @ts-expect-error a command is refused or answered with a state
    machine("m", { state: Dated, command: Go, initial: [{ at: new Date(0), n: 0 }], update: state => ({ state, refused: "no" }) });
  });

  it("takes the next state written from scratch, a field of none written as undefined", () => {
    const whole = (state: Given<State>): Whole<Given<State>> => ({ ...keep(state, ["count", "note"]), status: "paid" });
    const paid = machine("paid", { state: State, command: Command, initial: [start], update: (state, command) => command.type === "pay" ? { state: whole(state) } : command.type === "add" ? { effects: [effect("x", { ...state, note: undefined })] } : { state } });
    expect(c.runMachine(paid, start, { type: "pay", by: "a" }).state).toStrictEqual({ status: "paid", count: 0 });
    const names: ("count" | "note" | "status")[] = [];
    // @ts-expect-error a list of names told only as it runs keeps what it names, which may be nothing
    const loose = (state: Given<State>): Whole<Given<State>> => keep(state, names);
    // @ts-expect-error a name that may be either of two keeps one of them
    const either = (state: Given<State>, name: "count" | "note"): Whole<Given<State>> => ({ ...keep(state, [name]), status: "paid" });
    void loose; void either;
  });

  it("takes an option of an effect written as undefined as one left out", () => {
    const sent = machine("sent", { state: c.object({ n: c.int().min(0).max(3) }), command: Go, initial: [{ n: 0 }], update: state => ({ effects: [effect("x", { n: 1 }, { failure: state.n > 2 ? { n: 2 } : undefined })] }) });
    expect(v.runMachineOutcomes(sent, { n: 0 }, { type: "go" }).map(one => one.result?.state)).toStrictEqual([{ n: 1 }, { n: 0 }]);
  });

  it("hands a Decimal over as one", () => {
    const Priced = c.object({ price: c.decimal(2) });
    const dearer = (state: Given<c.Infer<typeof Priced>>): boolean => state.price.plus(state.price).gt(state.price);
    expect(dearer({ price: new Decimal(1) })).toBe(true);
  });

  it("keeps the digits of a Decimal of the state from being changed in place", () => {
    const priced = machine("priced", { state: c.object({ price: c.decimal(2) }), command: Go, initial: [{ price: new Decimal(1) }], update: state => { (state.price as unknown as { d: number[] }).d[0] = 2; return { state }; } });
    expect(() => c.runMachine(priced, { price: new Decimal(1) }, { type: "go" })).toThrow("read only");
  });

  it("makes a start of a drawn value that is left out", () => {
    const drawn = specify(machine("drawn", { state: c.object({ n: c.int() }), command: Go, initialFrom: { schema: c.int().optional(), where: value => value === undefined, state: () => ({ n: 7 }) }, update: state => ({ state }) }), { invariants: { "n is 7": state => state.n === 7 } });
    expect(v.simulateMachine(drawn, { runs: 5, steps: 2 }).reason).toContain("no violation");
  });

  it("counts a command nothing came of as one the machine did not take", () => {
    const Put = c.variants("type", { put: c.object({ x: c.int() }) });
    const idle = machine("idle", { state: c.object({ n: c.int().min(0).max(2) }), command: Put, initial: [{ n: 0 }], update: state => ({ state }) });
    const report = v.simulateMachine(specify(idle, {}), { runs: 5, steps: 5 });
    expect(report.tried?.commands.put).toMatchObject({ accepted: 0 });
    expect(report.reason).toContain("no run had the machine take put");
  });

  it("refuses a start the function made nothing of, and says in the document that the starts are made", () => {
    const made = (state: (drawn: { readonly k: number }) => unknown) => specify(machine("made", { state: c.object({ n: c.int().min(0).max(3) }), command: Go, initialFrom: { schema: c.object({ k: c.int().min(0).max(3) }), state: state as never }, update: state => ({ state }) }), {});
    expect(() => v.checkMachine(made(drawn => drawn.k < 3 ? { n: drawn.k } : undefined))).toThrow("initialFrom.state answers no state");
    expect(machineDocs(made(drawn => ({ n: drawn.k })))).toContain("made by a function of the values drawn");
  });

  it("says a law that is a function is not printed, and is not proved by Lean", async () => {
    const laws = specify(terms, { invariants: { ok: state => state.count <= 3 } });
    expect(textOf(laws.invariants[0]!.holds)).toBe("a model expression");
    expect((await proveMachineWithLean(laws, { lean: "false" } as never)).status).toBe("undetermined");
  });
});
