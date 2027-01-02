import { describe, expect, expectTypeOf, it } from "vitest";
import * as c from "../src/runtime.js";
import * as p from "../src/plain.js";
import { terms } from "../src/lift.js";
import { machineDocs } from "../src/machine-docs.js";
import { explainMachine } from "../src/explain.js";
import { checkInterleavings, checkMachine, checkMachineTla, invariant, proveMachine, replayMachine, simulateMachine, specifyMachine } from "../src/verification.js";

// A gift card: what it is charged and refunded is recorded, each with the two sides it is booked on.
const Entry = c.object({ account: c.enum(["cash", "owed", "sales"]), amount: c.int().min(-3).max(3) });
const Recorded = c.variants("type", {
  charged: c.object({ entries: c.array(Entry) }),
  spent: c.object({ amount: c.int().min(1).max(3), entries: c.array(Entry) }),
});
const State = c.object({ charged: c.boolean(), left: c.int().min(0).max(3) });
const Command = c.variants("op", { charge: c.object({}), spend: c.object({ amount: c.int().min(1).max(3) }), look: c.object({}) });
type State = c.Infer<typeof State>;
type Command = c.Infer<typeof Command>;
type Recorded = c.Infer<typeof Recorded>;
const start: State = { charged: false, left: 0 };

const card = (wrong: { readonly unbalanced?: boolean; readonly unrecorded?: boolean; readonly outside?: boolean } = {}) => c.machine("card", {
  state: State, command: Command, event: Recorded, initial: [start],
  update: (state, command) => c.matchValue(Command, command, {
    charge: (): c.WrittenUpdate<State, Command, Recorded> => c.choose(state.charged, { refused: "already charged" },
      { state: { charged: true, left: 3 }, events: [{ type: "charged", entries: [{ account: "cash", amount: 3 }, { account: "owed", amount: -3 }] }] }),
    spend: ({ amount }): c.WrittenUpdate<State, Command, Recorded> => c.choose(state.left.$gte(amount), {
      state: { ...state, left: c.arithmetic("subtract", state.left, amount) },
      events: wrong.unrecorded ? [] : [{ type: "spent", amount: wrong.outside ? c.arithmetic("add", amount, 1) : amount,
        entries: [{ account: "owed", amount }, { account: "sales", amount: wrong.unbalanced ? c.arithmetic("subtract", 1, amount) : c.arithmetic("subtract", 0, amount) }] }],
    }, { refused: "too little is left" }),
    look: (): c.WrittenUpdate<State, Command, Recorded> => ({ state }),
  }),
});
const Sum = c.int().min(-9).max(9);
const specify = (machine: ReturnType<typeof card>) => specifyMachine(machine, {
  invariants: [invariant<State>("never below nothing", state => state.left.$gte(0))],
  events: {
    "the entries balance": ({ events }) => c.bind(Sum, c.fold(Recorded, Sum, events, 0, (sum, event) => c.fold(Entry, Sum, event.entries, sum, (of, entry) => c.arithmetic("add", of, entry.amount))), sum => sum.$eq(0)),
    "the events rebuild the state": ({ before, after, events }) => c.bind(State, c.fold(Recorded, State, events, before, (state, event) => c.matchValue(Recorded, event, {
      charged: (): c.Template<State> => ({ charged: true, left: 3 }),
      spent: ({ amount }): c.Template<State> => ({ ...state, left: c.arithmetic("subtract", state.left, amount) }),
    })), rebuilt => rebuilt.$eq(after)),
  },
});
const rebuilds = (machine: ReturnType<typeof card>) => { const whole = specify(machine); return { ...whole, events: whole.events!.slice(1) }; };

describe("the events a machine records", () => {
  it("answers them with the state to write", () => {
    const decided = c.decideMachine(card(), { charged: true, left: 3 }, { op: "spend", amount: 2 });
    expect(decided).toMatchObject({ accepted: true, state: { charged: true, left: 1 },
      events: [{ type: "spent", amount: 2, entries: [{ account: "owed", amount: 2 }, { account: "sales", amount: -2 }] }] });
    if (decided.accepted) expectTypeOf(decided.events).toEqualTypeOf<readonly Recorded[]>();
    expect(c.decideMachine(card(), start, { op: "look" })).toMatchObject({ accepted: true, events: [] });
    expect(c.decideMachine(card(), start, { op: "spend", amount: 1 })).toStrictEqual({ accepted: false, reason: "too little is left" });
  });

  it("keeps them out of the update the analyses read", () => {
    const silent = c.machine("silent", { state: State, command: Command, initial: [start], update: (state, _command) => ({ state }) });
    expect(silent).not.toHaveProperty("recording");
    expect(c.runMachine({ ...card(), recording: undefined }, start, { op: "charge" }).steps[0]).toStrictEqual({ command: { op: "charge" }, before: start, after: { charged: true, left: 3 } });
  });
  it("holds the laws of the events at every step", () => {
    const report = checkMachine(specify(card()));
    expect(report).toMatchObject({ status: "held", states: 5 });
    const unbalanced = checkMachine(specify(card({ unbalanced: true })));
    expect(unbalanced.status).toBe("broken");
    expect(unbalanced.counterexample!.commands).toStrictEqual([{ op: "charge" }, { op: "spend", amount: 1 }]);
    expect(unbalanced.counterexample!.reason).toBe('Event law the entries balance failed at spend, which recorded [{"type":"spent","amount":1,"entries":[{"account":"owed","amount":1},{"account":"sales","amount":0}]}]');
    expect(checkMachine(specify(card({ unrecorded: true }))).counterexample!.reason).toBe("Event law the events rebuild the state failed at spend, which recorded nothing");
    expect(simulateMachine(specify(card({ unrecorded: true })), { runs: 50 }).reason).toContain("the events rebuild the state");
  });

  it("refuses an event its schema refuses, with the commands that lead to it", () => {
    const report = checkMachine(specifyMachine(card({ outside: true })));
    expect(report).toMatchObject({ status: "broken", counterexample: { commands: [{ op: "charge" }, { op: "spend", amount: 3 }] } });
    expect(report.counterexample!.reason).toContain("Event 1: $.amount");
  });

  // Columns keep the search off the compiled steps, so the two reports are of the two paths. The state each law is broken at is known already in some, which the compiled steps alone would pass over.
  it.each([["held", {}], ["unbalanced", { unbalanced: true }], ["unrecorded", { unrecorded: true }], ["outside", { outside: true }]])("is searched alike by the compiled steps: %s", (_name, wrong) => {
    for (const counterexamples of ["first", "each law", "each state"] as const) {
      const { matrix: _matrix, ...run } = checkMachine({ ...specify(card(wrong)), columns: ["left"] }, { counterexamples });
      expect(checkMachine(specify(card(wrong)), { counterexamples })).toStrictEqual(run);
    }
  });

  it("asks the laws of a command that leaves the state as it is", () => {
    const toggle = c.machine("note", { state: c.enum(["on"]), command: c.enum(["write"]), event: c.enum(["wrote"]), initial: ["on"], update: (state, _command) => ({ state, events: ["wrote"] }) });
    expect(checkMachine(specifyMachine(toggle, { events: { "nothing is recorded for nothing": ({ before, after, events }) => c.or(after.$ne(before), events.$length().$eq(0)) } }))).toMatchObject({ status: "broken", counterexample: { commands: ["write"] } });
  });

  it("changes a guard for the state and the events at once", () => {
    const whole = rebuilds(card()), report = checkMachine(whole, { mutate: true });
    expect(report.status).toBe("held");
    expect(report.mutants!.length).toBeGreaterThan(2);
    const silent = checkMachine({ ...whole, events: [] }, { mutate: true });
    expect(silent.mutants!.map(mutant => mutant.description)).toStrictEqual(report.mutants!.map(mutant => mutant.description));
    expect(report.mutants!.some(mutant => mutant.reason?.includes("rebuild"))).toBe(false);
  });

  it("changes a guard written in an event alone", () => {
    const counted = c.machine("counted", { state: c.int().min(0).max(2), command: c.enum(["go"]), event: c.enum(["first", "again"]), initial: [0],
      update: (state, _command) => c.choose(state.$eq(2), { refused: "done" }, { state: state.$plus(1), events: [c.choose(state.$eq(0), "first", "again")] }) as never });
    const told = specifyMachine(counted, { events: { "the first is told": ({ before, events }) => c.implies(before.$eq(0), events.$all(event => event.$eq("first"))) } });
    expect(checkMachine(told, { mutate: true }).mutants).toContainEqual(expect.objectContaining({ description: "change guard: $.state == 0 → == becomes !=", status: "killed", reason: expect.stringContaining("the first is told") }));
    // The states are the same, so only the events tell the change.
    expect(checkMachine({ ...told, events: [] }, { mutate: true }).mutants).toContainEqual(expect.objectContaining({ description: "change guard: $.state == 0 → == becomes !=", status: "gap" }));
  });

  it("replaces a mutation site written in an event", () => {
    const sited = c.machine("sited", { state: c.boolean(), command: c.enum(["go"]), event: c.object({ what: c.enum(["went", "stayed"]) }), initial: [false],
      update: (state, _command) => c.choose(state, { refused: "gone" }, { state: true, events: [c.mutationSite("told", { what: "went" })] } as never) });
    const specification = specifyMachine(sited, { events: { "going is told": ({ events }) => events.$all(event => event.what.$eq("went")) } });
    expect(checkMachine(specification, { mutants: { "told wrong": { told: { what: "stayed" } } } })).toMatchObject({ status: "held", mutants: [{ description: "told wrong", status: "killed" }] });
  });

  it("calls no changed machine that records something a refusal", () => {
    const found = checkMachine(specifyMachine(c.machine("switch", {
      state: c.boolean(), command: c.literal("go"), event: c.string(), initial: [false],
      update: (state, _command) => c.choose(state, { state, events: ["x"] }, { refused: "no" }),
    }), { events: { "nothing is recorded": ({ events }) => events.$length().$eq(0) } }), { mutate: true });
    const steps = (found.mutants ?? []).flatMap(mutant => mutant.counterexample?.steps ?? []);
    expect(steps.some(step => step.events !== undefined)).toBe(true);
    expect(steps.filter(step => step.events !== undefined && step.refused !== undefined)).toStrictEqual([]);
  });

  it("reports an event schema that throws as a broken run", () => {
    const Throwing = { ...c.string(), parse: () => { throw new Error("no reading"); } } as unknown as c.Schema<string>;
    const found = checkMachine(specifyMachine(c.machine("throws", {
      state: c.boolean(), command: c.literal("go"), event: Throwing, initial: [false], update: (state, _command) => ({ state, events: ["x"] }),
    })));
    expect(found.status).toBe("broken");
  });

  it("joins the events of the commands a command emits", () => {
    const chain = c.machine("chain", { state: c.int().min(0).max(2), command: c.enum(["first", "second"]), event: c.enum(["a", "b"]), initial: [0],
      update: (_state, command) => c.choose(command.$eq("first"), { state: 1, commands: ["second"], events: ["a"] }, { state: 2, events: ["b"] }) });
    const decided = c.decideMachine(chain, 0, "first");
    expect(decided).toMatchObject({ accepted: true, state: 2, events: ["a", "b"] });
    expect(checkMachine(specifyMachine(chain, { events: { one: ({ events }) => events.$length().$eq(1) } })).status).toBe("held");
  });

  it("refuses what it cannot record", () => {
    const written = (event: unknown, update: unknown) => () => c.machine("odd", { state: c.boolean(), command: c.enum(["go"]), ...(event === undefined ? {} : { event }), initial: [false], update: () => update } as never);
    expect(written(undefined, { state: true, events: ["a"] })).toThrow("Machine odd writes events but declares no event");
    expect(written(c.enum(["a"]), { effects: [], events: ["a"] })).toThrow("events are written beside a state only");
    expect(written(c.enum(["a"]), { refused: "no", events: ["a"] })).toThrow("writes events beside it");
    const silent = c.machine("silent", { state: c.boolean(), command: c.enum(["go"]), initial: [false], update: (state, _command) => ({ state }) });
    expect(() => specifyMachine(silent, { events: { any: () => true } })).toThrow("declares no event, so law any has none to read");
  });

  it("types a law by the machine, the fields of each case of an event and of a command included", () => {
    const specification = specifyMachine(card(), { events: {
      "what is spent is what was asked": ({ command, events }) => events.$all(event => c.or(event.type.$ne("spent"), event.amount.$eq(command.amount))),
      "only what is spent is booked as a sale": ({ events }) => events.$all(event => c.or(event.type.$eq("spent"), event.entries.$all(entry => entry.account.$ne("sales")))),
    } });
    expect(checkMachine(specification).status).toBe("held");
    // @ts-expect-error a field no event has
    expect(() => specifyMachine(card(), { events: { wrong: ({ events }) => events.$all(event => event.price.$eq(1)) } })).not.toThrow();
  });

  it("is told apart from a law a prover or a translation reads", async () => {
    const specification = specify(card());
    await expect(checkMachineTla(specification)).rejects.toThrow("{ ...specification, events: [] }");
    await expect(proveMachine(specification)).rejects.toThrow("declares laws of the events it records");
    expect(() => checkInterleavings(specification, { copies: [{ op: "charge" }] })).toThrow("which only checkMachine and simulateMachine read");
    expect(checkInterleavings({ ...specification, events: [] }, { copies: [{ op: "charge" }] }).status).toBe("held");
  });

  it("is listed in the docs and in an explanation", () => {
    const docs = machineDocs(specify(card()) as never);
    expect(docs).toContain("## Events");
    expect(docs).toContain("## Event laws");
    const specification = specify(card());
    expect(explainMachine(specification, checkMachine(specification)).claims.find(claim => claim.name === "the entries balance")).toMatchObject({ kind: "event", evidence: "exhausted" });
  });

  it("holds code to the events through what it answers", async () => {
    const code = (wrong: boolean) => {
      let state = start;
      return { reset: (from: State) => { state = from; }, read: () => state, run: (command: Command) => {
        const decided = c.decideMachine(card(), state, command);
        if (!decided.accepted) throw new Error(decided.reason);
        state = decided.state;
        return wrong ? [] : decided.events;
      } };
    };
    const answers = { answers: ({ events }: { events?: readonly unknown[] }) => events };
    expect(await replayMachine(card(), code(false), answers)).toMatchObject({ status: "passed" });
    expect((await replayMachine(card(), code(true), answers)).failure!.reason).toContain("run answers []");
  });
});

describe("the events of a machine written with functions", () => {
  const plain = (wrong = false) => p.machine("card", {
    state: State, command: Command, event: Recorded, initial: [start],
    update: (state, command) => {
      if (command.op === "charge") return state.charged ? { refused: "already charged" } : { state: { charged: true, left: 3 }, events: [{ type: "charged", entries: [{ account: "cash", amount: 3 }, { account: "owed", amount: -3 }] }] };
      if (command.op === "look") return { state };
      if (state.left < command.amount) return { refused: "too little is left" };
      return { state: { ...state, left: state.left - command.amount }, events: [{ type: "spent", amount: wrong ? 1 : command.amount, entries: [{ account: "owed", amount: command.amount }, { account: "sales", amount: -command.amount }] }] };
    },
  });
  const specified = (wrong = false) => p.specify(plain(wrong), {
    invariants: { "never below nothing": state => state.left >= 0 },
    events: {
      "what is spent leaves the card": ({ before, after, events }) => events.every(event => event.type !== "spent" || after.left === before.left - event.amount),
      "what changes is recorded": ({ before, after, events }) => events.length > 0 || p.same(before, after),
    },
  });

  it("are decided and checked as those of terms are", () => {
    for (const op of [{ op: "charge" }, { op: "spend", amount: 2 }] as const) for (const from of [start, { charged: true, left: 2 }]) expect(c.decideMachine(plain(), from, op)).toStrictEqual(c.decideMachine(card(), from, op));
    expect(checkMachine(specified())).toMatchObject({ status: "held", states: 5 });
    expect(checkMachine(specified(true))).toMatchObject({ status: "broken", counterexample: { commands: [{ op: "charge" }, { op: "spend", amount: 2 }] } });
  });

  it("are read as terms", () => {
    const { specification } = terms(specified());
    expectTypeOf(specification.machine.event).toEqualTypeOf(specified().machine.event);
    expect(checkMachine(specification)).toMatchObject({ status: "held", states: 5 });
    expect(specification.events!.map(law => law.name)).toStrictEqual(["what is spent leaves the card", "what changes is recorded"]);
    expect(c.decideMachine(specification.machine, { charged: true, left: 2 }, { op: "spend", amount: 2 })).toStrictEqual(c.decideMachine(card(), { charged: true, left: 2 }, { op: "spend", amount: 2 }));
    expect(checkMachine(terms(specified(true)).specification).counterexample!.reason).toContain("what is spent leaves the card");
  });
});
