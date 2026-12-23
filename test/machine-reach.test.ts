import { describe, expect, it, vi } from "vitest";
import * as world from "../src/world.js";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { EvaluationLimit } from "../src/exact.js";

const Flags = c.object({ a: c.boolean(), b: c.boolean(), c: c.boolean() });
const Set = c.variants("type", { setA: c.object({}), setB: c.object({}), setC: c.object({}) });
type FlagState = c.Infer<typeof Flags>;
type SetCommand = c.Infer<typeof Set>;
const none: FlagState = { a: false, b: false, c: false };

const flags = c.machine("flags", {
  state: Flags, command: Set, initial: [none],
  update: (state, command) => c.matchValue(Set, command, {
    setA: () => ({ state: { ...state, a: true } }),
    setB: () => ({ state: { ...state, b: true } }),
    setC: () => ({ state: { ...state, c: true } }),
  }),
});

// The code is wrong in two places: setB is lost once a is set, and setC always throws.
function wrongTwice() {
  let state = none;
  const sequences: string[][] = [];
  const subject: v.MachineSubject<FlagState, SetCommand> = {
    reset: start => { state = start; sequences.push([]); },
    run: command => {
      sequences.at(-1)!.push(command.type);
      if (command.type === "setC") throw new Error("setC is not written yet");
      if (command.type === "setA") state = { ...state, a: true };
      else if (!state.a) state = { ...state, b: true };
    },
    read: () => state,
  };
  return { subject, sequences };
}

const lastOf = (failure: v.ReplayFailure<FlagState, SetCommand>) => failure.steps.map(step => step.command.type).join(" ");

describe("replayMachine past the first disagreement", () => {
  it("ends at the first disagreement unless told to go on", async () => {
    const { subject, sequences } = wrongTwice();
    const report = await v.replayMachine(flags, subject);
    expect(report.status).toBe("failed");
    expect(report.replayed).toBe(3);
    expect(sequences).toStrictEqual([["setA"], ["setB"], ["setC"]]);
    expect(Object.keys(report).sort()).toStrictEqual(["failure", "replayed", "states", "status"]);
    expect(report.failure!.reason).toBe('setC threw "setC is not written yet" although the machine runs it');
  });

  it("lists every disagreement with maxFailures, each at another step of the machine", async () => {
    const { subject, sequences } = wrongTwice();
    const report = await v.replayMachine(flags, subject, { maxFailures: 10 });
    expect(report.status).toBe("failed");
    if (report.status !== "failed") return;
    expect(report.failures!.map(lastOf)).toStrictEqual(["setC", "setA setB", "setA setC", "setB setC", "setB setA setC"]);
    expect(report.failure).toBe(report.failures![0]);
    expect(report.failures![1]!.reason).toBe('After setA, setB the machine reaches {"a":true,"b":true,"c":false} but the subject reads {"a":true,"b":false,"c":false}');
    // a and b set is reached through setB then setA, which the code agrees with, so it is replayed from; no state with c set is
    expect(report.states).toBe(4);
    expect(report.unreplayed).toBe(4);
    expect(report.replayed).toBe(12);
    // nothing was replayed through a step the code disagreed at
    expect(sequences.some(sequence => sequence.indexOf("setC") !== -1 && sequence.indexOf("setC") < sequence.length - 1)).toBe(false);
    expect(sequences.some(sequence => sequence.join(" ").startsWith("setA setB "))).toBe(false);
  });

  it("stops at maxFailures", async () => {
    const report = await v.replayMachine(flags, wrongTwice().subject, { maxFailures: 2 });
    expect(report.failures!.map(lastOf)).toStrictEqual(["setC", "setA setB"]);
    expect(report.replayed).toBe(5);
  });

  it("reports a replay that agrees as it did, with or without maxFailures", async () => {
    let state = none;
    const subject: v.MachineSubject<FlagState, SetCommand> = {
      reset: start => { state = start; },
      run: command => { state = { ...state, [command.type === "setA" ? "a" : command.type === "setB" ? "b" : "c"]: true }; },
      read: () => state,
    };
    expect(await v.replayMachine(flags, subject, { maxFailures: 5 })).toStrictEqual(await v.replayMachine(flags, subject));
    expect(await v.replayMachine(flags, subject)).toStrictEqual({ status: "passed", replayed: 24, states: 8 });
  });

  it("says, with a failure, that a limit cut the replay", async () => {
    const report = await v.replayMachine(flags, wrongTwice().subject, { maxFailures: 10, maxReplays: 6 });
    expect(report).toMatchObject({ status: "failed", replayed: 6, reason: "Reached maxReplays (6) before replaying every sequence" });
    expect(report.failures!.map(lastOf)).toStrictEqual(["setC", "setA setB", "setA setC"]);
  });

  it("goes on to the next trace", async () => {
    const trace = (...commands: SetCommand["type"][]) => {
      let state: FlagState = none;
      return { states: [none as Record<string, unknown>, ...commands.map(type => {
        state = { ...state, [type === "setA" ? "a" : type === "setB" ? "b" : "c"]: true };
        return { ...state, "mbt::actionTaken": type, "mbt::nondetPicks": {} };
      })] };
    };
    const traces = [trace("setA", "setB"), trace("setB", "setA"), trace("setC")];
    const first = await v.replayMachine(flags, wrongTwice().subject, { traces });
    expect(first).toMatchObject({ status: "failed", replayed: 1, failure: { trace: 0 } });
    expect("failures" in first).toBe(false);
    const all = await v.replayMachine(flags, wrongTwice().subject, { traces, maxFailures: 5 });
    expect(all).toMatchObject({ status: "failed", replayed: 3 });
    expect(all.failures!.map(failure => failure.trace)).toStrictEqual([0, 2]);
  });

  it("refuses a limit that is no positive integer", async () => {
    await expect(v.replayMachine(flags, wrongTwice().subject, { maxFailures: 0 })).rejects.toThrow("maxFailures must be a positive safe integer");
  });
});

describe("replayMachine with steps left out", () => {
  it("leaves out the steps where answers false for, and the states only they lead to", async () => {
    const { subject, sequences } = wrongTwice();
    const report = await v.replayMachine(flags, subject, { maxFailures: 10, where: ({ command }) => command.type !== "setC" });
    expect(report.failures!.map(lastOf)).toStrictEqual(["setA setB"]);
    expect(report).toMatchObject({ states: 4, leftOut: 4, unreplayed: 0 });
    expect(sequences.flat()).not.toContain("setC");
  });

  it("passes once every known disagreement is left out, and says how many steps that was", async () => {
    const report = await v.replayMachine(flags, wrongTwice().subject, {
      where: ({ state, command }) => command.type !== "setC" && !(state.a && command.type === "setB"),
    });
    expect(report).toStrictEqual({ status: "passed", replayed: 6, states: 4, leftOut: 6 });
  });

  it("leaves a goal undetermined that a step left out may have entered", async () => {
    const goal = v.specifyMachine(flags, { reaches: [v.reach<FlagState>("c is set", state => state.c.$eq(true))] });
    const report = await v.replayMachine(goal, wrongTwice().subject, { where: ({ command }) => command.type === "setA" });
    expect(report).toMatchObject({ status: "passed", leftOut: 4, reached: [{ name: "c is set", status: "undetermined" }] });
  });

  it("is not used with traces", async () => {
    await expect(v.replayMachine(flags, wrongTwice().subject, { traces: [], where: () => true })).rejects.toThrow("where is not used with traces, which say themselves what is replayed");
    await expect(v.replayMachine(flags, wrongTwice().subject, { where: "setA" as never })).rejects.toThrow("where must be a function of a step ({ state, command }) that answers a boolean");
  });

  it("refuses an answer that is no boolean, as a callback that returns nothing gives", async () => {
    await expect(v.replayMachine(flags, wrongTwice().subject, { where: (({ command }: { command: SetCommand }) => { command.type !== "setC"; }) as never }))
      .rejects.toThrow('where must answer a boolean, but answered undefined for {"type":"setA"} in {"a":false,"b":false,"c":false}');
    await expect(v.replayMachine(flags, wrongTwice().subject, { mayThrow: (() => "setC") as never }))
      .rejects.toThrow('mayThrow must answer a boolean, but answered "setC" for {"type":"setA"} in {"a":false,"b":false,"c":false}');
    const circular: { self?: unknown } = {};
    circular.self = circular;
    await expect(v.replayMachine(flags, wrongTwice().subject, { where: (() => circular) as never }))
      .rejects.toThrow('where must answer a boolean, but answered [object Object] for {"type":"setA"} in {"a":false,"b":false,"c":false}');
  });

  it("hands the callback copies, so changing them changes nothing replayed", async () => {
    let state = none;
    const subject: v.MachineSubject<FlagState, SetCommand> = {
      reset: start => { state = start; },
      run: command => { state = { ...state, [command.type === "setA" ? "a" : command.type === "setB" ? "b" : "c"]: true }; },
      read: () => state,
    };
    const report = await v.replayMachine(flags, subject, { where: step => { (step.state as { a: boolean }).a = true; (step.command as { type: string }).type = "setC"; return true; } });
    expect(report).toStrictEqual({ status: "passed", replayed: 24, states: 8, leftOut: 0 });
  });
});

const Count = c.object({ n: c.int().min(0).max(2) });
const Step = c.variants("type", { inc: c.object({}), bump: c.object({}) });
const counter = c.machine("counter", {
  state: Count, command: Step, initial: [{ n: 0 }],
  update: state => c.choose(state.n.$lt(2), { state: { n: state.n.$plus(1) } }, { state }),
});

// Two commands reach one state, and the code is wrong only after the second way to it.
function wrongAfterBump() {
  let line: string[] = [];
  const typed: string[][] = [];
  const subject: v.MachineSubject<c.Infer<typeof Count>, c.Infer<typeof Step>> = {
    reset: () => { line = []; typed.push(line); },
    run: command => { line.push(command.type); },
    read: () => ({ n: line[0] === "bump" && line.length === 2 ? 1 : Math.min(line.length, 2) }),
  };
  return { subject, typed };
}

describe("replayMachine over every sequence to a depth", () => {
  it("replays one shortest way to each state by default, which a path-dependent disagreement passes", async () => {
    const { subject, typed } = wrongAfterBump();
    const report = await v.replayMachine(counter, subject);
    expect(report).toStrictEqual({ status: "passed", replayed: 6, states: 3 });
    expect(typed.map(line => line.join(" "))).not.toContain("bump inc");
  });

  it("replays every sequence of at most depth commands, and then each command after one way to each state beyond", async () => {
    const { subject, typed } = wrongAfterBump();
    const report = await v.replayMachine(counter, subject, { depth: 2 });
    expect(report).toMatchObject({ status: "failed", replayed: 5, states: 3, failure: { reason: 'After bump, inc the machine reaches {"n":2} but the subject reads {"n":1}' } });
    expect(typed.map(line => line.join(" "))).toStrictEqual(["inc", "bump", "inc inc", "inc bump", "bump inc"]);
  });

  it("counts the sequences and the states apart", async () => {
    let line = 0;
    const subject: v.MachineSubject<c.Infer<typeof Count>, c.Infer<typeof Step>> = { reset: () => { line = 0; }, run: () => { line++; }, read: () => ({ n: Math.min(line, 2) }) };
    // 2 + 4 + 8 sequences of at most three commands, none left beyond
    expect(await v.replayMachine(counter, subject, { depth: 3 })).toStrictEqual({ status: "passed", replayed: 14, states: 3 });
    // 2 + 4 sequences of at most two, which reach every state: nothing is replayed from n = 2 a second time
    expect(await v.replayMachine(counter, subject, { depth: 2 })).toStrictEqual({ status: "passed", replayed: 8, states: 3 });
    expect(await v.replayMachine(counter, subject, { depth: 1 })).toStrictEqual({ status: "passed", replayed: 6, states: 3 });
    expect(await v.replayMachine(counter, subject, { depth: 3, maxReplays: 10 })).toStrictEqual({ status: "undetermined", replayed: 10, states: 3, reason: "Reached maxReplays (10) before replaying every sequence" });
  });

  it("is not used with traces", async () => {
    await expect(v.replayMachine(counter, wrongAfterBump().subject, { traces: [], depth: 2 })).rejects.toThrow("depth is not used with traces");
    await expect(v.replayMachine(counter, wrongAfterBump().subject, { depth: 0 })).rejects.toThrow("depth must be a positive safe integer");
  });
});

const Table = c.object({ declared: c.boolean(), clash: c.boolean(), deployed: c.boolean() });
const Deploy = c.variants("type", { declare: c.object({}), addClash: c.object({}), deploy: c.object({}) });
type TableState = c.Infer<typeof Table>;
const deploys = c.machine("deploy may be refused", {
  state: Table, command: Deploy, initial: [{ declared: false, clash: false, deployed: false }],
  update: (state, command) => c.matchValue(Deploy, command, {
    declare: () => ({ state: { ...state, declared: true } }),
    addClash: () => ({ state: { ...state, clash: true } }),
    deploy: () => c.choose(state.clash.$eq(true), { state }, { state: { ...state, deployed: state.declared } }),
  }),
});

function refusing() {
  let state: TableState = { declared: false, clash: false, deployed: false };
  const subject: v.MachineSubject<TableState, c.Infer<typeof Deploy>> = {
    reset: start => { state = start; },
    run: command => {
      if (command.type === "declare") state = { ...state, declared: true };
      else if (command.type === "addClash") state = { ...state, clash: true };
      else if (state.clash) throw new Error("two indexes go by one name");
      else state = { ...state, deployed: state.declared };
    },
    read: () => state,
  };
  return subject;
}

describe("a command the code may refuse", () => {
  it("is a precondition to checkMachine, which holds a command to change the state wherever it holds", async () => {
    const required = v.specifyMachine(deploys, { requires: { deploy: state => state.clash.$eq(false) } });
    expect(await v.replayMachine(required, refusing())).toMatchObject({ status: "passed" });
    // a deploy with nothing declared changes nothing, which `requires` reads as a broken precondition
    expect(v.checkMachine(required)).toMatchObject({ status: "broken", counterexample: { commands: [{ type: "deploy" }], reason: "deploy left the state unchanged although its precondition held" } });
  });

  it("is said to replayMachine alone with mayThrow, so one specification serves both", async () => {
    const specification = v.specifyMachine(deploys);
    expect(v.checkMachine(specification).status).toBe("held");
    expect(await v.replayMachine(specification, refusing())).toMatchObject({ status: "failed", failure: { reason: 'deploy threw "two indexes go by one name" although the machine runs it' } });
    expect(await v.replayMachine(specification, refusing(), { mayThrow: ({ state, command }) => command.type === "deploy" && state.clash }))
      .toStrictEqual({ status: "passed", replayed: 18, states: 6 });
  });

  it("still compares the state after a throw it allows", async () => {
    let state: TableState = { declared: false, clash: false, deployed: false };
    const subject: v.MachineSubject<TableState, c.Infer<typeof Deploy>> = { ...refusing(),
      reset: start => { state = start; },
      run: command => {
        if (command.type === "declare") state = { ...state, declared: true };
        else if (command.type === "addClash") state = { ...state, clash: true };
        else { state = { ...state, deployed: state.declared }; if (state.clash) throw new Error("refused, too late"); }
      },
      read: () => state,
    };
    const report = await v.replayMachine(deploys, subject, { mayThrow: ({ state, command }) => command.type === "deploy" && state.clash });
    expect(report).toMatchObject({ status: "failed", failure: { reason: expect.stringContaining("After declare, addClash, deploy the machine reaches") } });
  });

  it("allows a throw in the traces it replays as well", async () => {
    const start = { declared: false, clash: false, deployed: false };
    const traces = [{ states: [start, { ...start, clash: true, "mbt::actionTaken": "addClash", "mbt::nondetPicks": {} }, { ...start, clash: true, "mbt::actionTaken": "deploy", "mbt::nondetPicks": {} }] }];
    expect(await v.replayMachine(deploys, refusing(), { traces })).toMatchObject({ status: "failed" });
    expect(await v.replayMachine(deploys, refusing(), { traces, mayThrow: ({ state }) => state.clash })).toMatchObject({ status: "passed" });
  });
});

describe("the outcomes of one command", () => {
  const Paid = c.object({ charged: c.boolean(), paid: c.boolean() });
  const pays = c.machine("pays", {
    state: Paid, command: c.variants("type", { pay: c.object({}) }), initial: [{ charged: false, paid: false }],
    update: state => ({ effects: [c.effect("charge", { ...state, charged: true }), c.effect("mark", { charged: true, paid: true })] }),
  });

  it("are listed by runMachineOutcomes, which the verification entry exports", () => {
    const outcomes: v.MachineOutcome<c.Infer<typeof Paid>, { readonly type: "pay" }>[] = v.runMachineOutcomes(pays, { charged: false, paid: false }, { type: "pay" });
    expect(outcomes.map(outcome => [outcome.result!.state, outcome.result!.steps[0]!.performed!.map(effect => `${effect.name} ${effect.outcome}`)])).toStrictEqual([
      [{ charged: true, paid: true }, ["charge succeeded", "mark succeeded"]],
      [{ charged: false, paid: false }, ["charge failed"]],
      [{ charged: true, paid: false }, ["charge succeeded", "mark failed"]],
    ]);
    const withCrashes = v.runMachineOutcomes(pays, { charged: false, paid: false }, { type: "pay" }, { crashes: true });
    expect(withCrashes).toHaveLength(6);
    expect(withCrashes.flatMap(outcome => outcome.result?.steps.flatMap(step => step.died === undefined ? [] : [step.died.after]) ?? [])).toStrictEqual([0, 1, 2]);
  });
});

const commandsOf = (trace: v.MachineTrace<FlagState, SetCommand>) => trace.commands.map(command => command.type).join(" ");
const bNeedsA = v.invariant<FlagState>("b needs a", state => state.b.$eq(false).$or(state.a.$eq(true)));
const cNeedsA = v.invariant<FlagState>("c needs a", state => state.c.$eq(false).$or(state.a.$eq(true)));
const ordered = v.specifyMachine(flags, { invariants: [bNeedsA, cNeedsA] });

describe("checkMachine past the first violation", () => {
  it("ends at the first violation unless told to go on", () => {
    const report = v.checkMachine(ordered);
    expect(report).toMatchObject({ status: "broken", states: 2, counterexample: { commands: [{ type: "setB" }], reason: "Invariant b needs a failed" } });
    expect("counterexamples" in report).toBe(false);
    expect(v.checkMachine(ordered, { counterexamples: "first" })).toStrictEqual(report);
  });

  it("lists the shortest run that breaks each law", () => {
    const report = v.checkMachine(ordered, { counterexamples: "each law" });
    expect(report.status).toBe("broken");
    if (report.status !== "broken") return;
    expect(report.counterexamples!.map(trace => [commandsOf(trace), trace.reason])).toStrictEqual([
      ["setB", "Invariant b needs a failed"], ["setC", "Invariant c needs a failed"]]);
    expect(report.counterexample).toBe(report.counterexamples![0]);
    // the search went on through the states that broke a law, to the end
    expect(report).toMatchObject({ states: 8, transitions: 24 });
    expect("reason" in report).toBe(false);
  });

  it.each(["each law", "each state"] as const)("preserves earlier violations when a later law exhausts evaluation (%s)", counterexamples => {
    const expensive = v.invariant<FlagState>("expensive", state => state.c.$eq(false));
    const bNeedsC = v.invariant<FlagState>("b needs c", state => state.b.$eq(false).$or(state.c));
    const checks = world.checks;
    const spy = vi.spyOn(world, "checks").mockImplementation((condition, scope) => {
      if (condition === expensive.holds && (scope as FlagState).b) throw new EvaluationLimit("test evaluation budget exceeded");
      return checks(condition, scope);
    });
    try {
      const report = v.checkMachine(v.specifyMachine(flags, { invariants: [bNeedsA, expensive, bNeedsC] }), { counterexamples });
      expect(report).toMatchObject({ status: "broken", reason: "test evaluation budget exceeded",
        counterexamples: expect.arrayContaining([
          expect.objectContaining({ reason: "Invariant b needs a failed", commands: [{ type: "setB" }] }),
          expect.objectContaining({ reason: "Invariant b needs c failed", commands: [{ type: "setB" }] }),
        ]) });
    } finally {
      spy.mockRestore();
    }
  });

  it("lists the shortest run to each state that breaks a law", () => {
    const report = v.checkMachine(ordered, { counterexamples: "each state" });
    expect(report.counterexamples!.map(trace => [commandsOf(trace), trace.reason, trace.steps.at(-1)!.after])).toStrictEqual([
      ["setB", "Invariant b needs a failed", { a: false, b: true, c: false }],
      ["setC", "Invariant c needs a failed", { a: false, b: false, c: true }],
      ["setB setC", "Invariant b needs a failed", { a: false, b: true, c: true }],
      ["setB setC", "Invariant c needs a failed", { a: false, b: true, c: true }],
    ]);
  });

  it("stops at maxCounterexamples and says so", () => {
    const report = v.checkMachine(ordered, { counterexamples: "each state", maxCounterexamples: 3 });
    expect(report).toMatchObject({ status: "broken", reason: "Reached maxCounterexamples (3); the search stopped there" });
    expect(report.counterexamples).toHaveLength(3);
    // a list that holds every run found is not said to be cut
    const whole = v.checkMachine(ordered, { counterexamples: "each state", maxCounterexamples: 4 });
    expect(whole.counterexamples).toHaveLength(4);
    expect("reason" in whole).toBe(false);
  });

  it("stops before expanding initial states when the collection overflows", () => {
    const invariants = [
      v.invariant<FlagState>("a initially true", state => state.a.$eq(true)),
      v.invariant<FlagState>("b initially true", state => state.b.$eq(true)),
    ];
    const report = v.checkMachine(v.specifyMachine(flags, { invariants }), { counterexamples: "each law", maxCounterexamples: 1 });
    expect(report).toMatchObject({ status: "broken", transitions: 0, reason: "Reached maxCounterexamples (1); the search stopped there" });
    expect(report.counterexamples).toHaveLength(1);
  });

  it("stops before BFS when initial always witnesses overflow the cap", () => {
    const liveness = [
      v.always<FlagState>("a is true", state => state.a.$eq(true)),
      v.always<FlagState>("b is true", state => state.b.$eq(true)),
      v.eventually<FlagState>("c is true", state => state.c.$eq(true)),
    ];
    const report = v.checkMachine(v.specifyMachine(flags, { liveness }), { counterexamples: "each law", maxCounterexamples: 1 });
    expect(report).toMatchObject({ status: "broken", transitions: 0, reason: "Reached maxCounterexamples (1); the search stopped there" });
    expect(report.counterexamples).toHaveLength(1);
  });

  it("evaluates initial laws once and explores even if one is unreadable", () => {
    const expensive = v.invariant<FlagState>("expensive", state => state.a.$eq(true));
    const checks = world.checks;
    let reads = 0;
    const spy = vi.spyOn(world, "checks").mockImplementation((condition, scope) => {
      if (condition === expensive.holds && !(scope as FlagState).a && !(scope as FlagState).b && !(scope as FlagState).c) {
        reads++;
        if (reads === 1) throw new EvaluationLimit("initial law unreadable");
      }
      return checks(condition, scope);
    });
    try {
      const report = v.checkMachine(v.specifyMachine(flags, { invariants: [expensive, bNeedsA] }), { counterexamples: "each law" });
      expect(report).toMatchObject({ status: "broken", reason: "initial law unreadable", states: 8,
        counterexamples: expect.arrayContaining([expect.objectContaining({ reason: "Invariant b needs a failed" })]) });
      expect(reads).toBe(1);
    } finally { spy.mockRestore(); }
  });

  it("lists failures of distinct payloads of the same command variant", () => {
    const Level = c.object({ n: c.int().min(0).max(1) });
    const Move = c.variants("type", { up: c.object({ by: c.int().min(1).max(2) }) });
    const levels = c.machine("payloads", { state: Level, command: Move, initial: [{ n: 1 }],
      update: (state, command) => c.matchValue(Move, command, { up: input => ({ state: { n: state.n.$plus(input.by) } }) }) });
    const report = v.checkMachine(v.specifyMachine(levels, {}), { counterexamples: "each law" });
    expect(report.counterexamples!.map(trace => trace.commands)).toStrictEqual([[{ type: "up", by: 1 }], [{ type: "up", by: 2 }]]);
  });

  it("reports a machine that holds as it did", () => {
    const held = v.specifyMachine(flags, { invariants: [v.invariant<FlagState>("never mind", state => state.a.$eq(true).$or(state.a.$eq(false)))] });
    expect(v.checkMachine(held, { counterexamples: "each law" })).toStrictEqual(v.checkMachine(held));
    expect(v.checkMachine(held).status).toBe("held");
  });

  it("lists a broken start, both halves of a precondition, a transition law and a stuck state", () => {
    const fromB = c.machine("flags from b", {
      state: Flags, command: Set, initial: [{ a: false, b: true, c: false }, none],
      update: (state, command) => c.matchValue(Set, command, {
        setA: () => ({ state: { ...state, a: true } }),
        setB: () => ({ state: { ...state, b: true } }),
        setC: () => ({ state: { ...state, c: true } }),
      }),
    });
    const specification = v.specifyMachine(fromB, {
      invariants: [bNeedsA],
      transitions: [v.transition<FlagState>("c is never set", (_before, after) => after.c.$eq(false))],
      requires: { setB: state => state.a.$eq(true) },
      terminal: state => state.a.$eq(false),
    });
    const report = v.checkMachine(specification, { counterexamples: "each law" });
    expect(report.counterexamples!.map(trace => [trace.start.b, commandsOf(trace), trace.reason])).toStrictEqual([
      [true, "", "Initial state violates b needs a"],
      [true, "setC", "flags from b moved the state in a way c is never set does not allow"],
      [false, "setB", "setB changed the state although its precondition was false"],
      [true, "setA setB", "setB left the state unchanged although its precondition held"],
      [true, "setA setC", "Stuck in a state that is not terminal: no command changes it"],
    ]);
  });

  it("lists a command the machine fails on beside the laws, and goes on", () => {
    const Level = c.object({ n: c.int().min(0).max(2) });
    const Move = c.variants("type", { up: c.object({}), down: c.object({}) });
    const levels = c.machine("levels", { state: Level, command: Move, initial: [{ n: 1 }],
      update: (state, command) => c.matchValue(Move, command, {
        up: () => ({ state: { n: state.n.$plus(1) } }),
        down: () => ({ state: { n: state.n.$minus(1) } }),
      }) });
    const specification = v.specifyMachine(levels, { invariants: [v.invariant<c.Infer<typeof Level>>("below two", state => state.n.$lt(2))] });
    expect(v.checkMachine(specification).counterexample!.reason).toBe("Invariant below two failed");
    const report = v.checkMachine(specification, { counterexamples: "each law" });
    expect(report.counterexamples!.map(trace => [trace.commands.map(command => command.type).join(" "), trace.reason])).toStrictEqual([
      ["up", "Invariant below two failed"],
      ["up up", "Command 1 next state: $.n: Invariant violated: $.n <= 2"],
      ["down down", "Command 1 next state: $.n: Invariant violated: $.n >= 0"],
    ]);
    expect(report.states).toBe(3);
  });

  it("lists each broken liveness formula once the search is done", () => {
    const specification = v.specifyMachine(flags, {
      invariants: [cNeedsA],
      liveness: [v.always<FlagState>("b stays unset", state => state.b.$eq(false)), v.eventually<FlagState>("a is set", state => state.a.$eq(true))],
    });
    expect(v.checkMachine(specification).counterexample!.reason).toBe("Invariant c needs a failed");
    const report = v.checkMachine(specification, { counterexamples: "each law" });
    expect(report.counterexamples!.map(trace => trace.reason.split(":")[0])).toStrictEqual(["Always b stays unset broken", "Invariant c needs a failed", "Eventually a is set broken"]);
    expect(report.counterexamples![2]!.loop).toBeDefined();
  });

  it("refuses an option it cannot read", () => {
    expect(() => v.checkMachine(ordered, { counterexamples: "all" as never })).toThrow('counterexamples must be "first", "each law" or "each state", but was "all"');
    expect(() => v.checkMachine(ordered, { maxCounterexamples: 3 })).toThrow('maxCounterexamples is read with counterexamples: "each law" or "each state"');
    expect(() => v.checkMachine(ordered, { counterexamples: "each law", maxCounterexamples: 0 })).toThrow("maxCounterexamples must be a positive safe integer");
  });

  it("is the same whether the groups are searched by workers or not", async () => {
    const report = await v.checkMachineParallel(ordered, { jobs: 2, counterexamples: "each law" }, async () => undefined);
    expect(report).toStrictEqual(v.checkMachine(ordered, { counterexamples: "each law" }));
  });
});

describe("checkMachine with no effect failing", () => {
  const Paid = c.object({ charged: c.boolean(), paid: c.boolean() });
  type PaidState = c.Infer<typeof Paid>;
  const pays = c.machine("pays", {
    state: Paid, command: c.variants("type", { pay: c.object({}) }), initial: [{ charged: false, paid: false }],
    update: state => ({ effects: [c.effect("charge", { ...state, charged: true }), c.effect("mark", { charged: true, paid: true })] }),
  });
  const specification = v.specifyMachine(pays, { crashes: true, invariants: [v.invariant<PaidState>("charged only when paid", state => state.charged.$eq(state.paid))] });

  it("fails each effect by default", () => {
    const report = v.checkMachine(specification);
    expect(report).toMatchObject({ status: "broken", counterexample: { reason: "Invariant charged only when paid failed after pay died after effect 1 (charge)" } });
    expect("faults" in report).toBe(false);
  });

  it("explores only the run where nothing fails with faults: false, and says so", () => {
    expect(v.checkMachine(specification, { faults: false })).toStrictEqual({ status: "held", states: 2, transitions: 2, faults: false });
    expect(v.checkMachine(specification, { faults: true })).toStrictEqual(v.checkMachine(specification));
    expect(() => v.checkMachine(specification, { faults: "none" as never })).toThrow("faults must be a boolean");
  });

  it("rebuilds a counterexample from the same runs", () => {
    const never = v.specifyMachine(pays, { invariants: [v.invariant<PaidState>("never paid", state => state.paid.$eq(false))] });
    expect(v.checkMachine(never, { faults: false })).toMatchObject({ status: "broken", faults: false,
      counterexample: { commands: [{ type: "pay" }], steps: [{ performed: [{ name: "charge", outcome: "succeeded" }, { name: "mark", outcome: "succeeded" }] }] } });
  });
});

describe("checkMachine command enumeration", () => {
  it("keeps a required negative-zero command while valuesOf omits it by default", () => {
    const State = c.int().min(0).max(1);
    const Command = c.variants("type", { go: c.object({ zero: c.literal(-0) }) });
    const machine = c.machine("signed zero command", { state: State, command: Command, initial: [0], update: () => ({ state: 1 }) });
    const specification = v.specifyMachine(machine, { invariants: [v.invariant<number>("stays zero", state => state.$eq(0))] });
    const report = v.checkMachine(specification);
    expect(report).toMatchObject({ status: "broken", counterexample: { reason: "Invariant stays zero failed" } });
    expect(report.counterexample?.commands).toHaveLength(1);
    expect(Object.is((report.counterexample!.commands[0] as { zero: number }).zero, -0)).toBe(true);
  });
});

describe("checkMachine with steps left out", () => {
  it("searches only the steps where answers true for, and says how many it left out", () => {
    expect(v.checkMachine(ordered, { where: ({ command }) => command.type !== "setB" })).toMatchObject({ status: "broken", leftOut: 1, counterexample: { reason: "Invariant c needs a failed" } });
    // setA first: the two laws hold over what is left
    expect(v.checkMachine(ordered, { where: ({ state, command }) => state.a || command.type === "setA" })).toStrictEqual({ status: "held", states: 5, transitions: 13, leftOut: 2 });
    expect(v.checkMachine(ordered, { where: () => true })).toStrictEqual({ ...v.checkMachine(ordered, { counterexamples: "first" }), leftOut: 0 });
  });

  it("answers whether a state is ever left by some of the commands", () => {
    const rests = v.specifyMachine(deploys, { terminal: state => state.deployed.$eq(true).$or(state.clash.$eq(true)) });
    expect(v.checkMachine(rests).status).toBe("held");
    expect(v.checkMachine(rests, { where: ({ command }) => command.type === "deploy" })).toMatchObject({ status: "broken", leftOut: 2,
      counterexample: { commands: [], reason: "Stuck in a state that is not terminal: no command that where leaves in changes it" } });
  });

  it("leaves a goal undetermined that a step left out may have entered", () => {
    const goal = v.specifyMachine(flags, { reaches: [v.reach<FlagState>("c is set", state => state.c.$eq(true))] });
    expect(v.checkMachine(goal, { where: ({ command }) => command.type !== "setC" })).toMatchObject({ status: "held", states: 4, leftOut: 4, reached: [{ name: "c is set", status: "undetermined" }] });
    expect(v.checkMachine(goal, { where: () => true })).toMatchObject({ status: "held", leftOut: 0, reached: [{ name: "c is set", status: "reached" }] });
  });

  it("lists every law broken over the steps left in", () => {
    const report = v.checkMachine(ordered, { counterexamples: "each law", where: ({ state, command }) => !(state.b && command.type === "setC") });
    expect(report.counterexamples!.map(trace => [commandsOf(trace), trace.reason])).toStrictEqual([["setB", "Invariant b needs a failed"], ["setC", "Invariant c needs a failed"]]);
    expect(report).toMatchObject({ states: 8, leftOut: 4 });
  });

  it("hands the callback copies and refuses what it cannot read", async () => {
    expect(v.checkMachine(ordered, { counterexamples: "each law", where: step => { (step.state as { a: boolean }).a = true; return true; } }).counterexamples).toHaveLength(2);
    expect(() => v.checkMachine(ordered, { where: "setA" as never })).toThrow("where must be a function of a step ({ state, command }) that answers a boolean");
    expect(() => v.checkMachine(ordered, { where: (() => undefined) as never })).toThrow('where must answer a boolean, but answered undefined for {"type":"setA"} in {"a":false,"b":false,"c":false}');
    expect(() => v.checkMachine(ordered, { where: () => true, mutate: true })).toThrow("where is not used with mutate, which judges a change over every step");
    expect(() => v.checkMachine(ordered, { where: () => true, slice: true })).toThrow("where is not used with slice, which knows a state by some of its fields only");
    expect(() => v.checkMachine({ ...ordered, symmetry: [] }, { where: () => true })).toThrow("where is not used with the symmetry flags declares, which a choice of steps need not keep");
    const where = ({ command }: v.SearchedStep<FlagState, SetCommand>) => command.type !== "setB";
    expect(await v.checkMachineParallel(ordered, { jobs: 2, where }, async () => undefined)).toStrictEqual(v.checkMachine(ordered, { where }));
  });
});

describe("the new options and fields, as types", () => {
  it("types where and mayThrow by the machine's schemas, and the lists by what they hold", async () => {
    const report = await v.replayMachine(flags, wrongTwice().subject, {
      maxFailures: 3,
      // @ts-expect-error the machine has no command named setD
      where: ({ command }) => command.type !== "setD",
      // @ts-expect-error the state has no field d
      mayThrow: ({ state }) => state.d === true,
    });
    const reasons: readonly string[] = report.status === "failed" ? (report.failures ?? [report.failure]).map(failure => failure.reason) : [];
    const leftOut: number | undefined = report.leftOut, unreplayed: number | undefined = report.unreplayed;
    expect([reasons.length, leftOut, unreplayed]).toStrictEqual([3, 0, 3]);

    const checked = v.checkMachine(ordered, { counterexamples: "each law", faults: false });
    const first: v.MachineTrace<FlagState, SetCommand> | undefined = checked.status === "broken" ? checked.counterexample : checked.counterexamples?.[0];
    const quiet: false | undefined = checked.faults;
    expect([first?.reason, quiet]).toStrictEqual(["Invariant b needs a failed", false]);
    // @ts-expect-error the machine has no command named setD
    expect(v.checkMachine(ordered, { where: ({ command }) => command.type !== "setD" }).leftOut).toBe(0);
    // @ts-expect-error counterexamples names one of three ways to list them
    expect(() => v.checkMachine(ordered, { counterexamples: "all" })).toThrow("counterexamples must be");
    // @ts-expect-error where answers a boolean
    await expect(v.replayMachine(flags, wrongTwice().subject, { where: () => "yes" })).rejects.toThrow("where must answer a boolean");
  });
});
