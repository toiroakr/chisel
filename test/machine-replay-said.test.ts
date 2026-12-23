import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Name = c.enum(["dev", "", "ghost"] as const);
const Lookup = c.variants("type", { create: c.object({}), find: c.object({ name: Name }) });
const Found = c.object({ made: c.boolean(), answer: c.enum(["nothing", "found", "NOT_FOUND"] as const) });
type FoundState = c.Infer<typeof Found>;
type LookupCommand = c.Infer<typeof Lookup>;

const lookups = c.machine("lookups", {
  state: Found, command: Lookup, initial: [{ made: false, answer: "nothing" }],
  update: (state, command) => c.matchValue(Lookup, command, {
    create: () => ({ state: { ...state, made: true } }),
    find: input => ({ state: { ...state, answer: c.choose(c.and(state.made, input.name.$eq("dev")), "found", "NOT_FOUND") } }),
  }),
});

// Wrong only for the empty name once the profile is made: it is found.
function findsTheEmptyName(throws = false): v.MachineSubject<FoundState, LookupCommand> {
  let state: FoundState;
  return {
    reset: start => { state = start; },
    run: command => {
      if (command.type === "create") state = { ...state, made: true };
      else if (throws && command.name === "") throw new Error("no name");
      else state = { ...state, answer: state.made && command.name !== "ghost" ? "found" : "NOT_FOUND" };
    },
    read: () => state,
  };
}

describe("the sequence a replay failure is worded by", () => {
  it("writes each command as it was issued, its fields after its case", async () => {
    const report = await v.replayMachine(lookups, findsTheEmptyName(), { faults: false });
    expect(report.status).toBe("failed");
    if (report.status !== "failed") return;
    expect(report.failure.steps.map(step => step.command)).toStrictEqual([{ type: "create" }, { type: "find", name: "" }]);
    expect(report.failure.reason).toBe('After create, find {"name":""} the machine reaches {"made":true,"answer":"NOT_FOUND"} but the subject reads {"made":true,"answer":"found"}');
  });

  it("shows different kinds of returned values distinctly", async () => {
    for (const [actual, expected, actualText, expectedText] of [
      [1n, "1n", "1n", '"1n"'],
      [Symbol("found"), undefined, "Symbol(found)", "undefined"],
      [new Map([["dev", true]]), new Map([["dev", false]]), 'Map(1) [["dev",true]]', 'Map(1) [["dev",false]]'],
    ] as const) {
      const subject = findsTheEmptyName();
      const report = await v.replayMachine(lookups, {
        ...subject,
        run: async command => { await subject.run(command, []); return actual; },
      }, { faults: false, answers: () => expected });
      expect(report.failure?.reason).toBe(`After create run answers ${actualText} but answers gives ${expectedText}`);
    }
  });

  it("names a command that threw by its fields too", async () => {
    const report = await v.replayMachine(lookups, findsTheEmptyName(true), { faults: false });
    expect(report.failure?.reason).toBe('find {"name":""} threw "no name" although the machine runs it');
  });

  it("writes a command that is no case of a sum as it is, and a case without fields by its name", async () => {
    const Count = c.object({ n: c.int().min(0).max(2) });
    const byName = c.machine("by name", {
      state: Count, command: c.enum(["up", "down"] as const), initial: [{ n: 0 }],
      update: (state, command) => ({ state: { n: c.choose(command.$eq("up").$and(state.n.$lt(2)), state.n.$plus(1), state.n) } }),
    });
    const stuck = { reset: () => undefined, run: () => undefined, read: () => ({ n: 0 }) };
    expect((await v.replayMachine(byName, stuck)).failure?.reason).toBe('After up the machine reaches {"n":1} but the subject reads {"n":0}');
    const byObject = c.machine("by object", {
      state: Count, command: c.object({ by: c.int().min(1).max(2) }), initial: [{ n: 0 }],
      update: (_state, command) => ({ state: { n: command.by } }),
    });
    expect((await v.replayMachine(byObject, stuck)).failure?.reason).toBe('After {"by":1} the machine reaches {"n":1} but the subject reads {"n":0}');
  });

  it("cuts a command written at length, and keeps it whole in the steps", async () => {
    const long = "x".repeat(104) + "😀".repeat(100);
    const Note = c.variants("type", { note: c.object({ text: c.literal(long) }) });
    const notes = c.machine("notes", {
      state: c.object({ noted: c.boolean() }), command: Note, initial: [{ noted: false }],
      update: () => ({ state: { noted: true } }),
    });
    const report = await v.replayMachine(notes, { reset: () => undefined, run: () => undefined, read: () => ({ noted: false }) });
    expect(report.failure?.reason).toBe(`After note {"text":"${"x".repeat(104)}… the machine reaches {"noted":true} but the subject reads {"noted":false}`);
    expect(report.failure?.steps[0]!.command).toStrictEqual({ type: "note", text: long });
  });

  it("distinguishes a negative-zero command in a failure reason", async () => {
    const Command = c.variants("type", { note: c.object({ n: c.literal(-0) }) });
    const machine = c.machine("signed note", {
      state: c.boolean(), command: Command, initial: [false],
      update: () => ({ state: true }),
    });
    const report = await v.replayMachine(machine, { reset: () => undefined, run: () => undefined, read: () => false as const });
    expect(report.failure?.reason).toContain('After note {"n":"-0"}');
  });
});

describe("a state the subject reads that the machine does not allow", () => {
  const Phase = c.object({ phase: c.enum(["idle", "done"] as const), runs: c.int().min(0).max(1) });
  const Go = c.variants("type", { go: c.object({}) });
  const once = c.machine("one step", { state: Phase, command: Go, initial: [{ phase: "idle", runs: 0 }], update: _state => ({ state: { phase: "done", runs: 1 } }) });
  type PhaseState = c.Infer<typeof Phase>;

  it("is kept in the step and written in the reason", async () => {
    const real = { phase: "idle", runs: 0 };
    const subject: v.MachineSubject<PhaseState, c.Infer<typeof Go>> = {
      reset: () => { real.phase = "idle"; real.runs = 0; },
      run: () => { real.phase = "looping"; real.runs = 7; },
      read: () => real as PhaseState,
    };
    const report = await v.replayMachine(once, subject);
    expect(report.status).toBe("failed");
    if (report.status !== "failed") return;
    const last = report.failure.steps.at(-1)!;
    expect("actual" in last).toBe(false);
    expect(last.read).toStrictEqual({ phase: "looping", runs: 7 });
    expect(report.failure.reason).toBe(
      'After go the subject reads a state the machine does not allow, {"phase":"looping","runs":7}: $.phase: Expected one of "idle", "done"; $.runs: Invariant violated: $.runs <= 1');
    // the step holds what was read then, not the object the code goes on changing
    real.runs = 99;
    expect(last.read).toStrictEqual({ phase: "looping", runs: 7 });
  });

  it("is written however little of a state it is", async () => {
    const cycle: Record<string, unknown> = {};
    cycle.self = cycle;
    const bare: Record<string, unknown> = Object.create(null) as Record<string, unknown>;
    bare.self = bare;
    for (const [read, shown] of [[undefined, "undefined"], [cycle, "[object Object]"], [bare, "[object Object]"], ["x".repeat(2000), `"${"x".repeat(998)}…`]] as const) {
      const report = await v.replayMachine(once, { reset: () => undefined, run: () => undefined, read: () => read as never });
      expect(report.failure?.reason.startsWith(`After go the subject reads a state the machine does not allow, ${shown}: `)).toBe(true);
      expect(report.failure?.steps[0]!.read).toBe(read);
    }
  });

  it("leaves a step whose state the machine allows as it was", async () => {
    const report = await v.replayMachine(once, { reset: () => undefined, run: () => undefined, read: () => ({ phase: "idle", runs: 0 }) as PhaseState });
    expect(Object.keys(report.failure!.steps[0]!).sort()).toStrictEqual(["actual", "command", "expected", "faults"]);
  });
});

describe("a command replayed where its precondition is false", () => {
  const Count = c.object({ n: c.int().min(0).max(2) });
  const Up = c.variants("type", { up: c.object({ by: c.int().min(0).max(1) }) });
  type CountState = c.Infer<typeof Count>;
  type UpCommand = c.Infer<typeof Up>;
  const counter = (guarded: boolean) => v.specifyMachine(c.machine("counter", {
    state: Count, command: Up, initial: [{ n: 0 }],
    update: (state, command) => ({ state: { n: c.choose(c.and(state.n.$lt(2), guarded ? command.by.$eq(1) : true), state.n.$plus(1), state.n) } }),
  }), { requires: { up: (state, command) => command.by.$eq(1).$and(state.n.$lt(2)) } });
  // The code refuses `up` by 0 and changes nothing.
  const refusing = (): v.MachineSubject<CountState, UpCommand> => {
    let n = 0;
    return { reset: state => { n = state.n; }, run: command => { if (command.by !== 1) throw new Error("refused"); n = Math.min(2, n + 1); }, read: () => ({ n }) };
  };

  it("says so where the machine changes the state all the same, which is what the code is compared with", async () => {
    const report = await v.replayMachine(counter(false), refusing(), { faults: false });
    expect(report.failure?.reason).toBe('After up {"by":0} the machine reaches {"n":1} but the subject reads {"n":0}; the machine changes state despite an unmet requires precondition (up {"by":0})');
    expect(v.checkMachine(counter(false))).toMatchObject({ status: "broken", counterexample: { reason: "up changed the state although its precondition was false" } });
  });

  it("passes code that refuses with no change once the update leaves the state as it was there", async () => {
    expect(v.checkMachine(counter(true)).status).toBe("held");
    expect(await v.replayMachine(counter(true), refusing(), { faults: false })).toMatchObject({ status: "passed" });
  });

  it("says nothing of the precondition where the machine left the state and the code changed it", async () => {
    let n = 0;
    const eager: v.MachineSubject<CountState, UpCommand> = { reset: state => { n = state.n; }, run: () => { n = Math.min(2, n + 1); }, read: () => ({ n }) };
    expect((await v.replayMachine(counter(true), eager, { faults: false })).failure?.reason).toBe('After up {"by":0} the machine reaches {"n":0} but the subject reads {"n":1}');
  });
});

describe("what a command answers, said beside the machine", () => {
  const Profiles = c.object({ dev: c.boolean(), prod: c.boolean() });
  const Edit = c.variants("type", { create: c.object({ name: c.enum(["dev", "prod"] as const) }), remove: c.object({ name: c.enum(["dev", "prod"] as const) }) });
  type ProfileState = c.Infer<typeof Profiles>;
  type EditCommand = c.Infer<typeof Edit>;
  const profiles = c.machine("profiles", {
    state: Profiles, command: Edit, initial: [{ dev: false, prod: false }],
    update: (state, command) => c.matchValue(Edit, command, {
      create: input => ({ state: { dev: c.or(state.dev, input.name.$eq("dev")), prod: c.or(state.prod, input.name.$eq("prod")) } }),
      remove: input => ({ state: { dev: c.and(state.dev, input.name.$ne("dev")), prod: c.and(state.prod, input.name.$ne("prod")) } }),
    }),
  });
  // The exit code is no state: it is said from the state before the command.
  const answers = ({ state, command }: v.ReplayedStep<ProfileState, EditCommand>) =>
    command.type === "create" ? (state[command.name] ? "PROFILE_EXISTS" : "ok") : state[command.name] ? "ok" : "PROFILE_NOT_FOUND";
  const cli = (removeAnswers = "PROFILE_NOT_FOUND"): v.MachineSubject<ProfileState, EditCommand> => {
    let state: ProfileState;
    return {
      reset: start => { state = start; },
      run: command => {
        const had = state[command.name];
        state = { ...state, [command.name]: command.type === "create" };
        return command.type === "create" ? (had ? "PROFILE_EXISTS" : "ok") : had ? "ok" : removeAnswers;
      },
      read: () => state,
    };
  };

  it("is compared with what run answered, with no field for it in the state", async () => {
    expect(await v.replayMachine(profiles, cli(), { answers })).toMatchObject({ status: "passed", states: 4, replayed: 16 });
    const report = await v.replayMachine(profiles, cli("ok"), { answers });
    expect(report.status).toBe("failed");
    if (report.status !== "failed") return;
    expect(report.failure.reason).toBe('After remove {"name":"dev"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"');
    expect(report.failure.steps).toStrictEqual([{ command: { type: "remove", name: "dev" }, faults: [], expected: { dev: false, prod: false }, actual: { dev: false, prod: false },
      answer: { expected: "PROFILE_NOT_FOUND", actual: "ok" } }]);
  });

  it("is not read without the option, whatever run answers", async () => {
    const report = await v.replayMachine(profiles, cli("ok"));
    expect(report).toStrictEqual({ status: "passed", replayed: 16, states: 4 });
  });

  it("distinguishes non-finite answers in a disagreement", async () => {
    const original = cli();
    const subject: v.MachineSubject<ProfileState, EditCommand> = { ...original, run: async (command, faults) => {
      await original.run(command, faults);
      return Number.NaN;
    } };
    const report = await v.replayMachine(profiles, subject, { answers: () => Number.POSITIVE_INFINITY });
    expect(report.failure?.reason).toContain("run answers NaN but answers gives Infinity");
  });

  it("distinguishes special values nested in answers", async () => {
    const original = cli();
    const subject: v.MachineSubject<ProfileState, EditCommand> = { ...original, run: async (command, faults) => {
      await original.run(command, faults);
      return { code: new Map([["x", 1]]) };
    } };
    const report = await v.replayMachine(profiles, subject, { answers: () => ({}) });
    expect(report.failure?.reason).toContain('run answers {"code":"Map(1) [[\\"x\\",1]]"} but answers gives {}');
  });

  it("is handed copies of the state before, the command and the state the machine reaches, and the faults", async () => {
    const seen: v.AnsweredStep<ProfileState, EditCommand>[] = [];
    const report = await v.replayMachine(profiles, cli(), { answers: step => {
      seen.push({ ...step, state: { ...step.state }, command: { ...step.command }, next: { ...step.next }, faults: [...step.faults] });
      const answer = answers(step);
      (step.state as { dev: boolean }).dev = true;
      (step.next as { dev: boolean }).dev = true;
      (step.command as { name: string }).name = "changed";
      (step.faults as unknown[]).push({ kind: "changed" });
      return answer;
    } });
    expect(report.status).toBe("passed");
    expect(seen[0]).toStrictEqual({ state: { dev: false, prod: false }, command: { type: "create", name: "dev" }, next: { dev: true, prod: false }, faults: [] });
    expect(seen.find(step => step.command.type === "remove" && step.state.dev && step.command.name === "dev")?.next.dev).toBe(false);
  });

  it("goes on past an answer that differs with maxFailures, each listed once", async () => {
    const report = await v.replayMachine(profiles, cli("ok"), { answers, maxFailures: 10 });
    expect(report.failures?.map(failure => failure.reason)).toStrictEqual([
      'After remove {"name":"dev"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"',
      'After remove {"name":"prod"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"',
      'After create {"name":"dev"}, remove {"name":"prod"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"',
      'After create {"name":"prod"}, remove {"name":"dev"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"',
    ]);
  });

  it("is not compared where run threw and the throw is accepted, and may be answered later", async () => {
    const throwing = cli();
    const subject: v.MachineSubject<ProfileState, EditCommand> = { ...throwing, run: (command, faults) => {
      const answer = throwing.run(command, faults);
      if (answer === "PROFILE_EXISTS") throw new Error("PROFILE_EXISTS");
      return answer;
    } };
    const mayThrow = ({ state, command }: v.ReplayedStep<ProfileState, EditCommand>) => command.type === "create" && state[command.name];
    const report = await v.replayMachine(profiles, subject, { answers: async step => answers(step), mayThrow, maxFailures: 10 });
    expect(report).toMatchObject({ status: "passed", replayed: 16 });
  });

  it("is compared in the traces it replays as well", async () => {
    const traces = [{ states: [{ dev: false, prod: false }, { dev: false, prod: false, "mbt::actionTaken": "remove", "mbt::nondetPicks": { name: "dev" } }] }];
    expect(await v.replayMachine(profiles, cli(), { traces, answers })).toMatchObject({ status: "passed" });
    expect(await v.replayMachine(profiles, cli("ok"), { traces, answers })).toMatchObject({ status: "failed",
      failure: { trace: 0, reason: 'After remove {"name":"dev"} run answers "ok" but answers gives "PROFILE_NOT_FOUND"' } });
  });

  it("refuses what is no function", async () => {
    await expect(v.replayMachine(profiles, cli(), { answers: "ok" as never })).rejects.toThrow("answers must be a function of a step ({ state, command, next, faults }) that gives what run answers");
  });
});

describe("replayMachine reset straight to each state", () => {
  const Flags = c.object({ a: c.boolean(), b: c.boolean() });
  const Set = c.variants("type", { setA: c.object({}), setB: c.object({}), clear: c.object({}) });
  type FlagState = c.Infer<typeof Flags>;
  type SetCommand = c.Infer<typeof Set>;
  const flags = c.machine("flags", {
    state: Flags, command: Set, initial: [{ a: false, b: false }],
    update: (state, command) => c.matchValue(Set, command, {
      setA: () => ({ state: { ...state, a: true } }),
      setB: () => ({ state: { ...state, b: true } }),
      clear: () => ({ state: { a: false, b: false } }),
    }),
  });
  // `losesB`: setB is lost once a is set. `remembers`: the code counts its commands, which its state does not show, and fails on the third.
  function code(wrong: { losesB?: boolean; remembers?: boolean } = {}) {
    let state: FlagState;
    let commands = 0;
    const log = { resets: [] as FlagState[], runs: 0 };
    const subject: v.MachineSubject<FlagState, SetCommand> = {
      reset: start => { state = start; commands = 0; log.resets.push(start); },
      run: command => {
        log.runs++;
        if (wrong.remembers && ++commands === 3) return;
        state = command.type === "clear" ? { a: false, b: false } : command.type === "setA" ? { ...state, a: true } : wrong.losesB && state.a ? state : { ...state, b: true };
      },
      read: () => state,
    };
    return { subject, log };
  }

  it("runs each command once, from a reset to the state before it", async () => {
    const walked = code(), direct = code();
    expect(await v.replayMachine(flags, walked.subject)).toStrictEqual({ status: "passed", replayed: 12, states: 4 });
    expect(await v.replayMachine(flags, direct.subject, { resetTo: "state" })).toStrictEqual({ status: "passed", replayed: 12, states: 4, resetTo: "state" });
    expect([walked.log.runs, direct.log.runs]).toStrictEqual([24, 12]);
    expect(walked.log.resets.every(state => !state.a && !state.b)).toBe(true);
    expect(direct.log.resets.filter(state => state.a && state.b)).toHaveLength(3);
  });

  it("finds a disagreement the state shows, and says the state the code was reset to", async () => {
    const report = await v.replayMachine(flags, code({ losesB: true }).subject, { resetTo: "state" });
    expect(report).toMatchObject({ status: "failed", resetTo: "state" });
    if (report.status !== "failed") return;
    expect(report.failure).toStrictEqual({ start: { a: true, b: false }, reason: 'From {"a":true,"b":false}, after setB the machine reaches {"a":true,"b":true} but the subject reads {"a":true,"b":false}',
      steps: [{ command: { type: "setB" }, faults: [], expected: { a: true, b: true }, actual: { a: true, b: false } }] });
  });

  it("passes code that is wrong only after the commands that lead to a state, which the default replay types in", async () => {
    expect((await v.replayMachine(flags, code({ remembers: true }).subject)).status).toBe("failed");
    expect((await v.replayMachine(flags, code({ remembers: true }).subject, { resetTo: "state" })).status).toBe("passed");
  });

  it("goes on from the state the model reaches after a disagreement, so maxFailures lists every state and command that disagree", async () => {
    let state: FlagState;
    // setA is never done, so no way the code agrees with leads to a state with a set.
    const subject: v.MachineSubject<FlagState, SetCommand> = {
      reset: start => { state = start; },
      run: command => { state = command.type === "clear" ? { a: false, b: false } : command.type === "setB" ? { ...state, b: true } : state; },
      read: () => state,
    };
    const walked = await v.replayMachine(flags, subject, { maxFailures: 10 });
    expect(walked).toMatchObject({ status: "failed", states: 2, unreplayed: 2 });
    expect(walked.failures?.map(failure => failure.reason.split(" the machine")[0])).toStrictEqual(["After setA", "After setB, setA"]);
    const direct = await v.replayMachine(flags, subject, { maxFailures: 10, resetTo: "state" });
    expect(direct).toMatchObject({ status: "failed", states: 4, replayed: 12, unreplayed: 0 });
    expect(direct.failures?.map(failure => failure.reason.split(" the machine")[0])).toStrictEqual(['From {"a":false,"b":false}, after setA', 'From {"a":false,"b":true}, after setA']);
  });

  it("says the state in a throw too", async () => {
    const subject = { ...code().subject, run: () => { throw new Error("down"); } };
    expect((await v.replayMachine(flags, subject, { resetTo: "state" })).failure?.reason).toBe('From {"a":false,"b":false}, setA threw "down" although the machine runs it');
  });

  it("types answers by the machine's schemas, a run that answers a value, and resetTo by its two values", async () => {
    const { subject } = code();
    const answering: v.MachineSubject<FlagState, SetCommand> = { ...subject, run: async (command, faults) => { await subject.run(command, faults); return command.type; } };
    const report = await v.replayMachine(flags, answering, {
      answers: ({ state, command, next, faults }) => {
        const before: FlagState = state, after: FlagState = next, issued: SetCommand = command;
        const injected: readonly v.ReplayFault<SetCommand>[] = faults;
        return [before, after, injected].length === 3 ? issued.type : undefined;
      },
    });
    expect(report.status).toBe("passed");
    const typed = () => v.replayMachine(flags, answering, {
      // @ts-expect-error the state has no field c
      answers: ({ state }) => state.c,
      // @ts-expect-error resetTo is "start" or "state"
      resetTo: "states",
    });
    await expect(typed()).rejects.toThrow('resetTo must be "start" or "state"');
    const failed = await v.replayMachine(flags, answering, { answers: () => "setA" });
    const answer: { readonly expected: unknown; readonly actual: unknown } | undefined = failed.status === "failed" ? failed.failure.steps[0]!.answer : undefined;
    const read: unknown = failed.status === "failed" ? failed.failure.steps[0]!.read : undefined;
    expect([answer, read]).toStrictEqual([{ expected: "setA", actual: "setB" }, undefined]);
  });

  it("is not used with traces or depth, and takes no other value", async () => {
    const { subject } = code();
    await expect(v.replayMachine(flags, subject, { resetTo: "state", traces: [] })).rejects.toThrow('resetTo: "state" is not used with traces, which say themselves what is replayed');
    await expect(v.replayMachine(flags, subject, { resetTo: "state", depth: 2 })).rejects.toThrow('depth replays sequences of commands, which resetTo: "state" does not run: give one of the two');
    await expect(v.replayMachine(flags, subject, { resetTo: "states" as never })).rejects.toThrow('resetTo must be "start" or "state"');
    expect(await v.replayMachine(flags, subject, { resetTo: "start" })).toStrictEqual({ status: "passed", replayed: 12, states: 4 });
  });
});
