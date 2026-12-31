import { describe, expect, it } from "vitest";
import * as c from "../src/runtime.js";
import type { Recording } from "../src/verification.js";
import { coveringSequences, fromItf, recordingOf, recordRuns, replayRecording } from "../src/verification.js";

const State = c.object({ on: c.boolean(), count: c.int().min(0).max(2) });
const Command = c.variants("op", { toggle: c.object({}), add: c.object({ by: c.enum(["1", "2"]) }) });
type S = c.Infer<typeof State>;
type C = c.Infer<typeof Command>;
const counter = c.machine("counter", {
  state: State, command: Command, initial: [{ on: false, count: 0 }],
  update: (state, command) => c.matchValue(Command, command, {
    toggle: () => ({ state: { on: c.not(state.on), count: state.count } }),
    add: ({ by }) => ({ state: { on: state.on, count: c.choose(c.and(state.on, state.count.$eq(0)), c.choose(by.$eq("1"), 1, 2), state.count) } }),
  }),
});

const service = (wrong: { answer?: boolean; state?: boolean; throws?: boolean } = {}) => {
  let state: { on: boolean; count: number } = { on: false, count: 0 };
  return {
    reset(start: S) { state = { ...start }; },
    run(command: C) {
      if (command.op === "toggle") { state.on = !state.on; return; }
      if (!state.on) { if (wrong.throws) return "off"; throw new Error("the service is off"); }
      if (state.count > 0) return wrong.answer ? "ok" : "full";
      state.count = wrong.state && command.by === "2" ? 1 : Number(command.by);
      return "ok";
    },
    read: () => ({ ...state }),
  };
};

describe("coveringSequences", () => {
  it("runs every command in every state reached, going on from the state it is in", () => {
    const cover = coveringSequences(counter);
    expect(cover).toMatchObject({ status: "complete", states: 6, steps: 18 });
    const seen = new Set<string>();
    for (const { start, commands } of cover.sequences) {
      const subject = service();
      subject.reset(start);
      for (const command of commands) {
        seen.add(JSON.stringify([subject.read(), command]));
        try { subject.run(command); } catch { /* refused, the state stands */ }
      }
    }
    expect(seen.size).toBe(18);
    expect(cover.commands).toBe(cover.sequences.reduce((sum, { commands }) => sum + commands.length, 0));
    expect(cover.commands).toBeLessThan(30);
  });

  it("splits at maxLength and still covers every pair", () => {
    const cover = coveringSequences(counter, { maxLength: 5 });
    expect(cover).toMatchObject({ status: "complete", steps: 18 });
    expect(Math.max(...cover.sequences.map(({ commands }) => commands.length))).toBeLessThanOrEqual(5);
  });

  it("leaves steps out with where, and says when a limit cut the search", () => {
    expect(coveringSequences(counter, { where: ({ command }) => command.op === "toggle" })).toMatchObject({ status: "complete", states: 2, steps: 2 });
    expect(coveringSequences(counter, { maxStates: 2 })).toMatchObject({ status: "undetermined", states: 2, reason: expect.stringContaining("maxStates (2)") });
    expect(() => coveringSequences(counter, { where: (() => 1) as never })).toThrow("where must answer a boolean");
    expect(() => coveringSequences({} as never)).toThrow("coveringSequences takes a machine");
  });
});

describe("recordRuns and replayRecording", () => {
  const { sequences } = coveringSequences(counter);
  const recorded = async () => JSON.parse(JSON.stringify(await recordRuns(sequences, service()))) as Awaited<ReturnType<typeof recordRuns<S, C>>>;

  it("passes code that does what was recorded, after a round trip through JSON", async () => {
    expect(await replayRecording(await recorded(), service())).toMatchObject({ status: "passed", unreplayed: 0, runs: sequences.length });
  });

  it("goes on after another answer or a missing throw, and stops a run at another state", async () => {
    const recording = await recorded();
    const answer = await replayRecording(recording, service({ answer: true }));
    expect(answer).toMatchObject({ status: "failed", unreplayed: 0, failure: { on: "answer", recorded: "full", actual: "ok" } });
    const silent = await replayRecording(recording, service({ throws: true }));
    expect(silent).toMatchObject({ status: "failed", unreplayed: 0, failure: { on: "throw", recorded: "the service is off" } });
    const state = await replayRecording(recording, service({ state: true }));
    expect(state.status === "failed" && state.failures.every(item => item.on === "state")).toBe(true);
    expect(state.unreplayed).toBeGreaterThan(0);
  });

  it("hands each subject copies, and keeps what was answered at the time", async () => {
    const list: string[] = [];
    const recording = await recordRuns([{ start: { n: 0 }, commands: ["a", "b"] }], {
      reset: start => { start.n = 9; list.length = 0; }, run: command => { list.push(command); return list; }, read: () => list,
    });
    expect(recording.runs).toStrictEqual([{ start: { n: 0 }, state: [], steps: [{ command: "a", state: ["a"], answer: ["a"] }, { command: "b", state: ["a", "b"], answer: ["a", "b"] }] }]);
  });

  it("refuses what JSON does not write as it is, and says nothing passed where nothing ran", async () => {
    const one = [{ start: 0, commands: ["go"] }];
    await expect(recordRuns(one, { reset: () => {}, run: () => new Date(0), read: () => 0 })).rejects.toThrow("What run answers for \"go\"");
    await expect(recordRuns(one, { reset: () => {}, run: () => 0, read: () => ({ a: undefined }) })).rejects.toThrow("What read answers after reset");
    await expect(recordRuns(one, { reset: () => {}, run: () => 0 } as never)).rejects.toThrow("no read function");
    expect(await replayRecording({ version: 1, runs: [] } as Recording<S, C>, service())).toMatchObject({ status: "undetermined" });
    await expect(replayRecording({ version: 2 } as unknown as Recording<S, C>, service())).rejects.toThrow("version 1");
  });
});

describe("recordingOf", () => {
  const trace = fromItf({ "#meta": { format: "ITF" }, vars: ["n", "log"], states: [
    { n: { "#bigint": "0" }, log: [], "mbt::actionTaken": "init", "mbt::nondetPicks": {} },
    { n: { "#bigint": "2" }, log: ["x"], "mbt::actionTaken": "", "mbt::nondetPicks": { op: { tag: "Add", value: { "#bigint": "2" } } } },
  ] });
  const options = { state: (state: Record<string, unknown>) => state.n, command: ({ picks }: { picks: Record<string, unknown> }) => picks.op as { tag: string; value: number } };
  const code = (by: number) => { let n = 0; return { reset: () => { n = 0; }, run: (command: { value: number }) => { n += command.value * by; }, read: () => n }; };

  it("holds code to the traces of a Quint model whose branches have no name", async () => {
    const recording = recordingOf([trace], options);
    expect(recording.runs).toStrictEqual([{ start: { n: 0, log: [] }, state: 0, steps: [{ command: { tag: "Add", value: 2 }, state: 2 }] }]);
    expect(await replayRecording(recording, code(1))).toMatchObject({ status: "passed", steps: 1 });
    expect(await replayRecording(recording, code(2))).toMatchObject({ status: "failed", failure: { on: "state", recorded: 2, actual: 4 } });
  });

  it("refuses a trace that names no command", () => {
    expect(() => recordingOf([{ states: [{ n: 0 }, { n: 1 }] }], options)).toThrow("Trace 0, step 1: the state names no command");
    expect(() => recordingOf([{ states: [] }], options)).toThrow("Trace 0 holds no state");
  });
});
