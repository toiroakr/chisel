import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Phase = c.variants("kind", { idle: c.object({}), busy: c.object({ job: c.string() }) });
const State = c.object({ phase: Phase, counts: c.record(c.int()), tags: c.array(c.string()) });
const Command = c.variants("type", { start: c.object({ job: c.string() }), stop: c.object({}) });
type S = c.Infer<typeof State>;

const machine = c.machine("jobs", {
  state: State, command: Command, initial: [{ phase: { kind: "idle" }, counts: { a: 1 }, tags: ["x"] }],
  update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
    start: (cmd: { job: unknown }) => ({ state: { phase: { kind: "busy", job: cmd.job }, counts: state.counts, tags: state.tags } }),
    stop: () => ({ state: { phase: { kind: "idle" }, counts: state.counts, tags: state.tags } }),
  } as never),
});
const jobs = v.specifyMachine(machine, {});

const idle: S = { phase: { kind: "idle" }, counts: { a: 1 }, tags: ["x"] };
const busy: S = { phase: { kind: "busy", job: "build" }, counts: { a: 1 }, tags: ["x"] };
const int = (n: number) => ({ "#bigint": String(n) });

// what `quint run --mbt --out-itf` writes for the machine above
const quintDocument = () => ({
  "#meta": { format: "ITF", "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html", source: "jobs.qnt", status: "ok" },
  vars: ["phase", "counts", "tags", "mbt::actionTaken", "mbt::nondetPicks"],
  states: [
    { "#meta": { index: 0 }, phase: { tag: "idle", value: { "#tup": [] } }, counts: { "#map": [["a", int(1)]] }, tags: { "#set": ["x"] }, "mbt::actionTaken": "init", "mbt::nondetPicks": {} },
    { "#meta": { index: 1 }, phase: { tag: "busy", value: { job: "build" } }, counts: { "#map": [["a", int(1)]] }, tags: { "#set": ["x"] },
      "mbt::actionTaken": "start", "mbt::nondetPicks": { job: { tag: "Some", value: "build" } } },
  ],
});

describe("Quint's ITF forms", () => {
  it("replays a trace written by Quint", async () => {
    const seen: unknown[] = [];
    let state: S = idle;
    const subject: v.MachineSubject<S, c.Infer<typeof Command>> = {
      reset: async start => { state = start; },
      run: async command => { seen.push(command); state = command.type === "start" ? busy : idle; },
      read: async () => state,
    };
    const report = await v.replayMachine(jobs, subject, { traces: [v.fromItf(quintDocument(), { schema: State })] });
    expect(report).toMatchObject({ status: "passed" });
    expect(seen).toStrictEqual([{ type: "start", job: "build" }]);
  });

  it("reads #map, #set, #tup and {tag, value} into chisel values", () => {
    expect(v.fromItf(quintDocument(), { schema: State }).states[1]).toStrictEqual({
      phase: { kind: "busy", job: "build" }, counts: { a: 1 }, tags: ["x"], "mbt::actionTaken": "start", "mbt::nondetPicks": { job: "build" } });
    expect(v.fromItf(quintDocument(), { schema: State }).states[0]!["phase"]).toStrictEqual({ kind: "idle" });
  });

  it("writes a record as #map, a sum as {tag, value} and the meta variables as Quint does", () => {
    const document = v.toItf({ start: idle, steps: [{ after: { ...busy, "mbt::actionTaken": "start", "mbt::nondetPicks": { job: "build" } } }] }, { schema: State, status: "ok" });
    expect(document["#meta"].status).toBe("ok");
    expect(document.states[0]).toMatchObject({ phase: { tag: "idle", value: { "#tup": [] } }, counts: { "#map": [["a", int(1)]] }, tags: ["x"] });
    expect(document.states[1]).toMatchObject({ phase: { tag: "busy", value: { job: "build" } }, "mbt::actionTaken": "start", "mbt::nondetPicks": { job: { tag: "Some", value: "build" } } });
  });

  it("round-trips in both directions", () => {
    const trace = { start: idle, steps: [{ after: busy }, { after: idle }] };
    const there = v.toItf(trace, { schema: State, status: "ok" });
    const back = v.fromItf(JSON.stringify(there), { schema: State });
    expect(back.states).toStrictEqual([idle, busy, idle]);
    expect(v.toItf({ start: back.states[0], steps: back.states.slice(1).map(after => ({ after })) }, { schema: State, status: "ok" })).toStrictEqual(there);
    const quint = quintDocument();
    const again = v.toItf({ start: v.fromItf(quint, { schema: State }).states[0], steps: [] }, { schema: State, status: "ok", sets: ["tags"] });
    expect(again.states[0]).toMatchObject(quint.states[0]!);
  });

  it("writes a variable named in sets as #set and refuses duplicates", () => {
    const document = v.toItf({ start: idle, steps: [] }, { schema: State, sets: ["tags"] });
    expect(document.states[0]).toMatchObject({ tags: { "#set": ["x"] } });
    expect(() => v.toItf({ start: { ...idle, tags: ["x", "x"] }, steps: [] }, { schema: State, sets: ["tags"] })).toThrow("#set");
  });

  it("reads a pick that is itself a sum through the command schema, and writes a unit case with undefined fields as an empty tuple", () => {
    const Level = c.variants("level", { low: c.object({}), high: c.object({ by: c.int() }) });
    const Cmd = c.variants("type", { set: c.object({ to: Level }) });
    const document = { ...quintDocument(), states: [{ phase: { tag: "idle", value: { "#tup": [] } }, counts: { "#map": [] }, tags: [],
      "mbt::actionTaken": "set", "mbt::nondetPicks": { to: { tag: "Some", value: { tag: "high", value: { by: int(2) } } } } }] };
    expect(v.fromItf(document, { schema: State, commandSchema: Cmd }).states[0]!["mbt::nondetPicks"]).toStrictEqual({ to: { level: "high", by: 2 } });
    const Opt = c.variants("kind", { a: c.object({ x: c.int().optional() }) });
    expect(v.toItf({ start: { v: { kind: "a", x: undefined } }, steps: [] }, { schema: c.object({ v: Opt }) }).states[0]).toMatchObject({ v: { tag: "a", value: { "#tup": [] } } });
    expect(() => v.toItf({ start: { v: { kind: "toString" } }, steps: [] }, { schema: c.object({ v: Opt }) })).toThrow("does not name a case");
  });

  it("names a value with no ITF form", () => {
    const Keyed = c.object({ at: c.record(c.string()) });
    expect(() => v.fromItf({ ...quintDocument(), states: [{ at: { "#map": [[int(1), "x"]] } }], vars: ["at"] }, { schema: Keyed })).toThrow("#map at state 0.at has a key that is not a string");
    expect(() => v.fromItf({ ...quintDocument(), states: [{ at: { "#unserializable": "x" } }], vars: ["at"] })).toThrow("#unserializable");
  });
});

describe("the status of a run", () => {
  it("writes ok for a run that held and violation for a counterexample", () => {
    expect(v.toItf({ start: idle, steps: [] }, { status: "ok" })["#meta"].status).toBe("ok");
    expect(v.toItf({ start: idle, steps: [], reason: "Invariant x" })["#meta"].status).toBe("violation");
    expect(v.toItf({ start: idle, steps: [] })["#meta"].status).toBe("ok");
    expect(v.fromItf(v.toItf({ start: idle, steps: [] }, { status: "ok" })).status).toBe("ok");
  });
});
