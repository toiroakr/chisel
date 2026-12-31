import { mkdtemp, readFile, readdir, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { runCommand } from "@politty/zod";
import { describe, expect, it } from "vitest";
import { cli } from "../src/cli.js";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const Notes = c.int().min(0).max(2);
const State = c.object({ status: c.enum(["open", "paid", "closed"]), notes: Notes });
const Command = c.variants("op", { pay: c.object({}), close: c.object({}), note: c.object({}), look: c.object({}) });
type State = c.Infer<typeof State>;
type Command = c.Infer<typeof Command>;
const written = (refuse: (reason: string) => object) => c.machine<State, Command>("order", {
  state: State, command: Command, initial: [{ status: "open", notes: 0 }],
  update: (state, command) => c.matchValue<typeof Command, any>(Command, command, {
    pay: () => c.choose(state.status.$eq("open"), { state: { ...state, status: "paid" } }, refuse("only an open order is paid")),
    close: () => c.cond<any>([[state.status.$eq("closed"), refuse("already closed")], [state.status.$eq("open"), refuse("not paid")]], { state: { ...state, status: "closed" } }),
    note: () => c.bind(Notes, state.notes, n => c.choose(n.$lt(2), { state: { ...state, notes: c.arithmetic("add", n, 1) } }, refuse("two notes at most"))),
    look: () => ({ state }),
  }),
});
const order = written(refused => ({ refused }));
const op = (name: Command["op"]) => ({ op: name }) as Command;
const start: State = { status: "open", notes: 0 };

describe("a command the machine refuses", () => {
  it("leaves the state as it was and says why, where an accepted one that changes nothing says nothing", () => {
    expect(c.runMachine(order, start, op("close"))).toStrictEqual({ state: start, steps: [{ command: op("close"), before: start, after: start, refused: "not paid" }] });
    expect(c.runMachine(order, start, op("look")).steps[0]).not.toHaveProperty("refused");
    expect(c.runMachine(order, start, op("pay")).steps[0]).not.toHaveProperty("refused");
    expect(c.runMachine(order, { status: "open", notes: 2 }, op("note")).steps[0]!.refused).toBe("two notes at most");
  });

  it("reaches production through driveMachine", async () => {
    expect((await c.driveMachine(order, start, op("close"), { perform: () => undefined })).steps[0]!.refused).toBe("not paid");
  });

  it("is read by every analysis as the update that leaves the state", () => {
    const stays = c.machine<State, Command>("order", { state: State, command: Command, initial: [start], update: (state, command) => c.matchValue<typeof Command, any>(Command, command, {
      pay: () => c.choose(state.status.$eq("open"), { state: { ...state, status: "paid" } }, { state }),
      close: () => c.cond<any>([[state.status.$eq("closed"), { state }], [state.status.$eq("open"), { state }]], { state: { ...state, status: "closed" } }),
      note: () => c.bind(Notes, state.notes, n => c.choose(n.$lt(2), { state: { ...state, notes: c.arithmetic("add", n, 1) } }, { state })),
      look: () => ({ state }),
    }) });
    const laws = { invariants: [c.invariant<State>("few", state => state.notes.$lte(2))] };
    expect(v.checkMachine(v.specifyMachine(order, laws))).toStrictEqual(v.checkMachine(v.specifyMachine(stays, laws)));
    expect(v.checkMachine(v.specifyMachine(order, laws))).toMatchObject({ status: "held", states: 9 });
    expect(v.diagramMachine(v.specifyMachine(order, laws))).toStrictEqual(v.diagramMachine(v.specifyMachine(stays, laws)));
    const told = (machine: typeof order) => (v.toTla(v.specifyMachine(machine, laws)) as { module?: string }).module?.replace(/local_?\d+/gi, "local");
    expect(told(order)).toBe(told(stays));
  });

  it("is written with its reason and nothing beside it", () => {
    const build = (leaf: object) => () => c.machine("odd", { state: State, command: Command, initial: [start], update: ((state: any, _command: any) => c.choose(state.notes.$eq(0), { state }, leaf as never)) as never });
    expect(build({ refused: "" })).toThrow('Machine odd refuses a command without saying why: write the reason as a text, { refused: "already shipped" }');
    expect(build({ refused: true })).toThrow("Machine odd refuses a command without saying why");
    expect(build({ refused: "no", state: start })).toThrow("Machine odd refuses a command (no) and writes state beside it: a refused command leaves the state as it was and does nothing else");
  });
});

describe("replaying a machine that refuses commands", () => {
  const code = (change: { readonly silent?: boolean; readonly strict?: boolean; readonly answers?: boolean } = {}) => {
    let state = start;
    const no = (reason: string) => { if (change.silent) return undefined; if (change.answers) return reason; throw new Error(reason); };
    return { reset: (to: State) => { state = to; }, read: () => state, run: (command: Command) => {
      switch (command.op) {
        case "pay": if (state.status !== "open") return no("only an open order is paid"); state = { ...state, status: "paid" }; return;
        case "close": if (state.status !== "paid") return no(state.status === "open" ? "not paid" : "already closed"); state = { ...state, status: "closed" }; return;
        case "note": if (state.notes === 2) return no("two notes at most"); state = { ...state, notes: state.notes + 1 }; return;
        default: if (change.strict && state.status === "closed") throw new Error("closed"); return;
      }
    } };
  };

  it("holds the code to throwing where the machine refuses, and only there", async () => {
    expect(await v.replayMachine(order, code())).toMatchObject({ status: "passed" });
    expect(await v.replayMachine(order, code({ silent: true }))).toMatchObject({ status: "failed", failure: { reason: expect.stringMatching(/did not throw although the machine refuses it \(not paid\)$/) } });
    expect(await v.replayMachine(order, code({ strict: true }))).toMatchObject({ status: "failed", failure: { reason: expect.stringMatching(/threw "closed" although the machine runs it$/) } });
  });

  it("hands the reason to answers, for code that answers a refusal", async () => {
    const answers = { answers: ({ refused }: { readonly refused?: string }) => refused };
    expect(await v.replayMachine(order, code({ answers: true }), answers)).toMatchObject({ status: "passed" });
    expect(await v.replayMachine(order, code({ silent: true }), answers)).toMatchObject({ status: "failed", failure: { reason: expect.stringContaining("run answers undefined but answers gives \"not paid\"") } });
  });
});

describe("the runs a simulation keeps", () => {
  const specification = v.specifyMachine(order, { invariants: [c.invariant<State>("few", state => state.notes.$lte(2))] });

  it("are the first that broke nothing, each a run of the machine", () => {
    const report = v.simulateMachine(specification, { runs: 10, steps: 6, traces: 3 });
    expect(report).toMatchObject({ status: "undetermined", runs: 10, steps: 60 });
    expect(report.traces!.map(trace => [trace.commands.length, trace.reason])).toStrictEqual([[6, "Sampled run 1"], [6, "Sampled run 2"], [6, "Sampled run 3"]]);
    for (const trace of report.traces!) {
      let state = trace.start;
      for (const [index, command] of trace.commands.entries()) {
        const run = c.runMachine(order, state, command);
        expect(run.steps).toStrictEqual([trace.steps[index]]);
        state = run.state;
      }
    }
    const { traces: _traces, ...rest } = report;
    expect(v.simulateMachine(specification, { runs: 10, steps: 6 })).toStrictEqual(rest);
    expect(() => v.simulateMachine(specification, { traces: 0 })).toThrow("traces must be a positive safe integer");
  });

  it("hold only commands the machine takes with draw accepted, and end where it takes none", () => {
    const accepted = v.simulateMachine(specification, { runs: 20, steps: 8, traces: 20, draw: "accepted" }).traces!;
    expect(accepted.flatMap(trace => trace.steps).filter(step => step.refused !== undefined)).toStrictEqual([]);
    expect(accepted.some(trace => trace.commands.some(command => command.op === "look"))).toBe(true);
    // Without a refusal written, a command that changes nothing is none the machine takes: two notes, a payment and a close are all there is.
    const stays = c.machine<State, Command>("stays", { ...order, update: () => order.update as never } as never);
    const moves = v.simulateMachine(v.specifyMachine(stays, {}), { runs: 20, steps: 8, traces: 20, draw: "accepted" }).traces!;
    expect(new Set(moves.map(trace => trace.commands.length))).toStrictEqual(new Set([4]));
  });

  it("are still checked where a command is not taken", () => {
    const strict = v.specifyMachine(order, { requires: { close: (state: any) => state.status.$ne("open") } as never });
    expect(v.simulateMachine(strict, { draw: "accepted" }).status).toBe("broken");
  });

  it("are written as ITF by model-check, with the commands taken", async () => {
    const dir = await mkdtemp(join(tmpdir(), "chisel-traces-"));
    try {
      const file = join(dir, "spec.ts");
      await writeFile(file, `import * as c from ${JSON.stringify(resolve("src/index.ts"))}; import * as v from ${JSON.stringify(resolve("src/verification.ts"))};
export const spec = v.specifyMachine(c.machine("counter", { state: c.object({ n: c.int().min(0).max(9) }), command: c.enum(["up", "reset"]), initial: [{ n: 0 }],
  update: (state, command) => c.choose(command.$eq("up").$and(state.n.$lt(9)), { state: { n: c.arithmetic("add", state.n, 1) } }, c.choose(state.n.$eq(0), { refused: "already zero" }, { state: { n: 0 } })) as never }), {});`);
      const result = await runCommand(cli, ["model-check", file, "--simulate", "--runs", "4", "--steps", "3", "--traces", "2", "--draw", "accepted", "--out-itf", join(dir, "run.itf.json"), "--mbt"], { captureLogs: true });
      expect(String(result.error)).toContain("undetermined result");
      expect((await readdir(dir)).sort()).toStrictEqual(["run.itf.0.counter.json", "run.itf.1.counter.json", "spec.ts"]);
      const trace = v.fromItf(await readFile(join(dir, "run.itf.0.counter.json"), "utf8"));
      expect(trace).toMatchObject({ status: "ok" });
      expect(trace.states).toHaveLength(4);
      expect(trace.states[1]).toMatchObject({ n: 1, "mbt::actionTaken": "up" });
      const outside = await runCommand(cli, ["model-check", file, "--traces", "2"], { captureLogs: true });
      expect(String(outside.error)).toContain("--traces and --draw are only used with --simulate or --seed");
    } finally { await rm(dir, { recursive: true, force: true }); }
  });
});
