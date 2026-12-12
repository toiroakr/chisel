import { mkdtemp, readFile, rm, stat } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { runCommand } from "@politty/zod";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { cli } from "../src/cli.js";
import { broken as ledgerBroken, ledger, type Ledger, type LedgerCommand } from "./fixtures/tla-itf-ledger.spec.js";
import { broken } from "./fixtures/tla-itf-tally.spec.js";

const fixture = (name: string) => fileURLToPath(new URL(`fixtures/${name}`, import.meta.url));
const inDirectory = async (body: (directory: string) => Promise<void>) => {
  const directory = await mkdtemp(join(tmpdir(), "chisel-tla-itf-"));
  try { await body(directory); } finally { await rm(directory, { recursive: true, force: true }); }
};

describe("model-check --engine tla --out-itf", () => {
  it("writes the TLC counterexample as typed ITF states that replayMachine replays", async () => {
    await inDirectory(async directory => {
      const out = join(directory, "tally.itf.json");
      const result = await runCommand(cli, ["model-check", fixture("tla-itf-tally.spec.ts"), "--engine", "tla", "--out-itf", out], { captureLogs: true });
      expect(result.exitCode).toBe(1);
      expect(String(result.error)).not.toContain("--out-itf");
      const document = JSON.parse(await readFile(out, "utf8")) as v.ItfDocument;
      expect(document["#meta"]).toMatchObject({ format: "ITF", status: "violation", source: "tally", description: "count at most two" });
      const read = v.fromItf(document);
      // the audit an add emits is a step of its own, as TLC ran it
      expect(read.states.map(({ count, audits, "mbt::actionTaken": action }) => [count, audits, action])).toStrictEqual([
        [0, 0, undefined], [1, 0, "add"], [1, 1, "audit"], [3, 1, "add"]]);
    });
  });

  it("writes a trace that fromItf reads back and replayMachine replays to the same states", async () => {
    await inDirectory(async directory => {
      const out = join(directory, "ledger.itf.json");
      await runCommand(cli, ["model-check", fixture("tla-itf-ledger.spec.ts"), "--engine", "tla", "--out-itf", out], { captureLogs: true });
      const read = v.fromItf(await readFile(out, "utf8"));
      expect(read.states.map(({ total, "mbt::actionTaken": action }) => [total, action])).toStrictEqual([[0, undefined], [1, "add"], [3, "add"]]);
      let held: Ledger = { total: 0 };
      const reached: unknown[] = [];
      const report = await v.replayMachine(ledgerBroken, {
        reset: start => { held = start; },
        run: command => { held = c.runMachine(ledger, held, command as LedgerCommand).state as Ledger; reached.push(held); },
        read: () => held,
      }, { traces: [read] });
      expect(report).toStrictEqual({ status: "passed", replayed: 1, states: 3 });
      expect(reached).toStrictEqual([{ total: 1 }, { total: 3 }]);
    });
  });

  it("gives the states the chisel engine writes for a machine whose state is a number", async () => {
    await inDirectory(async directory => {
      const tla = join(directory, "tla.json");
      const native = join(directory, "native.json");
      const file = fixture("itf-counter.spec.ts");
      await runCommand(cli, ["model-check", file, "--engine", "tla", "--out-itf", tla], { captureLogs: true });
      await runCommand(cli, ["model-check", file, "--out-itf", native], { captureLogs: true });
      expect(v.fromItf(await readFile(tla, "utf8")).states).toStrictEqual(v.fromItf(await readFile(native, "utf8")).states);
    });
  });

  it("writes nothing for a machine that holds", async () => {
    await inDirectory(async directory => {
      const out = join(directory, "none.json");
      const held = fixture("matrix-columns.spec.ts");
      const result = await runCommand(cli, ["model-check", held, "--engine", "tla", "--out-itf", out], { captureLogs: true });
      expect(String(result.error ?? "")).not.toContain("--out-itf");
      expect(result.logs.entries.map(entry => String(entry.message)).join("\n")).toMatch(/: held/);
      await expect(stat(out)).rejects.toThrow();
    });
  });

  it("says so for an interleavings check, whose TLA+ report holds no trace", async () => {
    await inDirectory(async directory => {
      const out = join(directory, "shop.json");
      const result = await runCommand(cli, ["model-check", fixture("interleave-shop.spec.ts"), "--name", "unguarded shop", "--engine", "tla", "--out-itf", out], { captureLogs: true });
      expect(result.exitCode).toBe(1);
      expect(String(result.error)).toContain("(interleavings) has no TLC trace to write, so nothing was written");
      await expect(stat(out)).rejects.toThrow();
    });
  });

  it("leaves the chisel engine's file as it was", async () => {
    await inDirectory(async directory => {
      const out = join(directory, "native.json");
      await runCommand(cli, ["model-check", fixture("itf-counter.spec.ts"), "--out-itf", out], { captureLogs: true });
      const document = JSON.parse(await readFile(out, "utf8")) as v.ItfDocument;
      expect(document.states).toHaveLength(3);
      expect(document["#meta"].description).toBe("Invariant at most one failed");
    });
  });
});

describe("itfTraceOfTla", () => {
  const trace = async () => {
    const report = await v.checkMachineTla(broken);
    return report.trace!;
  };

  it("replays the trace TLC printed to the states it holds", async () => {
    const replayed = await v.itfTraceOfTla(broken, await trace(), { reason: "r" });
    expect(replayed).toMatchObject({ status: "replayed", trace: { start: { count: 0, audits: 0 }, reason: "r" } });
  });

  it("keeps the command and picks that broke a precondition when every command gives the same state", async () => {
    const State = c.object({ done: c.boolean() });
    const Command = c.variants("type", { idle: c.object({}), issue: c.object({ n: c.int().min(0).max(1) }) });
    const spec = v.specifyMachine(c.machine("issue", {
      state: State, command: Command, initial: [{ done: false }], update: state => ({ state }),
    }), { requires: { issue: (_state, command) => command.n.$eq(1) } });
    const report = await v.checkMachineTla(spec);
    expect(report).toMatchObject({ status: "broken", reason: expect.stringContaining("issue") });
    const steps = report.trace!;
    const result = await v.itfTraceOfTla(spec, steps);
    expect(result).toMatchObject({ status: "replayed", trace: { steps: [{ after: {
      done: false, "mbt::actionTaken": "issue", "mbt::nondetPicks": { n: 1 },
    } }] } });
    expect(await v.itfTraceOfTla(spec, [steps[0]!, { ...steps[1]!, last: "impossible" }]))
      .toMatchObject({ status: "refused", reason: expect.stringContaining("impossible") });
    expect(await v.itfTraceOfTla(spec, [steps[0]!, { state: steps[1]!.state, pending: steps[1]!.pending }]))
      .toMatchObject({ status: "refused", reason: expect.stringContaining("ambiguous") });
  });

  it("reports a trace the native evaluator does not reproduce, and gives no trace", async () => {
    const steps = [...await trace()];
    steps[2] = { ...steps[2]!, state: "[count |-> 2, audits |-> 1]" };
    const refused = await v.itfTraceOfTla(broken, steps);
    expect(refused.status).toBe("refused");
    expect(refused).toMatchObject({ reason: expect.stringContaining("At step 2, TLC printed state [count |-> 2, audits |-> 1]") });
    expect("trace" in refused).toBe(false);
    const start = [{ ...steps[0]!, state: "[count |-> 1, audits |-> 0]" }, ...steps.slice(1)];
    expect(await v.itfTraceOfTla(broken, start)).toMatchObject({ status: "refused", reason: expect.stringContaining("At the start") });
    expect(await v.itfTraceOfTla(broken, [])).toMatchObject({ status: "refused" });
  });

  it("refuses a trace whose pending commands the replay does not reproduce", async () => {
    const steps = [...await trace()];
    steps[1] = { ...steps[1]!, pending: "<<>>" };
    expect(await v.itfTraceOfTla(broken, steps)).toMatchObject({ status: "refused", reason: expect.stringContaining("pending <<>>") });
  });

  it("is refused for a machine with effects, whose outcome the TLC step does not name", async () => {
    const State = c.object({ done: c.boolean() });
    const Command = c.enum(["go"] as const);
    const effectful = v.specifyMachine(c.machine("effectful", {
      state: State, command: Command, initial: [{ done: false }],
      update: () => ({ effects: [c.effect("write", { done: true })] }),
    }), { invariants: [c.invariant<{ done: boolean }>("never done", state => state.done.$eq(false))] });
    const report = await v.checkMachineTla(effectful);
    expect(report.status).toBe("broken");
    expect(await v.itfTraceOfTla(effectful, report.trace!)).toMatchObject({ status: "refused", reason: expect.stringContaining("declares effects") });
  });

  it("is refused when an object state's command is no string or tagged variant, which mbt::actionTaken cannot name", async () => {
    const stepped = v.specifyMachine(c.machine("stepped", {
      state: c.object({ n: c.int().min(0).max(3) }), command: c.int().min(1).max(2), initial: [{ n: 0 }],
      update: (state, command) => ({ state: { n: c.choose<number>(state.n.$plus(command as never).$gt(3), 3, state.n.$plus(command as never)) } }),
    }), { invariants: [c.invariant<{ n: number }>("n at most one", state => state.n.$lte(1))] });
    const report = await v.checkMachineTla(stepped);
    expect(report.status).toBe("broken");
    expect(await v.itfTraceOfTla(stepped, report.trace!)).toMatchObject({ status: "refused", reason: expect.stringContaining("mbt::actionTaken cannot name") });
  });
});
