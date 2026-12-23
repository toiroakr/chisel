import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { sampledStarts } from "../src/initial.js";
import { cli } from "../src/cli.js";
import { runCommand } from "@politty/zod";
import { resolve } from "node:path";

// Eight commands in one order (a b c d a b c d) lead to a state that breaks an invariant, from a start with `armed` set; any other command goes back to the beginning.
// The starts, an armed flag and a number up to 99, are 200 candidates: more than the domainLimit of 150 the tests give.
const names = ["a", "b", "c", "d"] as const;
const state = c.object({ armed: c.boolean(), k: c.int().min(0).max(99), seq: c.int().min(0).max(8) });
type S = c.Infer<typeof state>;
const next = (s: any, command: any): any => {
  let seq: any = 0;
  for (let at = 7; at >= 0; at--) seq = c.choose<number>(s.seq.$eq(at).$and(command.$eq(names[at % 4]!)), at + 1, seq);
  return c.choose<number>(s.seq.$eq(8), 8, seq);
};
const ordered = c.machine("ordered", { state, command: c.enum(names), initialFrom: { schema: c.object({ armed: c.boolean(), k: c.int().min(0).max(99), seq: c.int().min(0).max(0) }) },
  update: (s, command) => ({ state: { armed: s.armed, k: s.k, seq: next(s, command) } }) });
const reached = c.invariant<S>("not all eight", s => s.armed.$eq(false).$or(s.seq.$lt(8)));
const specification = v.specifyMachine(ordered, { invariants: [reached] });
const limits = { domainLimit: 150 };

describe("checkMachine with sampleStarts, where the starts are too many to list", () => {
  it("answers undetermined at once, with 0 states, without the option", () => {
    const report = v.checkMachine(specification, limits);
    expect(report).toMatchObject({ status: "undetermined", states: 0 });
    expect(report.reason).toContain("200 candidate starts");
    expect(report.sample).toBeUndefined();
  });

  it("finds the violation of eight ordered commands from a sampled start, where a random walk of the same size does not", () => {
    const report = v.checkMachine(specification, { ...limits, sampleStarts: 4, seed: 1 });
    expect(report.status).toBe("broken");
    expect(report.counterexample!.commands).toStrictEqual(["a", "b", "c", "d", "a", "b", "c", "d"]);
    expect((report.counterexample!.start as S).armed).toBe(true);
    expect(report.sample).toStrictEqual({ starts: 3, candidates: "200", seed: 1 });
    expect(report.reason).toContain("sampled (seed 1)");
    // Four starts were drawn, three of them distinct, and the search ran at most those of 9 states each; a walk of 2000 steps over the same machine, from the same seed, finds nothing.
    expect(report.states).toBeLessThanOrEqual(27);
    // (Another seed may find it by luck: the walk needs the eight commands in a row, which is what the exhaustive search does not leave to chance.)
    expect(v.simulateMachine(specification, { ...limits, seed: 1, runs: 100, steps: 20 }).status).toBe("undetermined");
  });

  it("collects witnesses across distinct sampled starts in one queue", () => {
    const both = v.specifyMachine(ordered, { invariants: [
      c.invariant<S>("armed excluded", s => s.armed.$eq(false)),
      c.invariant<S>("unarmed excluded", s => s.armed.$eq(true)),
    ] });
    const result = v.checkMachine(both, { ...limits, sampleStarts: 32, seed: 1, counterexamples: "each law" });
    expect(result.status).toBe("broken");
    expect(result.counterexamples?.map(trace => trace.reason)).toEqual(expect.arrayContaining([
      "Initial state violates armed excluded", "Initial state violates unarmed excluded",
    ]));
    expect(v.checkMachine(both, { ...limits, sampleStarts: 32, seed: 1, counterexamples: "each law", maxCounterexamples: 1 }).counterexamples).toHaveLength(1);
  });

  it.each(["each law", "each state"] as const)("does not mark missing goals unreached with sampled %s collection", counterexamples => {
    const spec = v.specifyMachine(ordered, { reaches: [
      v.reach<S>("start", s => s.seq.$eq(0)),
      v.reach<S>("not observed", s => s.k.$eq(99)),
    ] });
    const report = v.checkMachine(spec, { ...limits, sampleStarts: 3, seed: 7, counterexamples });
    expect(report.status).toBe("undetermined");
    expect(report.reached).toMatchObject([
      { name: "start", status: "reached" },
      { name: "not observed", status: "undetermined" },
    ]);
  });

  it("answers undetermined, naming the sample and the seed and never held, when no start breaks anything", () => {
    const calm = v.specifyMachine(ordered, { invariants: [c.invariant<S>("below nine", s => s.seq.$lt(9))] });
    const report = v.checkMachine(calm, { ...limits, sampleStarts: 3, seed: 7 });
    expect(report.status).toBe("undetermined");
    expect(report.sample).toStrictEqual({ starts: 3, candidates: "200", seed: 7 });
    expect(report.states).toBe(27);
    expect(report.reason).toContain("3 sampled starts of 200 candidates (seed 7), each searched exhaustively, 27 states in all, no violation");
  });

  it("gives the same sample and answer for the same seed, and another sample for another", () => {
    const calm = v.specifyMachine(ordered, { invariants: [c.invariant<S>("below nine", s => s.seq.$lt(9))] });
    const run = (seed: number) => v.checkMachine(calm, { ...limits, sampleStarts: 3, seed });
    expect(run(7)).toStrictEqual(run(7));
    const drawn = (seed: number) => sampledStarts(ordered, 6, seed);
    expect(drawn(7)).toStrictEqual(drawn(7));
    expect(drawn(8)).not.toStrictEqual(drawn(7));
  });

  it("names a start whose search is cut off by maxStates", () => {
    const calm = v.specifyMachine(ordered, { invariants: [c.invariant<S>("below nine", s => s.seq.$lt(9))] });
    const report = v.checkMachine(calm, { ...limits, sampleStarts: 2, seed: 7, maxStates: 3 });
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("start 1 ");
    expect(report.reason).toContain("is cut off");
  });

  it("answers as before, with or without the option, where the starts fit within domainLimit", () => {
    const small = c.machine("small", { state, command: c.enum(names), initialFrom: { schema: c.object({ armed: c.boolean(), k: c.int().min(0).max(1), seq: c.int().min(0).max(0) }) },
      update: (s, command) => ({ state: { armed: s.armed, k: s.k, seq: next(s, command) } }) });
    const spec = v.specifyMachine(small, { invariants: [reached] });
    const plain = v.checkMachine(spec, { maxStates: 100 });
    expect(plain.status).toBe("broken");
    expect(v.checkMachine(spec, { maxStates: 100, sampleStarts: 2, seed: 3 })).toStrictEqual(plain);
  });

  it("refuses a seed or a count it cannot read", () => {
    expect(() => v.checkMachine(specification, { ...limits, sampleStarts: 0 })).toThrow("sampleStarts");
    expect(() => v.checkMachine(specification, { ...limits, sampleStarts: 2, seed: 1.5 })).toThrow("seed must be an integer");
  });
});

describe("model-check --sample-starts", () => {
  const file = resolve(import.meta.dirname, "fixtures/sampled.spec.ts");
  const run = (...argv: string[]) => runCommand(cli, ["model-check", file, "--domain-limit", "150", ...argv], { captureLogs: true });
  const output = (result: Awaited<ReturnType<typeof run>>) => result.logs.entries.map(entry => String(entry.message)).join("\n");
  it("is undetermined at once without it, and broken with it, with the sample in the JSON", async () => {
    const plain = await run();
    expect(output(plain)).toContain("undetermined (0 states");
    const sampled = await run("--sample-starts", "4", "--seed", "1", "--json");
    expect(sampled.exitCode).toBe(1);
    expect(JSON.parse(output(sampled))).toMatchObject([{ status: "broken", sample: { starts: 3, candidates: "200", seed: 1 } }]);
  });
  it("takes --seed as the seed of the draw, not as --simulate, and refuses it with --simulate, --mutate and the TLA+ engine", async () => {
    expect(output(await run("--sample-starts", "2", "--seed", "7"))).toContain("2 sampled starts of 200 candidates (seed 7)");
    expect((await run("--sample-starts", "2", "--simulate")).exitCode).toBe(1);
    expect((await run("--sample-starts", "2", "--mutate")).exitCode).toBe(1);
    expect((await run("--sample-starts", "2", "--engine", "tla")).exitCode).toBe(1);
  });
});

it("validates fairness before returning an initially broken Always law", () => {
  const machine = c.machine("invalid fairness", {
    state: c.boolean(), command: c.variants("type", { go: c.object({}) }), initial: [false],
    update: state => ({ state }),
  });
  const specification = v.specifyMachine(machine, {
    liveness: [v.always<boolean>("never false", state => state.$eq(true))],
    fair: ["go"],
  });
  // A deserialized or manually constructed specification can bypass declaration-time validation.
  expect(() => v.checkMachine({ ...specification, fair: ["missing"] })).toThrow("Machine invalid fairness declares no command missing");
});

it("collects an initially broken Always law before a longer successor witness", () => {
  const machine = c.machine("initial always", {
    state: c.boolean(), command: c.boolean(), initial: [false],
    update: state => ({ state }),
  });
  const report = v.checkMachine(v.specifyMachine(machine, { liveness: [v.always<boolean>("never false", state => state.$eq(true))] }),
    { counterexamples: "each law" });
  expect(report.counterexamples).toMatchObject([{ reason: "Always never false broken: it does not hold after these commands, which is a finite run, so there is no loop", commands: [] }]);
});
