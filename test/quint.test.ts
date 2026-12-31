import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { afterAll, beforeAll, describe, expect, it } from "vitest";
import { quintSequences } from "../src/quint.js";
import { fromItf, recordingOf, replayRecording } from "../src/verification.js";

const SHOP = "test/quint-model/shop.qnt";
const main = "shopOfTwo";
let directory: string;
beforeAll(() => { directory = mkdtempSync(join(tmpdir(), "chisel-quint-")); });
afterAll(() => { rmSync(directory, { recursive: true, force: true }); });
const model = (name: string, body: string) => { const file = join(directory, `${name}.qnt`); writeFileSync(file, `module ${name} {\n${body}\n}\n`); return file; };

interface Shelf { stock: number; orders: Record<string, string>; log: string[] }
interface Move { op: string; who?: string }
// The shop of shop.qnt written a second time, to say by itself which states and steps there are.
const moved = (state: Shelf, { op, who }: Move): Shelf | undefined => {
  if (op === "take") return state.stock > 0 && !(who! in state.orders) ? { stock: state.stock - 1, orders: { ...state.orders, [who!]: "Open" }, log: [...state.log, who!] } : undefined;
  if (op === "pay") return state.orders[who!] === "Open" ? { ...state, orders: { ...state.orders, [who!]: "Paid" } } : undefined;
  return state.stock === 0 && Object.keys(state.orders).length === 2 ? state : undefined;
};
const MOVES: Move[] = [...["ann", "bob"].flatMap(who => [{ op: "take", who }, { op: "pay", who }]), { op: "" }];
const keyOf = ({ stock, orders, log }: Shelf) => JSON.stringify([stock, Object.entries(orders).sort(), log]);
const graph = () => {
  const states = new Map([1, 2].map(stock => ({ stock, orders: {}, log: [] })).map(state => [keyOf(state), state as Shelf]));
  const steps = new Set<string>();
  for (const [key, state] of states) for (const move of MOVES) {
    const next = moved(state, move);
    if (next === undefined) continue;
    states.set(keyOf(next), states.get(keyOf(next)) ?? next);
    steps.add(`${key} ${JSON.stringify(move)} ${keyOf(next)}`);
  }
  return { states: [...states.keys()].sort(), steps: [...steps].sort() };
};

const shelfOf = (state: Record<string, unknown>): Shelf => {
  const at = (name: string) => state[`${main}::shop::${name}`];
  return { stock: at("stock") as number, log: at("log") as string[],
    orders: Object.fromEntries(Object.entries(at("orders") as Record<string, { tag: string }>).map(([who, { tag }]) => [who, tag])) };
};
const recorded = (traces: readonly unknown[]) => recordingOf<Move>(traces.map(trace => fromItf(trace)), {
  state: shelfOf, command: ({ action, picks }) => ({ op: action, ...(picks["who"] === undefined ? {} : { who: picks["who"] as string }) }),
});
const stepsOf = (traces: readonly unknown[]) => new Set(recorded(traces).runs.flatMap(run => run.steps.map((step, index) =>
  `${keyOf((index === 0 ? run.state : run.steps[index - 1]!.state) as Shelf)} ${JSON.stringify(step.command)} ${keyOf(step.state as Shelf)}`)));

describe("quintSequences", () => {
  it("takes every step the model has and no other", async () => {
    const { traces, ...report } = await quintSequences(SHOP, { main });
    const { states, steps } = graph();
    expect([...stepsOf(traces)].sort()).toStrictEqual(steps);
    expect(report).toStrictEqual({ status: "complete", states: states.length, steps: steps.length, commands: traces.reduce((sum, trace) => sum + trace.states.length - 1, 0) });
  });

  it("holds every step Quint itself draws at random, written as Quint writes it", async () => {
    execFileSync(process.execPath, ["node_modules/@informalsystems/quint/dist/src/cli.js", "run", SHOP, `--main=${main}`, "--backend=typescript", "--mbt", "--seed=7",
      "--max-samples=40", "--n-traces=40", "--max-steps=6", `--out-itf=${join(directory, "run_{seq}.itf.json")}`], { stdio: "ignore" });
    const drawn = readdirSync(directory).filter(name => name.endsWith(".itf.json")).map(name => JSON.parse(readFileSync(join(directory, name), "utf8")));
    const { traces } = await quintSequences(SHOP, { main });
    expect(drawn.length).toBeGreaterThan(0);
    const taken = stepsOf(traces);
    expect([...stepsOf(drawn)].filter(step => !taken.has(step))).toStrictEqual([]);
    expect([...traces[0]!.vars].sort()).toStrictEqual([...drawn[0].vars].sort());
    const picks = (trace: { states: readonly Record<string, unknown>[] }) => Object.keys(trace.states[1]!["mbt::nondetPicks"] as object).sort();
    expect(picks(traces[0]!)).toStrictEqual(picks(drawn[0]));
  });

  it("holds code to the model through recordingOf and replayRecording", async () => {
    const { traces } = await quintSequences(SHOP, { main });
    const shop = (payTwice: boolean) => {
      let shelf: Shelf;
      return { reset: (start: Record<string, unknown>) => { shelf = shelfOf(start); }, read: () => shelf,
        run: (move: Move) => { shelf = moved(shelf, move)!; if (payTwice && move.op === "pay" && shelf.stock === 0) shelf = { ...shelf, stock: 1 }; } };
    };
    expect((await replayRecording(recorded(traces), shop(false))).status).toBe("passed");
    expect((await replayRecording(recorded(traces), shop(true))).status).toBe("failed");
  });

  it("takes each command once, or leaves variables out of telling steps apart", async () => {
    const all = await quintSequences(SHOP, { main });
    const commands = await quintSequences(SHOP, { main, cover: "every command" });
    expect(commands).toMatchObject({ status: "complete", states: all.states, steps: MOVES.length });
    expect(commands.commands).toBeLessThan(all.commands);
    expect(new Set(recorded(commands.traces).runs.flatMap(run => run.steps.map(step => JSON.stringify(step.command))))).toStrictEqual(new Set(MOVES.map(move => JSON.stringify(move))));
    const { steps } = graph();
    const without = new Set(steps.map(step => step.replaceAll(/,\[[^[\]]*\]\](?= |$)/g, "]")));
    expect(without.size).toBeLessThan(steps.length);
    expect(await quintSequences(SHOP, { main, ignore: [`${main}::shop::log`] })).toMatchObject({ status: "complete", states: all.states, steps: without.size });
  });

  it("ends a trace at maxLength and still takes every step", async () => {
    const { traces, ...report } = await quintSequences(SHOP, { main, maxLength: 3 });
    expect(report).toMatchObject({ status: "complete", steps: graph().steps.length });
    // The way to a step deeper than that is taken whole.
    expect(traces.filter(trace => trace.states.length - 1 > 3).every(trace => trace.states.length - 1 <= 5)).toBe(true);
    expect(traces.length).toBeGreaterThan((await quintSequences(SHOP, { main })).traces.length);
  });

  it("says what a limit cut", async () => {
    expect(await quintSequences(SHOP, { main, maxStates: 5 })).toMatchObject({ status: "undetermined", reason: "Reached maxStates (5) before exploring every reachable state", states: 5 });
    expect(await quintSequences(SHOP, { main, maxTries: 5 })).toMatchObject({ status: "undetermined", reason: "Reached maxTries (5) before exploring every step", states: 4, steps: 2 });
    expect(await quintSequences(SHOP, { main, maxPicks: 1 })).toMatchObject({ status: "undetermined", reason: "A nondet picks from more than maxPicks (1) values" });
    const wide = model("wide", "var n: int\naction init = n' = 0\naction step = any { all { n < 2, n' = n + 1 }, { nondet by = Int.oneOf() n' = by } }");
    expect(await quintSequences(wide)).toMatchObject({ status: "undetermined", reason: "nondet by picks from an infinite set, whose steps are left out", states: 3, steps: 2 });
  });

  it("takes every branch of an any, however low maxPicks is", async () => {
    const two = model("two", "var n: int\naction init = n' = 0\naction step = any { n' = 1, n' = 2, n' = 3 }");
    expect(await quintSequences(two, { maxPicks: 1 })).toMatchObject({ status: "complete", states: 4, steps: 12 });
  });

  it("refuses what it cannot run", async () => {
    await expect(quintSequences("test/quint-model/none.qnt")).rejects.toThrow("none.qnt");
    await expect(quintSequences(model("typed", "var n: int\naction init = n' = \"a\"\naction step = n' = n"))).rejects.toThrow(/typed\.qnt: .*unify/s);
    await expect(quintSequences(model("failing", "var n: int\naction init = n' = 0\naction step = n' = [1][5]"))).rejects.toThrow(/failing\.qnt: .*bounds/s);
    await expect(quintSequences(SHOP, { main, step: "none" })).rejects.toThrow("none");
    await expect(quintSequences(SHOP, { main, ignore: ["log"] })).rejects.toThrow(`ignore names log, which is no variable of ${SHOP} (shopOfTwo::shop::stock`);
    await expect(quintSequences(SHOP, { main, cover: "all" as "every step" })).rejects.toThrow("cover is \"every step\" or \"every command\"");
    await expect(quintSequences(SHOP, { main, quint: directory })).rejects.toThrow("needs the package @informalsystems/quint");
    mkdirSync(join(directory, "old"));
    writeFileSync(join(directory, "old/package.json"), JSON.stringify({ version: "0.30.0" }));
    await expect(quintSequences(SHOP, { main, quint: join(directory, "old") })).rejects.toThrow("is version 0.30.0");
  });

  it("leaves Quint's own simulator as it was", async () => {
    const load = createRequire(join(process.cwd(), "node_modules/@informalsystems/quint/package.json"));
    const [builtins, nondet] = [load("./dist/src/runtime/impl/builtins.js"), load("./dist/src/runtime/impl/nondet.js")];
    const before = [builtins.lazyBuiltinLambda, nondet.evalNondet];
    await quintSequences(SHOP, { main });
    expect([builtins.lazyBuiltinLambda, nondet.evalNondet]).toStrictEqual(before);
  });
});
