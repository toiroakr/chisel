import { describe, expect, it } from "vitest";
import { Decimal } from "decimal.js";
import * as c from "../src/index.js";
import { effect, keep, machine, same, specify } from "../src/plain.js";
import { mutants, terms, Unread } from "../src/lift.js";
import { attach } from "../src/source.js";
import { runMachineOutcomes } from "../src/verification.js";
import { checks, mulberry32, sampler } from "../src/world.js";

// What JavaScript says of each of these is easy to read wrongly: each is read as the function answers, or refused.
const State = c.object({
  log: c.array(c.enum(["x", "y"])).max(3), n: c.int().min(0).max(14), on: c.boolean(), k: c.enum(["x", "y"]).optional(), dig: c.enum(["0", "1"]), str: c.string(),
  t: c.object({ m: c.int().min(0).max(3), u: c.object({ w: c.int().min(0).max(1) }).optional() }).optional(),
  ll: c.array(c.object({ in: c.array(c.enum(["x", "y"])).max(2) })).max(2), a: c.int().min(0), b: c.int().min(0), z: c.int64(), q: c.number(),
  price: c.decimal(2), ps: c.array(c.decimal(2)).max(2), cur: c.object({ q: c.int().min(0).max(1) }), os: c.array(c.object({ q: c.int().min(0).max(1) })).max(2),
});
const Command = c.variants("type", { go: c.object({}) });
const start: c.Infer<typeof State> = { log: [], n: 0, on: false, dig: "0", str: "", ll: [], a: 0, b: 0, z: 0n, q: 0, price: new Decimal(0), ps: [], cur: { q: 0 }, os: [] };
const PRELUDE = `const TAB = { x: 1, y: 2 }, LIST = ["p", "q"];\n`;
function specified(update: string, law: string) {
  const functions = new Function("keep", "same", "effect", `${attach(`${PRELUDE}const update = ${update};\nconst law = ${law};\n`, "written.js")}return { update, law };`)(keep, same, effect) as { update: never; law: never };
  return specify(machine("written", { state: State, command: Command, initial: [start], update: functions.update }), { invariants: { law: functions.law } });
}
// "refused", or "read" where every answer over many states is the function's, an assumption failing wherever it throws.
function reading(update: string, law: string, given: readonly Partial<Record<keyof typeof start, unknown>>[] = []): string {
  const spec = specified(update, law);
  let read;
  try { read = terms(spec); } catch (error) { if (error instanceof Unread) return "refused"; throw error; }
  const draw = sampler(State as never, [], mulberry32(7)), command = { type: "go" } as const;
  const ran = (run: () => unknown) => { try { return { answer: run() }; } catch { return "throws"; } };
  for (const state of [...given.map(one => ({ ...start, ...one })), ...Array.from({ length: 1500 }, () => draw())] as c.Infer<typeof State>[]) {
    for (const [what, scope, ask] of [["update", { state, command }, (one: typeof spec) => outcomesOf(one.machine, state, command)], ["law", state, (one: typeof spec) => checks(one.invariants[0]!.holds, state)]] as const) {
      if (read.assumes.some(one => one.in === what && ran(() => checks(one.holds, scope)) !== "throws" ? !checks(one.holds, scope) : one.in === what)) continue;
      expect(ran(() => ask(read.specification)), `${what} of ${law}\n${update}`).toStrictEqual(ran(() => ask(spec)));
    }
  }
  return "read";
}
function outcomesOf(...asked: Parameters<typeof runMachineOutcomes>) { const outcomes = runMachineOutcomes(...asked); if (outcomes.some(one => one.error !== undefined)) throw new Error("stopped"); return outcomes; }
const stays = "s => ({ state: s })", holds = "s => true";

describe("a law is read as its function answers, or refused", () => {
  it.each<[string, string, Partial<Record<keyof typeof start, unknown>>?]>([
    ["s => !s.log.some((k, i) => i > 0 && k === 'x')", "refused"],
    ["s => s.log.every((...all) => all.length === 3)", "refused"],
    ["s => [1, 2].reduce((a, b, i, all) => a && all !== undefined && (s.on || i > 0), true)", "read"],
    ["s => s.n !== 14 || !s.log.includes(s.log[5])", "read", { n: 14, log: ["x"] }],
    ["s => s.log.includes(s.k)", "read"],
    ["s => s.ll.some(l => l.in.includes(s.log[s.n]))", "read", { ll: [{ in: ["x"] }], n: 5 }],
    ["s => s.log.length === 0 || s.log.includes('y', 1)", "refused"],
    ["s => ['x', 'y'].includes(s.log[0], 1)", "refused"],
    ["s => s.n < 13 || s.log.at(s.n - 14) !== 'x'", "refused"],
    ["s => s.log.at(s.on ? -1 : 0) === 'x'", "refused"],
    ["s => s.log.at(s.n) === 'x'", "read"],
    ["s => ['x'].concat(s.log).length < 3", "refused"],
    ["s => 'a'.concat(s.log[0] ?? 'q') === 'aq'", "refused"],
    ["s => s.os.includes(s.cur)", "refused"],
    ["s => s.os.includes({ q: 1 })", "refused"],
    ["s => s.ps.includes(s.price)", "refused"],
    ["s => s.t?.u!.w === 1".replace("!", ""), "read", { t: { m: 1 } }],
    ["s => s.a + s.b - s.b === s.a", "read", { a: Number.MAX_SAFE_INTEGER, b: 2 }],
    ["s => s.a + 3 > s.a + 2", "read", { a: Number.MAX_SAFE_INTEGER }],
    ["s => ['p', 'q'][s.dig] === 'q'", "refused"],
    ["s => LIST[s.str] === 2", "refused"],
    ["s => LIST[s.n] === 'q'", "read"],
    ["s => !!TAB[s.str]", "read", { str: "constructor" }],
    ["s => TAB[s.k ?? 'x'] === 1", "read"],
    ["s => same(s.price, 1) || same(s.price, '1')", "read", { price: new Decimal(1) }],
    ["s => s.z === 0 || same(s.q, s.z)", "read"],
    ["s => 'm' in s.t", "read"],
    ["s => Object.keys(s.t).length === 1", "refused"],
    ["s => 'toString' in s.cur", "refused"],
    ["s => Object.hasOwn(TAB, 'toString') || Object.hasOwn(s.cur, 'toString')", "read"],
    ["s => s.t ? true : [1].map(() => s.t.m).length === 1", "read"],
    ["s => s.t ? true : !Number.isInteger(s.t.m)", "read"],
    ["s => { if (s.on) void s.t.m; return true; }", "read"],
    ["s => s.on || [].reduce((a, b) => a)", "read"],
    ["s => s.log.every(k => { if (k === 'y') throw new Error('e'); return true; })", "read", { log: ["y"] }],
    ["s => s.log.some(k => { throw new Error('e'); })", "read", { log: ["y"] }],
    ["s => -0 === 0 && NaN !== NaN && s.on", "read"],
    ["s => { const h = () => s.on; return go(); function go() { return h(); } }", "refused"],
    ["s => { function go() { return h() === 2; } function h() { return s.on ? 2 : 1; } return go(); }", "read"],
    ["s => { const late = s.on ? 1 : 2; function go() { return late === 1; } return go(); }", "read"],
    ["s => { const mk = () => { if (s.on) {} const n = s.on ? 1 : 2; if (!s.on) throw new Error('e'); return () => n; }; return mk()() === 1; }", "read", { on: true }],
    ["s => { const { m } = s.t; return s.on || m === 1; }", "read"],
    ["s => { const {} = s.t; return true; }", "read"],
    ["s => s.t?.u?.w === 1 && (s.t?.u).w === 1", "read"],
    ["s => { const f = s.on ? () => 1 : undefined; return f?.() === 1; }", "read"],
  ])("%s", (law, expected, state) => { expect(reading(stays, law, state === undefined ? [] : [state])).toBe(expected); });
});

describe("an update is read as its function answers, or refused", () => {
  it.each<[string, string]>([
    ["s => ({ effects: [effect('e', { ...s, on: true }, s.n > 11 ? { failure: { ...s, n: 0 } } : {})] })", "read"],
    ["s => ({ effects: [effect('e', { ...s, on: true }, { ...(s.on ? { failure: { ...s, n: 0 } } : {}), ifUnchanged: s.on })] })", "read"],
    ["s => ({ effects: [effect('e', { ...s, on: true }, { failure: s.on ? { ...s, n: 0 } : undefined })] })", "read"],
    ["s => { const cleared = { ...s, t: undefined, n: 3 }; return { state: { ...s, ...keep(cleared, ['t', 'n']) } }; }", "read"],
    ["s => { if (!s.t) { const free = { ...s }; return { state: { t: { m: 3 }, ...free } }; } return { state: s }; }", "read"],
    ["s => { if (s.t) return { state: s }; const { m } = s.t; return { state: { ...s, n: 3 } }; }", "read"],
    ["s => ({ state: { ...s, b: s.a + s.b - s.b } })", "read"],
    ["s => ({ state: { ...s, log: ['x'].concat(s.k ?? 'y') } })", "refused"],
    ["s => ({ state: { ...s, cur: { __proto__: { q: 1 }, q: 0 } } })", "refused"],
  ])("%s", (update, expected) => { expect(reading(update, holds)).toBe(expected); });
});

describe("mutants", () => {
  it("say what a mutant assumes, and tell apart two functions of one text", () => {
    const thrown = [...mutants(specified("s => { if (s.t) return { state: { ...s, n: s.t.m } }; return { state: s }; }", holds))].find(one => one.description.includes("negated"))!;
    expect(thrown.assumes.map(one => one.condition)).toStrictEqual(['hasKey($.state, "t")']);
    const both = [...mutants(specified("s => {\nconst a = (n) => n > 1;\nconst b = (n) => n > 1;\nreturn a(s.n) || b(s.a) ? { state: s } : { state: start };\n}".replace("start", "{ ...s, n: 0 }"), holds))];
    expect(both.filter(one => one.description.includes("> becomes >=")).length).toBe(2);
  });
});
