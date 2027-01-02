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
  bs: c.array(c.boolean()).max(2), ns: c.array(c.int()).max(3), ss: c.array(c.string()).max(2), zs: c.array(c.int64()).max(2), rs: c.array(c.record(c.int())).max(2), day: c.jsDate(), days: c.array(c.jsDate()).max(2),
  more: c.object({ l: c.array(c.int().min(0).max(3)).max(3) }).optional(),
  vs: c.array(c.variants("at", { idle: c.object({}), busy: c.object({ i: c.int().min(0).max(3) }) })).max(2),
});
const Command = c.variants("type", { go: c.object({}) });
const start: c.Infer<typeof State> = { log: [], n: 0, on: false, dig: "0", str: "", ll: [], a: 0, b: 0, z: 0n, q: 0, price: new Decimal(0), ps: [], cur: { q: 0 }, os: [], bs: [], ns: [], ss: [], zs: [], rs: [], day: new Date(0), days: [], vs: [] };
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
      // The one that answers the same whatever the state is not what is asked about.
      if (what === "update" ? update === stays : law === holds) continue;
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
    ["s => !s.log.some((k, i) => i > 0 && k === 'x')", "read"],
    ["s => s.log.filter((k, i) => i + 1 < s.log.length).length < 1", "read", { log: ["x", "y"] }],
    ["s => s.log.filter(k => { if (k === 'y') throw new Error('e'); return true; }).length < 2", "read", { log: ["y", "x"] }],
    ["s => s.log.map(k => { throw new Error('e'); }).length < 1", "read", { log: ["y"] }],
    ["s => { if (s.log.filter(k => k === 'x').length > 1) throw new Error('e'); return true; }", "read", { log: ["x", "x"] }],
    ["s => s.log.map(Boolean).length < 2", "refused"],
    ["s => s.log.reduce((last, k) => k, undefined) !== 'x'", "read", { log: ["y", "x"] }],
    ["s => { const l = s.log.map(k => ({ k, d: s.on ? 1 : undefined })); return l.some(o => 'd' in o); }", "refused"],
    ["s => { const o = s.log.map(k => ({ k, d: s.on ? 1 : undefined })).find(o => o.k === 'x'); return !o || Object.keys(o).length === 2; }", "refused"],
    ["s => { const o = s.log.map(k => ({ k, d: s.on ? 1 : undefined })).find(o => o.k === 'x'); return !o || ({ d: 5, ...o }).d !== 5; }", "refused"],
    ["s => { const l = [...s.log.filter(k => k === 'x'), 'y']; return same(l, ['y']) || same([...l, 'x'], ['x', 'y', 'x']); }", "read", { log: ["x", "x"] }],
    ["s => { const w = s.log.filter(k => k === 'x').map(k => k + '!'); return !same([...w, ...w], ['x!', 'x!']); }", "read", { log: ["x", "y"] }],
    ["s => s.ll.every(l => l.in.filter(k => k === 'x').length < 2)", "read", { ll: [{ in: ["x", "x"] }] }],
    ["s => s.ll.flatMap(l => l.in).length < 2", "read", { ll: [{ in: ["x"] }, { in: ["y"] }] }],
    ["s => s.ll.reduce((n, l) => n + l.in.length, 0) < 2", "read", { ll: [{ in: ["x"] }, { in: ["y"] }] }],
    ["s => s.ll.map(l => l.in.length).every((n, i) => n > i)", "read", { ll: [{ in: ["x"] }, { in: ["y"] }] }],
    ["s => s.log.reduce((m, k) => k === 'x' ? { ...m, x: m.x + 1 } : m, { x: 0, y: 1 }).x < 2", "read", { log: ["x", "x"] }],
    ["s => s.on ? true : s.log.filter(k => k === s.t?.k).length < 1", "read"],
    ["s => s.log.find((k, i) => i === 1) === undefined", "read", { log: ["x", "y"] }],
    ["s => s.log.filter(k => false).every(k => k === 'z')", "read"],
    ["s => s.log.filter(k => false).concat(s.log)[0] !== 'y'", "read", { log: ["y"] }],
    ["s => !s.ss.map(x => x + '\\u0301').includes('\\u00e9')", "refused"],
    ["s => s.ss.reduce((a, x) => a + x, '') !== '\\uac00'", "refused"],
    ["s => s.log.filter(k => false).at(0) === undefined", "read"],
    ["s => s.log.filter(k => false).indexOf('x') === -1", "read"],
    ["s => s.log.filter(k => false).join() === ''", "read"],
    ["s => s.log.filter(k => false).push('x') === 1", "refused"],
    ["s => s.log.filter(k => false).reduce((a, b) => a) === undefined", "refused"],
    ["s => !s.bs.includes(true)", "read", { bs: [true] }],
    ["s => !s.log.map(k => k === 'x').includes(true)", "read", { log: ["x"] }],
    ["s => !s.log.map(k => 'c').includes('c')", "read", { log: ["x"] }],
    ["s => s.ns.reduce((m, x) => Math.max(m, x), -Infinity) < 2", "refused"],
    ["s => !s.log.map(k => []).map(l => l.length).includes(0)", "read", { log: ["x"] }],
    ["s => s.log.map(k => ({ a: [] })).find(o => true)?.a.length !== 0", "read", { log: ["x"] }],
    ["s => s.ns.some(same)", "refused"],
    ["s => s.ns.filter(same).length === 0", "refused"],
    ["s => s.log.filter(async k => false).length === 0", "refused"],
    ["s => s.log.map(k => k === 'x' ? { a: 1, b: 2 } : { b: 2, a: 1 }).every(o => Object.keys(o)[0] === 'a')", "refused"],
    ["s => s.log.map(k => ({ $eq: k })).some(o => o.$eq === 'x')", "refused"],
    ["s => s.log.map(k => k === 'x' ? { a: [] } : {}).length < 2", "read", { log: ["x", "y"] }],
    ["s => (s.ns[s.n] ?? 0) + 1 > 2", "refused"],
    ["s => [, s.on].length === 2", "refused"],
    ["s => s.vs.map(v => v.at === 'busy' ? { ...v, i: 0 } : v).every(v => v.at === 'idle' || v.i > 0)", "read", { vs: [{ at: "busy", i: 2 }] }],
    ["s => s.vs.reduce((m, v) => v, { at: 'idle' }).at === 'idle'", "read", { vs: [{ at: "busy", i: 2 }] }],
    ["s => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].filter(n => s.ns.includes(n)).concat(s.ns).length < 3", "read", { ns: [1, 2] }],
    ["s => [1, 2, 3, 4, 5].map(n => s.ns.filter(m => m === n).length).every(n => n < 2)", "read", { ns: [1, 1] }],
    ["s => { const w0 = s.log; const w1 = w0.length > 1 ? w0.filter((k, i) => i > 0) : w0; const w2 = w1.length > 1 ? w1.filter((k, i) => i > 0) : w1; const w3 = w2.length > 1 ? w2.filter((k, i) => i > 0) : w2; const w4 = w3.length > 1 ? w3.filter((k, i) => i > 0) : w3; const w5 = w4.length > 1 ? w4.filter((k, i) => i > 0) : w4; const w6 = w5.length > 1 ? w5.filter((k, i) => i > 0) : w5; return w6.length < 1; }", "read", { log: ["x", "y"] }],
    ["s => { const w0 = s.log; const w1 = w0.filter(k => w0.length > 1); const w2 = w1.filter(k => w1.length > 1); const w3 = w2.filter(k => w2.length > 1); const w4 = w3.filter(k => w3.length > 1); const w5 = w4.filter(k => w4.length > 1); const w6 = w5.filter(k => w5.length > 1); const w7 = w6.filter(k => w6.length > 1); const w8 = w7.filter(k => w7.length > 1); return w8.length < 1; }", "read", { log: ["x", "y"] }],
    ["s => (s.more?.l ?? []).filter(n => n > 0).length < 2", "read", { more: { l: [1, 2] } }],
    ["s => !(s.more?.l ?? []).map(n => n + 1).includes(2)", "read", { more: { l: [1] } }],
    ["s => { const w = s.more ? s.more.l.filter(n => n > 0) : []; return s.ns.every(n => !w.includes(n)); }", "read", { more: { l: [1] }, ns: [1] }],
    ["s => { const w = s.more ? s.more.l.filter(n => n > 0) : undefined; return !s.ns.some(n => w !== undefined && w.length > n); }", "read", { more: { l: [1] }, ns: [0] }],
    ["s => { const w = s.on ? s.ns.map(n => n + 9007199254740991) : []; return s.on || s.log.filter(m => w.length > 0).length < 1; }", "read", { ns: [1], log: ["x"] }],
    ["s => s.log.filter(k => k === 'x').every(k => { if (s.on) throw new Error('e'); return true; })", "read", { on: true, log: ["y", "x"] }],
    ["s => s.log.map(k => ({ k })).every(o => { if (o.k === 'x') throw new Error('e'); return true; })", "read", { log: ["y", "x"] }],
    ["s => s.on || s.ns.every(v => { throw new Error('e'); })", "read", { on: true, ns: [1] }],
    ["s => s.log.map(k => k === 'x' ? { o: { a: 1, b: 2 } } : { o: { b: 2, a: 1 } }).every(w => Object.keys(w.o)[0] === 'a')", "refused"],
    ["s => s.log.map(k => k === 'x' ? { o: { a: 1, b: 2 } } : { o: { b: 2, a: 1 } }).every(w => w.o.a < 1)", "read", { log: ["x"] }],
    ["s => s.vs.map(v => v.at === 'busy' ? { i: 0, at: 'busy' } : v).every(v => Object.keys(v)[0] === 'at')", "refused"],
    ["s => s.vs.map(v => v.at === 'busy' ? { i: 0, at: 'busy' } : v).every(v => v.at === 'idle')", "read", { vs: [{ at: "busy", i: 2 }] }],
    ["s => s.log.filter(k => k === 'x').length < 2", "read", { log: ["x", "x"] }],
    ["s => s.log.filter((k, i) => i !== s.log.findIndex(l => l === 'x')).length < 2", "read", { log: ["x", "y"] }],
    ["s => s.log.findIndex(k => k === 'y') !== 1", "read", { log: ["x", "y"] }],
    ["s => s.log.find(k => k !== 'x') !== 'y'", "read", { log: ["x", "y"] }],
    ["s => s.log.reduce((n, k, i) => k === 'x' ? n + i : n, 0) < 1", "read", { log: ["y", "x"] }],
    ["s => same(s.log.map(k => ({ k })), [{ k: 'x' }, ...s.log.slice(0, 0).map(k => ({ k }))])", "read", { log: ["x"] }],
    ["s => !same([...s.log.map(k => ({ k, on: s.on })), { k: 'x', on: true }], [{ k: 'x', on: true }, ...s.log.map(k => ({ k, on: s.on }))])", "read", { log: ["y", "x"], on: false }],
    ["s => s.log.flatMap((k, i) => i > 0 ? [k, k] : []).length !== 2", "read", { log: ["x", "y"] }],
    ["s => s.log.some(k => s.log.filter(l => l === k).length > 1) === false", "read", { log: ["x", "x"] }],
    ["s => s.log.every(k => s.log.map(l => l + k).includes('xy') === false)", "read", { log: ["x", "y"] }],
    ["s => s.on || s.log.filter(k => k !== 'x').every(k => k === 'y')", "read", { log: ["x"] }],
    ["s => s.log.reduce((open, k) => open.some(o => o === k) ? open.filter(o => o !== k) : [...open, k], []).length < 2", "read", { log: ["x", "y"] }],
    ["s => [1, 2].filter(n => s.on || n === 2).length === 1", "read"],
    ["s => { const at = s.log.findIndex(k => k === 'y'); return at < 0 || s.log[at] === 'y'; }", "read", { log: ["x", "y"] }],
    ["s => s.log.every((...all) => all.length === 3)", "refused"],
    ["s => [1, 2].reduce((a, b, i, all) => a && all !== undefined && (s.on || i > 0), true)", "read"],
    ["s => s.n !== 14 || !s.log.includes(s.log[5])", "read", { n: 14, log: ["x"] }],
    ["s => s.log.includes(s.k)", "read"],
    ["s => s.ll.some(l => l.in.includes(s.log[s.n]))", "read", { ll: [{ in: ["x"] }], n: 5 }],
    ["s => s.log.length === 0 || s.log.includes('y', 1)", "refused"],
    ["s => ['x', 'y'].includes(s.log[0], 1)", "refused"],
    ["s => s.n < 13 || s.log.at(s.n - 14) !== 'x'", "refused"],
    ["s => s.log.at(s.on ? -1 : 0) === 'x'", "read", { on: true, log: ["y", "x"] }],
    ["s => s.log.at(s.n) === 'x'", "read"],
    ["s => ['x'].concat(s.log).length < 3", "read"],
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
  ])("%s", (law, expected, state) => { expect(reading(stays, law, state === undefined ? [] : [state])).toBe(expected); }, 30_000);
});

describe("an update is read as its function answers, or refused", () => {
  it.each<[string, string]>([
    ["s => ({ state: { ...s, vs: [...s.vs, { at: 'busy', i: 1 }] } })", "read"],
    ["s => ({ state: { ...s, vs: [...s.vs, { at: 'idle' }] } })", "read"],
    ["s => ({ state: { ...s, ps: [...s.ps, s.price] } })", "read"],
    ["s => ({ state: { ...s, zs: [...s.zs, 1n, s.z] } })", "read"],
    ["s => ({ state: { ...s, rs: [...s.rs, {}, { a: 1 }] } })", "read"],
    ["s => ({ state: { ...s, days: [...s.days, s.day] } })", "read"],
    ["s => ({ state: { ...s, vs: s.vs.map(v => v.at === 'busy' ? { ...v, i: 0 } : v) } })", "read"],
    ["s => ({ state: { ...s, ps: s.ps.filter(p => !same(p, s.price)).concat([s.price]) } })", "read"],
    ["s => ({ state: { ...s, log: s.log.includes('x') ? s.log.filter(k => k !== 'x') : [...s.log, 'x'] } })", "read"],
    ["s => ({ effects: [effect('e', { ...s, on: true }, s.n > 11 ? { failure: { ...s, n: 0 } } : {})] })", "read"],
    ["s => ({ effects: [effect('e', { ...s, on: true }, { ...(s.on ? { failure: { ...s, n: 0 } } : {}), ifUnchanged: s.on })] })", "read"],
    ["s => ({ effects: [effect('e', { ...s, on: true }, { failure: s.on ? { ...s, n: 0 } : undefined })] })", "read"],
    ["s => { const cleared = { ...s, t: undefined, n: 3 }; return { state: { ...s, ...keep(cleared, ['t', 'n']) } }; }", "read"],
    ["s => { if (!s.t) { const free = { ...s }; return { state: { t: { m: 3 }, ...free } }; } return { state: s }; }", "read"],
    ["s => { if (s.t) return { state: s }; const { m } = s.t; return { state: { ...s, n: 3 } }; }", "read"],
    ["s => ({ state: { ...s, b: s.a + s.b - s.b } })", "read"],
    ["s => ({ state: { ...s, log: ['x'].concat(s.k ?? 'y') } })", "refused"],
    ["s => ({ state: { ...s, cur: { __proto__: { q: 1 }, q: 0 } } })", "refused"],
  ])("%s", (update, expected) => { expect(reading(update, holds)).toBe(expected); }, 30_000);
});

describe("mutants", () => {
  it("say what a mutant assumes, and tell apart two functions of one text", () => {
    const thrown = [...mutants(specified("s => { if (s.t) return { state: { ...s, n: s.t.m } }; return { state: s }; }", holds))].find(one => one.description.includes("negated"))!;
    expect(thrown.assumes.map(one => one.condition)).toStrictEqual(['hasKey($.state, "t")']);
    const both = [...mutants(specified("s => {\nconst a = (n) => n > 1;\nconst b = (n) => n > 1;\nreturn a(s.n) || b(s.a) ? { state: s } : { state: start };\n}".replace("start", "{ ...s, n: 0 }"), holds))];
    expect(both.filter(one => one.description.includes("> becomes >=")).length).toBe(2);
  });
});
