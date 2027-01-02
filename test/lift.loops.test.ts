import { describe, expect, it } from "vitest";
import { holds, reading, stays } from "./support/reading.js";
import type { Given } from "./support/reading.js";

describe("a loop, and a value changed in place, is read as it runs, or refused", () => {
  it.each<[string, string, Given?]>([
    // Variables given another value.
    ["s => { let n = 0; for (const k of s.log) if (k === 'x') n += 1; return n < 2; }", "read", { log: ["x", "x"] }],
    ["s => { let n = s.n; if (s.on) n = 3; else n -= 1; return n > 2; }", "read"],
    ["s => { let n; if (s.on) n = 1; return n === undefined; }", "read"],
    ["s => { let a = 1, b = 2; for (const k of s.log) { const c = a; a = b; b = c; } return a === 1; }", "read", { log: ["x"] }],
    ["s => { let n = 0; n ||= s.n; n &&= 5; return n === 5; }", "read"],
    ["s => { let k = s.k; k ??= 'y'; return k === 'y'; }", "read"],
    ["s => { let n = 0; const add = () => { n += 1; }; for (const k of s.log) add(); return n < 2; }", "read"],
    ["s => { let n = 0; const seen = () => n; for (const k of s.log) n += 1; return seen() < 2; }", "read", { log: ["x", "y"] }],
    ["s => { let n = 1; { let n = 2; n += 1; } return n === 1 && s.on; }", "read"],
    ["s => { let n = 0; for (const n of s.log) { if (n === 'x') return true; } return n === 1; }", "read", { log: ["y", "x"] }],
    ["s => { let i = 0; const was = i++ + i; return was === 1 && ++i === 2 && s.on; }", "read"],
    // Leaving a loop.
    ["s => { let n = 0; for (const k of s.log) { if (k === 'y') continue; n += 1; } return n < 1; }", "read", { log: ["y", "x"] }],
    ["s => { let last; for (const k of s.log) { last = k; if (k === 'x') break; } return last !== 'x'; }", "read", { log: ["y", "x", "y"] }],
    ["s => { for (const k of s.log) { if (k === 'x') return s.on; } return true; }", "read", { log: ["y", "x"] }],
    ["s => { const first = l => { for (const k of l) { if (k === 'y') return; if (k === 'x') return 1; } return 2; }; return first(s.log) === undefined; }", "read", { log: ["x", "y"] }],
    ["s => { for (const o of s.ll) { for (const k of o.in) { if (k === 'x') break; if (k === 'y') return false; } } return true; }", "read", { ll: [{ in: ["x", "y"] }, { in: ["y"] }] }],
    ["s => { let n = 0; for (const o of s.ll) for (const k of o.in) n += k === 'x' ? 1 : 2; return n < 3; }", "read", { ll: [{ in: ["x"] }, { in: ["y", "x"] }] }],
    ["s => { for (const k of s.log) { if (k === 'x') throw new Error('e'); } return true; }", "read", { log: ["y", "x"] }],
    ["s => { for (const k of s.log) { if (k === 'x') break; throw new Error('e'); } return true; }", "read", { log: ["x", "y"] }],
    // The kinds of loop.
    ["s => { let n = 0; for (let i = 0; i < s.log.length; i++) if (s.log[i] === 'x') n += i; return n < 2; }", "read", { log: ["y", "x", "x"] }],
    ["s => { let n = 0; for (let i = 0; i < 4; i++) { if (i === s.n) break; n += i; } return n === 3; }", "read"],
    ["s => { for (const [i, k] of s.log.entries()) if (i === 1 && k === 'x') return false; return true; }", "read", { log: ["y", "x"] }],
    ["s => { let n = 0; s.log.forEach((k, i) => { if (k === 'x') n += i; }); return n < 2; }", "read", { log: ["y", "x", "x"] }],
    ["s => { let n = 3; while (n > 0) n -= 1; return n === 0 && s.on; }", "read"],
    ["s => { let n = s.n; while (n > 0) n -= 1; return n === 0; }", "refused"],
    ["s => { let n = 0; do { n += 1; } while (n < 3); return n === 3 && s.on; }", "refused"],
    ["s => { for (const key in s.cur) if (key === 'q') return s.on; return false; }", "refused"],
    // Lists and objects made there.
    ["s => { const out = []; for (const k of s.log) if (k === 'x') out.push(k); return out.length < 2; }", "read", { log: ["x", "y", "x"] }],
    ["s => { const out = []; for (const k of s.log) out.unshift(k); return same(out, s.log); }", "read", { log: ["x", "y"] }],
    ["s => { const out = ['y']; if (s.on) out.push('x', 'x'); return out.length === 3; }", "read"],
    ["s => { const o = { a: 1 }; if (s.on) o.b = 2; return Object.keys(o).length === 2; }", "read"],
    ["s => { const o = { a: 1, b: 2 }; if (s.on) delete o.a; return 'a' in o; }", "read"],
    ["s => { const o = { a: 1, b: 2 }; if (s.on) delete o.a; return same(o, { b: 2 }); }", "read"],
    ["s => { const n = { x: 0, y: 0 }; for (const k of s.log) n[k] += 1; return n.x <= n.y; }", "read", { log: ["x", "y", "x"] }],
    ["s => { const n = { x: 0 }; for (const k of s.log) n[k] = 1; return n.x === 0; }", "refused"],
    ["s => { const n = {}; n[s.str] = 1; return n.a === 1; }", "refused"],
    // Two names for one list or object.
    ["s => { const out = [], same = out; if (s.on) out.push('x'); return same.length === 1; }", "refused"],
    ["s => { const out = [], held = { out }; if (s.on) out.push('x'); return held.out.length === 1; }", "refused"],
    ["s => { const o = { a: 1 }, both = [o, o]; if (s.on) o.a = 2; return both[1].a === 2; }", "refused"],
    ["s => { const fill = list => { list.push('x'); return list.length; }, out = []; return fill(out) + out.length === 2; }", "refused"],
    ["s => { const sizes = [], out = []; for (const k of s.log) { out.push(k); sizes.push(out.length); } return sizes.every(n => n < 2); }", "read", { log: ["x", "x"] }],
    ["s => { const size = list => list.length, out = []; if (s.on) out.push('x'); const was = size(out); out.push('y'); return was === 1 && size(out) === 2; }", "read"],
    ["s => { const out = [s.cur]; out[0].q = 1; return s.cur.q === 1; }", "refused"],
    ["s => { s.cur.q = 1; return true; }", "refused"],
    // What is put into a list is held there, and changed through its own name.
    ["s => { const o = { a: 1 }, l = []; l.push(o); if (s.on) o.a = 2; return l[0].a === 2; }", "refused"],
    ["s => { const o = [], l = []; l.unshift(o); if (s.on) o.push('x'); return l[0].length === 1; }", "refused"],
    ["s => { const o = { a: 1 }, l = []; if (s.on) o.a = 2; l.push(o); return l[0].a === 2; }", "read"],
    // What is changed is what the variable held before the right side and the arguments were worked out.
    ["s => { let o = { a: 1 }; o.a = (() => { o = { a: 5 }; return s.n; })(); return o.a === 5; }", "refused"],
    ["s => { let out = []; out.push((() => { out = []; return s.n; })()); return out.length === 0; }", "refused"],
    ["s => { let o = { a: 1 }; o[(() => { o = { a: 5 }; return 'a'; })()] = s.n; return o.a === 5; }", "refused"],
    ["s => { let o = { a: 1 }; delete o[(() => { o = { a: 5 }; return 'a'; })()]; return o.a === 5 && s.on; }", "refused"],
    ["s => { const o = { a: 1, b: 1 }; o.a = o.b = s.n; return o.a === o.b; }", "read"],
    // What a reduce begins from is what it answers where there is nothing to walk.
    ["s => { const out = []; const all = s.log.reduce((l, k) => l, out); out.push('x'); return all.length === 1; }", "refused"],
    ["s => { const copy = { ...s.cur }; copy.q = 1; return s.cur.q === 0; }", "read"],
    ["s => { s.log.push('x'); return true; }", "refused"],
    // Parts of a list.
    ["s => s.log.slice(1).includes('x')", "read", { log: ["x", "y"] }],
    ["s => s.log.slice(0, -1).includes('x')", "read", { log: ["y", "x"] }],
    ["s => s.log.slice(s.n).length === 0", "refused"],
    ["s => s.log.at(-1) === 'x'", "read", { log: ["x", "y"] }],
    ["s => s.log.indexOf('x') < 1", "read", { log: ["y", "x"] }],
    ["s => s.log.toReversed()[0] === 'x'", "refused"],
    ["s => s.cur[s.k === 'x' ? 'q' : 'z'] === 0", "read"],
    ["s => typeof s.k === 'string'", "read"],
    ["s => typeof s.t === 'object' && typeof s.n === 'number' && typeof s.z === 'bigint'", "read"],
    ["s => s.k === s.cur || s.on", "read"],
    ["s => s.cur === s.cur", "refused"],
  ])("%s", (law, expected, state) => { expect(reading(stays, law, state === undefined ? [] : [state])).toBe(expected); }, 30_000);

  it.each<[string, string]>([
    ["s => { const ns = []; for (const n of s.ns) if (n > 1) ns.push(n); return { state: { ...s, ns } }; }", "read"],
    ["s => { const os = []; for (const o of s.os) { if (o.q === 1) continue; os.push({ ...o, q: 1 }); } return os.length > 0 ? { state: { ...s, os } } : { refused: 'none' }; }", "read"],
    ["s => { const next = { ...s }; if (s.on) next.n = 1; next.on = false; return { state: next }; }", "read"],
    ["s => { const next = { ...s }; delete next.t; return { state: next }; }", "read"],
    ["s => { let state = s; for (const k of s.log) state = { ...state, n: k === 'x' ? 1 : 2, on: !state.on }; return { state }; }", "refused"], // Whether k is there is not known of what a loop made.
    ["s => { let cur = s.cur; for (const k of s.log) cur = { ...cur, q: k === 'x' ? 1 : 0 }; return { state: { ...s, cur } }; }", "read"],
  ])("%s", (update, expected) => { expect(reading(update, holds)).toBe(expected); }, 30_000);
});

describe("a rational is read as its methods answer, or refused", () => {
  it.each<[string, string, Given?]>([
    ["s => s.r.plus(new Rational(1n, 2n)).comparedTo(new Rational(1n)) < 0", "read"],
    ["s => s.r.times(new Rational(2n)).minus(s.r).comparedTo(s.r) === 0", "read"],
    ["s => s.r.numerator > 0n", "read"],
    ["s => s.r.numerator > 1n", "refused"],
    ["s => new Rational(1n).dividedBy(s.r).comparedTo(new Rational(1n)) >= 0", "read"],
    ["s => { let sum = new Rational(0n); for (const r of s.rl) sum = sum.plus(r); return sum.numerator <= 0n; }", "read"],
    ["s => s.rl.reduce((sum, r) => sum.plus(r), new Rational(0n)).comparedTo(s.r) <= 0", "read"],
    ["s => s.r === s.r", "refused"],
    ["s => s.r > new Rational(1n)", "refused"],
  ])("%s", (law, expected, state) => { expect(reading(stays, law, state === undefined ? [] : [state])).toBe(expected); }, 30_000);
});
