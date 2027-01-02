import { expect, it } from "vitest";
import { Decimal } from "decimal.js";
import * as c from "../src/index.js";
import { effect, keep, machine, same, specify } from "../src/plain.js";
import { terms, Unread } from "../src/lift.js";
import { attach } from "../src/source.js";
const Kind = c.enum(["draft", "open", "closed"]);
const State = c.object({
  name: c.string().max(5), email: c.string(), code: c.string().optional(), kind: Kind, n: c.int().min(0).max(20), m: c.int().min(1).max(9), big: c.int().min(0), price: c.decimal(2), q: c.number(), on: c.boolean(),
  tags: c.array(c.string()).max(3), ids: c.array(c.int().min(0).max(9)).max(3), kinds: c.array(Kind).max(3),
  lines: c.array(c.object({ sku: c.string(), kind: Kind, qty: c.int().min(0).max(5), at: c.int().min(0).max(9), note: c.string().optional() })).max(3),
  stock: c.record(c.int().min(0).max(9)), byId: c.record(c.object({ qty: c.int().min(0).max(3), done: c.boolean() })), day: c.date(), moment: c.instant(),
});
const Command = c.variants("type", { go: c.object({ sku: c.string(), text: c.string(), qty: c.int().min(0).max(5), kind: Kind }) });

const start = { name: "", email: "", kind: "draft", n: 0, m: 1, big: 0, price: new Decimal(0), q: 0, on: false, tags: [], ids: [], kinds: [], lines: [], stock: {}, byId: {}, day: Temporal.PlainDate.from("2026-01-01"), moment: Temporal.Instant.from("2026-01-01T00:00:00Z") };

// What people write in a model without a thought: each is read, and `terms` runs what it read beside the functions before it answers.
const LAWS: Readonly<Record<string, readonly string[]>> = {
  text: [
    "s.name.length > 0",
    "s.name.length === 0",
    "s.name.length <= 4",
    "!s.code?.length",
    "s.name.trim() !== ''",
    "s.name.trim().length > 0",
    "s.email.includes('@')",
    "s.email.startsWith('a')",
    "s.email.endsWith('.jp')",
    "s.name.toLowerCase() === s.email.toLowerCase()",
    "s.name.toUpperCase() === 'A'",
    "/^[A-Z]{2}[0-9]+$/.test(s.name)",
    "/^[^@]+@[^@]+$/.test(s.email)",
    "s.name.match(/a/) !== null",
    "s.name < s.email",
    "s.name.localeCompare(s.email) < 0",
    "s.name.slice(0, 2) === 'ab'",
    "s.name[0] === 'a'",
    "s.name.charAt(0) === 'a'",
    "s.email.split('@').length === 2",
    "s.name.replace('a', 'b') === 'b'",
    "s.name.padStart(3, '0') === '000'",
    "`${s.n}` === '3'",
    "String(s.n) === '3'",
    "s.kind.length > 4",
    "/^d/.test(s.kind)",
    "s.kind.toUpperCase() === 'OPEN'",
    "['draft', 'open'].includes(s.kind)",
    "s.kind < 'e'",
    "`${s.kind}-${s.name}` === 'open-a'",
    "`${s.name}-${s.n}` === 'a-1'",
  ],
  sort: [
    "[...s.ids].sort((a, b) => a - b)[0] !== 3",
    "s.ids.toSorted((a, b) => b - a)[0] !== 3",
    "[...s.lines].sort((a, b) => a.at - b.at)[0]?.qty !== 3",
    "s.lines.toSorted((a, b) => b.qty - a.qty || a.at - b.at).at(0)?.qty !== 3",
    "[...s.tags].sort()[0] !== 'a'",
    "s.lines.toSorted((a, b) => a.sku.localeCompare(b.sku))[0]?.qty !== 3",
    "s.ids.toReversed()[0] !== 3",
    "[...s.ids].reverse()[0] !== 3",
    "s.lines.toSorted((a, b) => a.at < b.at ? -1 : a.at > b.at ? 1 : 0)[0]?.qty !== 3",
    "s.ids.every((x, i, all) => i === 0 || all[i - 1] <= x)",
    "s.ids.findLast(x => x > 2) !== 3",
    "s.ids.slice(s.n).length === 0",
    "s.ids.slice(0, s.n).length < 3",
    "s.ids.slice(-s.m).length<3",
  ],
  list: [
    "new Set(s.ids).size === s.ids.length",
    "new Set(s.tags).size === s.tags.length",
    "new Set(s.lines.map(l => l.sku)).size === s.lines.length",
    "[...new Set(s.ids)].length < 3",
    "s.ids.join(',') === '1,2'",
    "s.ids.lastIndexOf(3) < 0",
    "s.ids.indexOf(s.n) === s.ids.lastIndexOf(s.n)",
    "Math.max(...s.ids) < 9",
    "Math.max(0, ...s.ids) < 9",
    "s.ids.reduce((a, b) => a + b) > 3",
    "s.tags.includes(s.name)",
    "s.ids.includes(s.n)",
    "s.lines.filter(l => l.note).length < 3",
    "s.lines.map(l => l.qty).reduce((a, b) => a + b, 0) <= 9",
    "new Map(s.lines.map(l => [l.sku, l.qty])).get(s.name) !== 3",
    "s.ids.with(0, 1).length<3",
    "s.ids.toSpliced(0, 1).length<3",
    "s.lines.some(l => s.ids.includes(l.qty))",
    "Object.groupBy(s.lines, l => l.kind).draft?.length !== 2",
    "s.lines.flat().length<2",
    "s.ids.filter(Boolean).length<2",
    "Array.from(s.ids).length<2",
    "Array.isArray(s.ids)",
    "s.ids.some((x, i) => s.ids.indexOf(x) !== i)",
  ],
  record: [
    "(s.stock[s.name] ?? 0) < 9",
    "s.stock[s.name] !== undefined",
    "s.name in s.stock",
    "Object.hasOwn(s.stock, s.name)",
    "Object.values(s.stock).every(n => n >= 0)",
    "Object.keys(s.stock).length < 3",
    "Object.entries(s.byId).every(([id, o]) => o.qty > 0 || o.done)",
    "Object.values(s.byId).filter(o => o.done).length < 2",
    "s.byId[s.name]?.done === true",
    "Object.values(s.stock).reduce((a, b) => a + b, 0) < 9",
    "s.stock.a === 1",
    "s.lines.every(l => s.stock[l.sku] !== undefined)",
  ],
  number: [
    "s.n % 2 === 0",
    "Math.floor(s.n / 2) < 9",
    "Math.ceil(s.n / s.m) < 9",
    "Math.round(s.n * 0.1) < 2",
    "Math.abs(s.n - s.m) < 9",
    "s.n * s.m < 90",
    "s.n * 2 < 30",
    "s.n / 2 < 9",
    "s.big % 10 === 0",
    "Math.floor(s.big / 10) < 9",
    "Math.trunc(s.big / 3) < 9",
    "s.n ** 2 < 300",
    "Number.isInteger(s.n / 2)",
    "Number.isInteger(s.n)",
    "Math.sign(s.n - s.m) === 1",
    "Math.min(s.n, s.m) < 9",
    "s.lines.every(l => l.qty * l.at < 30)",
    "Math.floor(s.n * 110 / 100) < 30",
    "s.big * s.n < 900",
    "Number.isNaN(s.q)",
    "s.n > 3 === s.on",
    "s.q * 1.1 < 3",
    "s.q / 2 < 3",
    "s.n === s.q",
  ],
  decimal: [
    "s.price.gt(1)",
    "s.price.plus(1).lte(s.price.times(2))",
    "s.price.comparedTo(3) > 0",
    "s.price.isZero()",
    "s.price.toNumber() > 1",
    "s.price.equals(s.price)",
    "s.price.mul(s.n).lt(100)",
    "s.price.toDecimalPlaces(0).lt(3)",
    "s.price.isNegative()",
  ],
  time: [
    "Temporal.PlainDate.compare(s.day, Temporal.PlainDate.from('2026-02-01')) < 0",
    "s.day.equals(Temporal.PlainDate.from('2026-02-01'))",
    "s.day.add({ days: 3 }).equals(s.day)",
    "s.moment.epochMilliseconds > 0",
    "s.day.dayOfWeek === 1",
    "s.day.until(s.day).days < 3",
    "s.day.year === 2026",
  ],
};
// `{ … }` is the body of an update, anything else the fields it writes.
const UPDATES: readonly string[] = [
  "stock: { ...s.stock, [c.sku]: c.qty }",
  "stock: { ...s.stock, [c.sku]: (s.stock[c.sku] ?? 0) + 1 }",
  "byId: { ...s.byId, [c.sku]: { qty: 1, done: false } }",
  "stock: Object.fromEntries(Object.entries(s.stock).filter(([k]) => k !== c.sku))",
  "{ const { [c.sku]: gone, ...rest } = s.stock; return { state: { ...s, stock: rest } }; }",
  "{ const next = { ...s.stock }; next[c.sku] = 1; return { state: { ...s, stock: next } }; }",
  "{ const next = { ...s.stock }; delete next[c.sku]; return { state: { ...s, stock: next } }; }",
  "{ let n = s.n; while (n > 0) n -= 2; return { state: { ...s, on: n === 0 } }; }",
  "{ let n = s.n; let out = []; while (n-- > 0 && out.length < 3) out.push(n); return { state: { ...s, ids: out } }; }",
  "{ let i = 0; do { i++; } while (i < s.n); return { state: { ...s, n: i } }; }",
  "{ for (let i = 0; i < s.n; i++) { if (s.ids.includes(i)) return { state: { ...s, n: i } }; } return { state: s }; }",
  "{ const ids = [...s.ids]; ids.splice(0, 1); return { state: { ...s, ids } }; }",
  "{ const ids = [...s.ids]; const x = ids.pop(); return { state: { ...s, ids, n: x ?? 0 } }; }",
  "{ const ids = [...s.ids]; const x = ids.shift(); return { state: { ...s, ids, n: x ?? 0 } }; }",
  "{ const ids = [...s.ids]; ids[0] = 3; return { state: { ...s, ids } }; }",
  "{ const seen = new Set(); for (const l of s.lines) { if (seen.has(l.sku)) return { refused: 'twice' }; seen.add(l.sku); } return { state: { ...s, n: 1 } }; }",
  "{ const sums = {}; for (const l of s.lines) sums[l.sku] = (sums[l.sku] ?? 0) + l.qty; return { state: { ...s, stock: sums } }; }",
  "{ const sums = new Map(); for (const l of s.lines) sums.set(l.sku, (sums.get(l.sku) ?? 0) + l.qty); return { state: { ...s, on: sums.size > 1 } }; }",
  "{ const i = s.lines.findIndex(l => l.sku === c.sku); if (i < 0) return { refused: `no ${c.sku}` }; return { state: { ...s, lines: s.lines.with(i, { ...s.lines[i], qty: 0 }) } }; }",
  "{ return { refused: `only ${s.n} left` }; }",
  "{ return s.n > 3 ? { refused: `only ${s.n} left` } : { state: s }; }",
];
// Nothing is guessed of these.
const REFUSED: readonly string[] = [
  "{ return { state: { ...s, on: s.ids.fill(0).length<2 } }; }",
  "{ return { state: { ...s, on: (s.n & 1) === 0 } }; }",
  "{ return { state: { ...s, on: Number(s.name) > 1 } }; }",
  "{ return { state: { ...s, on: s.price.add(new s.price.constructor(1)).gt(0) } }; }",
  "{ const q = [...s.ids]; while (q.length > 2) q.shift(); return { state: { ...s, ids: q } }; }",
  "{ try { return { state: { ...s, n: 1 } }; } catch { return { state: s }; } }",
  "{ const next = structuredClone(s); next.n = 1; return { state: next }; }",
  "{ const lines = s.lines.map(l => ({ ...l })); for (const l of lines) l.qty = 0; return { state: { ...s, lines } }; }",
  "{ for (const i in s.ids) { if (i) return { state: s }; } return { state: { ...s, n: 1 } }; }",
];
const written = (update: string, laws: readonly string[] = []) => {
  const text = `const update = (s, c) => ${update.startsWith("{") ? update : `({ state: { ...s, ${update} } })`};\nconst laws = { ${laws.map(law => `${JSON.stringify(law)}: s => ${law}`).join(", ")} };\n`;
  const made = new Function("keep", "same", "effect", `${attach(text, "written.js")}return { update, laws };`)(keep, same, effect) as { update: never; laws: never };
  return terms(specify(machine("written", { state: State, command: Command, initial: [start as never], update: made.update }), { invariants: made.laws })).specification;
};

it.each(Object.entries(LAWS))("reads what a law asks of a %s", (_, laws) => { expect(written("", laws).invariants.map(law => law.name)).toStrictEqual(laws); }, 60_000);
it.each(UPDATES)("reads an update that answers %s", update => { expect(written(update).machine.update).toBeDefined(); }, 60_000);
it.each(REFUSED)("refuses %s", update => { expect(() => written(update)).toThrow(Unread); }, 60_000);

// A field two cases of a command declare is read under what its own case says of it.
const Says = c.variants("type", { put: c.object({ text: c.enum(["", "ab"]), q: c.int().min(0).max(1) }), add: c.object({ text: c.enum(["abc", "x-9"]), q: c.int().min(1).max(30) }), go: c.object({}) });
it.each([
  "{ ...s, n: k.text.length }", "{ ...s, name: k.text }", "{ ...s, n: /^[a-z]+$/.test(k.text) ? 1 : 0 }", "{ ...s, n: k.text === 'abc' ? 1 : 0 }", "{ ...s, name: k.text.slice(1) }",
  "(() => { let n = 0, left = k.q; while (left > 0) { left--; n += 2; } return { ...s, n }; })()",
])("reads what two cases declare otherwise in %s", next => {
  const update = new Function(`${attach(`const update = (s, k) => k.type === "go" ? { state: s } : { state: ${next} };\n`, "written.js")}return update;`)() as never;
  const plain = specify(machine("says", { state: c.object({ name: c.string(), n: c.int() }), command: Says, initial: [{ name: "", n: 0 }], update }), {});
  expect(terms(plain).specification.machine.update).toBeDefined();
}, 60_000);
