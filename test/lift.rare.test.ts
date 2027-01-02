import { expect, it } from "vitest";
import * as c from "../src/index.js";
import { machine, specify } from "../src/plain.js";
import { terms, Unread } from "../src/lift.js";
import { attach } from "../src/source.js";
import { interpret } from "../src/model.js";
import { checks } from "../src/world.js";

// `terms` runs what it read beside the functions, on states it draws. Each of these is asked only of a state no draw comes to, so that the reading alone answers for it.
const State = c.object({ text: c.string(), n: c.int().min(0).max(9), ids: c.array(c.int()), tags: c.array(c.string()) });
const start = { text: "", n: 0, ids: [], tags: [] }, rare = State.parse({ text: "x".repeat(30), n: 4, ids: [1, 2, 3], tags: ["a", "b", "a"] });
const written = (source: string) => new Function(`${attach(`const fn = ${source};\n`, "rare.js")}return fn;`)() as never;

it.each<[string, "read" | "refused"]>([
  ["let visits = 0; s.ids.findLast(() => { visits++; return true; }); return visits > 1;", "read"],
  ["let visits = 0; s.ids.findLastIndex(one => { visits += one; return one < 3; }); return visits === 5;", "read"],
  ["return s.ids.findLast((one, index) => index === 1) === 2 && s.ids.findLastIndex((one, index, all) => index < all.length - 1) === 1;", "read"],
  ["return s.ids.findLast(one => one > 5) === undefined && s.ids.findLastIndex(one => one > 5) === -1;", "read"],
  ["return new Set([s.n, NaN, NaN]).size === 2;", "read"],
  ["return new Map([[NaN, s.n], [NaN, 2]]).size === 1 && new Map([[NaN, s.n]]).get(NaN) === 4 && new Set([s.n, NaN]).has(NaN);", "read"],
  ["const set = new Set([s.n]); set.add(NaN); set.add(NaN); set.delete(NaN); return set.size === 1;", "read"],
  ["const map = new Map([[NaN, s.n]]); map.set(NaN, 3); const held = map.has(NaN); map.delete(NaN); return held && map.size === 0;", "read"],
  ["let visits = 0; new Set(s.ids).forEach((x, y, set) => { if (set) visits++; }); return visits === 0;", "refused"],
  ["let visits = 0; new Map([[s.n, 1]]).forEach((...all) => { visits += all.length; }); return visits === 2;", "refused"],
  ["let sum = 0; new Set(s.ids).forEach((x, y) => { sum += x * y; }); return sum === 14;", "read"],
  ["return [, s.n].filter(() => true).length === 2;", "refused"],
  ["return [undefined, s.n].filter(() => true).length === 2;", "read"],
  ["return typeof s.text.match(/x/) === 'string';", "read"],
  ["return typeof s.text.match(/y/) === 'object' && s.text.match(/y/) === null;", "read"],
  ["const set = new Set(s.ids); const it = set.values(); set.add(5); return !Array.from(it).includes(5);", "refused"],
  ["const all = [...s.ids]; const it = all.values(); all.push(5); return ![...it].includes(5);", "refused"],
  ["const it = s.ids.values(); return [...it].length === [...it].length;", "refused"],
  ["return s.ids.entries().length === 3;", "refused"],
  ["return new Map([[s.n, 1]]).keys().length === 1;", "refused"],
  ["return [...new Set(s.ids).values()].length === 3 && Array.from(new Map([[s.n, 1]]).keys())[0] === 4 && new Set(new Set(s.tags).values()).size === 2;", "read"],
  ["let sum = 0; for (const [index, one] of s.ids.entries()) sum += index * one; for (const one of new Set(s.ids).values()) sum += one; return sum === 14;", "read"],
  ["return Object.keys(Object.fromEntries(new Map(s.tags.map(one => [one, 1])).entries())).length === 2;", "read"],
  ["const l = [...s.ids]; let kept = []; const f = (a, b, all) => { kept = all; }; l.forEach(f); l.push(5); return kept.includes(5);", "refused"],
  ["const l = [...s.ids]; const f = (a, b) => a > b; l.push(5); return l.filter(f).length === 1;", "read"],
  ["return s.n.toFixed(101).length >= 0;", "refused"],
  ["return s.n.toFixed(100).length === 102;", "read"],
])("answers as the function does where no draw comes: %s", (body, how) => {
  const law = written(`s => { if (!/^x{30}$/.test(s.text)) return true; ${body} }`) as (state: unknown) => boolean;
  const plain = specify(machine("rare", { state: State, command: c.object({}), initial: [start], update: written("state => ({ state })") }), { invariants: { law } });
  if (how === "refused") { expect(() => terms(plain)).toThrow(Unread); return; }
  const { specification, assumes } = terms(plain);
  if (!rare.success) throw new Error("no state");
  expect(assumes.every(one => checks(one.holds, rare.value))).toBe(true);
  expect(checks(specification.invariants[0]!.holds, rare.value)).toBe(law(rare.value));
});

it("keeps what it is asked of one case apart from what it is asked of another", () => {
  const Command = c.variants("type", { small: c.object({ q: c.int().min(0).max(2), text: c.string() }), large: c.object({ q: c.int().min(4).max(6), text: c.string() }) });
  const half = "const half = q => { const end = Math.floor(q / 2); let n = 0; while (n < end) n++; return n; };";
  for (const guard of ["", "if (!/^x{30}$/.test(command.text)) return { state: s };"]) {
    const update = written(`(s, command) => { ${guard} ${half} return command.type === 'small' ? { state: { ...s, n: half(command.q) } } : { state: { ...s, n: half(command.q) } }; }`) as (state: unknown, command: unknown) => unknown;
    const read = terms(specify(machine("cases", { state: State, command: Command, initial: [start], update: update as never }), {}));
    expect(read.assumes).toStrictEqual([]);
    for (const [type, qs] of [["small", [0, 1, 2]], ["large", [4, 5, 6]]] as const) for (const q of qs) {
      const command = { type, q, text: "x".repeat(30) };
      expect(interpret(read.specification.machine.update, { state: start, command })).toStrictEqual(update(start, command));
    }
  }
});
