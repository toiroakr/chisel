import { expect, it } from "vitest";
import { LIBRARY, type Library } from "../src/lift-library.js";

// Each function `terms` reads in place of a method of JavaScript's own lists, sets and maps answers what that method does.
type Any = any; // eslint-disable-line @typescript-eslint/no-explicit-any
type Entry = { 0: string; 1: number };
const run = Object.fromEntries(Object.entries(LIBRARY).map(([name, text]) => [name, new Function(`return (${text});`)()])) as Record<Library, (...args: Any[]) => Any>;
const order = (a: Any, b: Any) => a.n - b.n, by = (one: number) => one % 3 === 0 ? "a" : one % 3 === 1 ? "b" : "__p";
const pairs = (entries: readonly Entry[]) => entries.map(entry => [entry[0], entry[1]] as [string, number]);
const entries = (map: Map<string, number>): Entry[] => [...map].map(([key, value]) => ({ 0: key, 1: value }));
const inPlace = <T>(list: readonly T[], change: (list: T[]) => void): T[] => { const copy = [...list]; change(copy); return copy; };
const attempt = (ask: () => unknown): unknown => { try { return ask(); } catch (error) { return (error as Error).constructor.name; } };
interface Drawn { list: number[]; held: { n: number; at: number }[]; kept: Entry[]; more: Entry[]; item: number; from: number; to: number | undefined; count: number; key: string }

const CASES: Readonly<Record<Library, readonly [ours: (drawn: Drawn) => unknown, theirs: (drawn: Drawn) => unknown]>> = {
  sorted: [({ held }) => run.sorted(held, order), ({ held }) => held.toSorted(order)],
  ordered: [({ list }) => run.sorted(list.map(String), run.ordered), ({ list }) => list.map(String).toSorted()],
  reversed: [({ list }) => run.reversed(list), ({ list }) => list.toReversed()],
  findLast: [({ list, item }) => run.findLast(list, (one: number, index: number) => one > item && index !== 2), ({ list, item }) => list.findLast((one, index) => one > item && index !== 2)],
  findLastIndex: [({ list, item }) => run.findLastIndex(list, (one: number) => one > item), ({ list, item }) => list.findLastIndex(one => one > item)],
  lastIndexOf: [({ list, item }) => run.lastIndexOf(list, item), ({ list, item }) => list.lastIndexOf(item)],
  slice: [({ list, from, to }) => run.slice(list, from, to), ({ list, from, to }) => list.slice(from, to)],
  at: [({ list, from }) => run.at(list, from), ({ list, from }) => list.at(from)],
  with: [({ list, from, item }) => attempt(() => run.with(list, from, item)), ({ list, from, item }) => attempt(() => list.with(from, item))],
  replaced: [({ list, from, item }) => attempt(() => run.replaced(list, from, item)), ({ list, from, item }) => from < 0 || from >= list.length ? "RangeError" : inPlace(list, copy => { copy[from] = item; })],
  indexOf: [({ list, item }) => run.indexOf(list, item), ({ list, item }) => list.indexOf(item)],
  spliced: [({ list, from, count, item }) => run.spliced(list, from, count, [item, 7]), ({ list, from, count, item }) => inPlace(list, copy => { copy.splice(from, count, item, 7); })],
  cut: [({ list, from }) => run.cut(list, from), ({ list, from }) => inPlace(list, copy => { copy.splice(from); })],
  joined: [({ list }) => run.joined([...list, undefined, null], ", "), ({ list }) => [...list, undefined, null].join(", ")],
  reduced: [({ list }) => attempt(() => run.reduced(list, (sum: number, one: number, index: number) => sum * 2 - one + index)), ({ list }) => attempt(() => list.reduce((sum, one, index) => sum * 2 - one + index))],
  reduceRight: [({ list }) => run.reduceRight(list, (sum: number, one: number, index: number) => sum * 2 - one + index, 1), ({ list }) => list.reduceRight((sum, one, index) => sum * 2 - one + index, 1)],
  includesFrom: [({ list, item, from }) => run.includesFrom(list, item, from), ({ list, item, from }) => list.includes(item, from)],
  indexOfFrom: [({ list, item, from }) => run.indexOfFrom(list, item, from), ({ list, item, from }) => list.indexOf(item, from)],
  counted: [({ list }) => run.counted(list).map((one: Entry) => [one[0], one[1]]), ({ list }) => [...list.entries()]],
  places: [({ list }) => run.places(list), ({ list }) => [...list.keys()]],
  distinct: [({ list }) => run.distinct(list), ({ list }) => [...new Set(list)]],
  largest: [({ list, item }) => run.largest(item, list), ({ list, item }) => Math.max(item, ...list)],
  smallest: [({ list, item }) => run.smallest(item, list), ({ list, item }) => Math.min(item, ...list)],
  entered: [({ kept, key, item }) => run.entered(kept, key, item), ({ kept, key, item }) => entries(new Map(pairs(kept)).set(key, item))],
  mapped: [({ kept, more }) => run.mapped(kept, more), ({ kept, more }) => entries(new Map([...pairs(kept), ...pairs(more)]))],
  looked: [({ kept, key }) => run.looked(kept, key), ({ kept, key }) => new Map(pairs(kept)).get(key)],
  includes: [({ list, item }) => run.includes(list, item), ({ list, item }) => list.includes(item)],
  added: [({ list, item }) => run.added(run.distinct(list), item), ({ list, item }) => [...new Set(list).add(item)]],
  excluding: [({ list, item }) => run.excluding(run.distinct(list), item), ({ list, item }) => { const set = new Set(list); set.delete(item); return [...set]; }],
  each: [({ list }) => { const out: unknown[] = []; run.each(run.distinct(list), (...given: unknown[]) => out.push(given)); return out; }, ({ list }) => { const out: unknown[] = []; new Set(list).forEach((one, same) => out.push([one, same])); return out; }],
  eachEntry: [({ kept }) => { const out: unknown[] = []; run.eachEntry(kept, (...given: unknown[]) => out.push(given)); return out; }, ({ kept }) => { const out: unknown[] = []; new Map(pairs(kept)).forEach((value, key) => out.push([value, key])); return out; }],
  firsts: [({ kept }) => run.firsts(kept), ({ kept }) => [...new Map(pairs(kept)).keys()]],
  seconds: [({ kept }) => run.seconds(kept), ({ kept }) => [...new Map(pairs(kept)).values()]],
  greatest: [({ list }) => run.greatest(list), ({ list }) => Math.max(...list)],
  least: [({ list }) => run.least(list), ({ list }) => Math.min(...list)],
  grouped: [({ list }) => run.grouped(list, by), ({ list }) => list.reduce<Record<string, number[]>>((out, one) => { (out[by(one)] ??= []).push(one); return out; }, {})],
  keyedPlainly: [({ kept }) => attempt(() => run.keyedPlainly([...kept, { 0: "__proto__", 1: 1 }])), () => "TypeError"],
  filled: [({ list, item }) => run.filled(list, item), ({ list, item }) => inPlace(list, copy => { copy.fill(item); })],
  itself: [({ list }) => list.filter(run.itself), ({ list }) => list.filter(one => one)],
  truth: [({ list }) => list.map(run.truth), ({ list }) => list.map(Boolean)],
  held: [({ kept, key }) => run.held(kept, key), ({ kept, key }) => new Map(pairs(kept)).has(key)],
  dropped: [({ kept, key }) => run.dropped(kept, key), ({ kept, key }) => { const map = new Map(pairs(kept)); map.delete(key); return entries(map); }],
};

it.each(Object.entries(CASES))("%s answers what the method it stands for does", (_, [ours, theirs]) => {
  let seed = 1;
  const draw = (most: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 16) % most; };
  const list = <T>(make: (index: number) => T) => Array.from({ length: draw(6) }, (_, index) => make(index));
  for (let time = 0; time < 2000; time++) {
    const map = () => run.mapped([], list(() => ({ 0: "abcd"[draw(4)]!, 1: draw(5) })));
    const drawn: Drawn = { list: list(() => draw(5) - 1), held: list(at => ({ n: draw(3), at })), kept: map(), more: list(() => ({ 0: "abcd"[draw(4)]!, 1: draw(5) })), item: draw(5) - 1, from: draw(13) - 6, to: draw(4) === 0 ? undefined : draw(13) - 6, count: draw(7) - 1, key: "abcd"[draw(4)]! };
    expect(ours(drawn), JSON.stringify(drawn)).toStrictEqual(theirs(drawn));
  }
});
