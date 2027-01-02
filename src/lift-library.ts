// Methods of JavaScript's own lists, sets and maps written out as functions that `lift.ts` reads as it reads the source of a machine, so what each means is said in one place,
// in the language it is about: `test/lift-library.test.ts` runs every one beside the method it stands for, on values drawn at random.
// An object with the fields 0, 1, … stands for a list of unlike values, which `lift.ts` gives fields no source can name.
// A Set is carried as `{ "#set": [...] }` and a Map as `{ "#map": [{ 0: key, 1: value }, ...] }`, in the order things were put in.
// A comparison handed to `sorted` must order its elements, as JavaScript asks of one: of any other, each engine makes something else.
export const LIBRARY = {
  sorted: `(list, compare) => list.reduce((sorted, one) => {
    const out = [];
    let put = false;
    for (const other of sorted) {
      if (!put && compare(one, other) < 0) { out.push(one); put = true; }
      out.push(other);
    }
    if (!put) out.push(one);
    return out;
  }, [])`,
  ordered: `(a, b) => a < b ? -1 : a > b ? 1 : 0`,
  reversed: `list => list.reduce((out, one) => [one, ...out], [])`,
  findLast: `(list, test) => list.toReversed().find((one, index) => test(one, list.length - 1 - index, list))`,
  findLastIndex: `(list, test) => { const found = list.toReversed().findIndex((one, index) => test(one, list.length - 1 - index, list)); return found < 0 ? -1 : list.length - 1 - found; }`,
  lastIndexOf: `(list, item) => { let found = -1; list.forEach((one, index) => { if (one === item) found = index; }); return found; }`,
  slice: `(list, from, to) => {
    const start = from < 0 ? Math.max(list.length + from, 0) : from, end = to === undefined ? list.length : to < 0 ? list.length + to : to;
    return list.filter((_, index) => index >= start && index < end);
  }`,
  at: `(list, index) => list[index < 0 ? list.length + index : index]`,
  with: `(list, index, item) => {
    const place = index < 0 ? list.length + index : index;
    if (place < 0 || place >= list.length) throw new RangeError("Invalid index");
    return list.map((one, at) => at === place ? item : one);
  }`,
  // `list[index] = item`, which makes a list longer, or gives it a field, where there is none at the place: of that nothing is claimed.
  replaced: `(list, index, item) => {
    if (index < 0 || index >= list.length) throw new RangeError("No element there");
    return list.map((one, at) => at === index ? item : one);
  }`,
  indexOf: `(list, item) => list.findIndex(one => one === item)`,
  spliced: `(list, from, count, items) => {
    const start = from < 0 ? Math.max(list.length + from, 0) : from;
    return [...list.filter((_, index) => index < start), ...items, ...list.filter((_, index) => index >= start && index >= start + count)];
  }`,
  cut: `(list, from) => { const start = from < 0 ? Math.max(list.length + from, 0) : from; return list.filter((_, index) => index < start); }`,
  joined: `(list, between) => list.reduce((text, one, index) => (index === 0 ? "" : text + between) + (one === undefined || one === null ? "" : String(one)), "")`,
  reduced: `(list, step) => {
    if (!(list.length > 0)) throw new TypeError("Reduce of empty array with no initial value");
    return list.reduce((sum, one, index) => index === 0 ? sum : step(sum, one, index, list), list[0]);
  }`,
  reduceRight: `(list, step, from) => list.toReversed().reduce((held, one, index) => step(held, one, list.length - 1 - index, list), from)`,
  includesFrom: `(list, item, from) => { const start = from < 0 ? list.length + from : from; return list.some((one, index) => index >= start && [one].includes(item)); }`,
  indexOfFrom: `(list, item, from) => { const start = from < 0 ? list.length + from : from; return list.findIndex((one, index) => index >= start && one === item); }`,
  counted: `list => list.map((one, index) => ({ 0: index, 1: one }))`,
  places: `list => list.map((_, index) => index)`,
  // A Set and a Map tell values apart as includes does, by which NaN is itself; === is what indexOf asks.
  distinct: `list => list.reduce((kept, one) => kept.some(other => [other].includes(one)) ? kept : [...kept, one], [])`,
  largest: `(first, list) => list.reduce((most, one) => one > most ? one : most, first)`,
  smallest: `(first, list) => list.reduce((least, one) => one < least ? one : least, first)`,
  entered: `(entries, key, value) => entries.some(entry => [entry[0]].includes(key)) ? entries.map(entry => [entry[0]].includes(key) ? { 0: key, 1: value } : entry) : [...entries, { 0: key, 1: value }]`,
  mapped: `(entries, pairs) => pairs.reduce((kept, pair) => kept.some(entry => [entry[0]].includes(pair[0])) ? kept.map(entry => [entry[0]].includes(pair[0]) ? { 0: pair[0], 1: pair[1] } : entry) : [...kept, { 0: pair[0], 1: pair[1] }], entries)`,
  looked: `(entries, key) => { const found = entries.find(entry => [entry[0]].includes(key)); return found === undefined ? undefined : found[1]; }`,
  includes: `(list, item) => list.some(one => [one].includes(item))`,
  added: `(list, item) => list.some(one => [one].includes(item)) ? list : [...list, item]`,
  excluding: `(list, item) => list.filter(one => ![one].includes(item))`,
  each: `(list, ask) => { list.forEach(one => { ask(one, one); }); }`,
  eachEntry: `(entries, ask) => { entries.forEach(entry => { ask(entry[1], entry[0]); }); }`,
  firsts: `entries => entries.map(entry => entry[0])`,
  seconds: `entries => entries.map(entry => entry[1])`,
  greatest: `list => list.length > 0 ? list.reduce((most, one) => one > most ? one : most, list[0]) : -Infinity`,
  least: `list => list.length > 0 ? list.reduce((least, one) => one < least ? one : least, list[0]) : Infinity`,
  grouped: `(list, by) => { const out = {}; for (const [index, one] of list.entries()) { const key = by(one, index); out[key] = [...(out[key] ?? []), one]; } return out; }`,
  keyedPlainly: `entries => { if (entries.some(entry => entry[0] === "__proto__")) throw new TypeError("A state keeps no entry of that name"); }`,
  filled: `(list, item) => list.map(() => item)`,
  itself: `one => one`,
  truth: `one => !!one`,
  held: `(entries, key) => entries.some(entry => [entry[0]].includes(key))`,
  dropped: `(entries, key) => entries.filter(entry => ![entry[0]].includes(key))`,
} as const;
export type Library = keyof typeof LIBRARY;
