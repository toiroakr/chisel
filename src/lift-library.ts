// What methods of a list, a set and a map answer, written as functions the reader reads like any other: `reduce`, `filter`, `map`, `find`, `findIndex` and loops are what it knows by itself.
// `…At` is what is read where the function handed over asks for the place of the element, which has to be counted.
export const LIBRARY = {
  // Each element goes before the first that it is less than, which keeps equal ones in their order, and asks as the engines do: the one to be placed is handed over first.
  toSorted: `(list, by) => list.reduce((done, one) => {
    let put = false;
    const next = [];
    for (const held of done) { if (!put && by(one, held) < 0) { next.push(one); put = true; } next.push(held); }
    if (!put) next.push(one);
    return next;
  }, [])`,
  inOrder: `(a, b) => a < b ? -1 : a > b ? 1 : 0`,
  toReversed: `(list) => list.reduce((done, one) => [one, ...done], [])`,
  findLast: `(list, asks) => list.toReversed().find(one => asks(one))`,
  findLastAt: `(list, asks) => list.toReversed().find((one, index) => asks(one, list.length - 1 - index, list))`,
  findLastIndex: `(list, asks) => { const back = list.toReversed().findIndex(one => asks(one)); return back < 0 ? -1 : list.length - 1 - back; }`,
  findLastIndexAt: `(list, asks) => { const back = list.toReversed().findIndex((one, index) => asks(one, list.length - 1 - index, list)); return back < 0 ? -1 : list.length - 1 - back; }`,
  lastIndexOf: `(list, item) => { const back = list.toReversed().findIndex(one => one === item); return back < 0 ? -1 : list.length - 1 - back; }`,
  reduce: `(list, step) => { if (!(list.length > 0)) throw new TypeError(); return list.slice(1).reduce((held, one) => step(held, one), list[0]); }`,
  reduceAt: `(list, step) => { if (!(list.length > 0)) throw new TypeError(); return list.slice(1).reduce((held, one, index) => step(held, one, index + 1, list), list[0]); }`,
  reduceRight: `(list, step, from) => list.toReversed().reduce((held, one) => step(held, one), from)`,
  reduceRightAt: `(list, step, from) => list.toReversed().reduce((held, one, index) => step(held, one, list.length - 1 - index, list), from)`,
  join: `(list, by = ",") => list.reduce((text, one, index) => index === 0 ? \`\${one}\` : \`\${text}\${by}\${one}\`, "")`,
  flat: `(list) => list.flatMap(one => one)`,
  slice: `(list, from = 0, to = list.length) => {
    const start = from < 0 ? list.length + from : from, end = to < 0 ? list.length + to : to;
    return list.filter((_, index) => index >= start && index < end);
  }`,
  at: `(list, at) => list[at < 0 ? list.length + at : at]`,
  with: `(list, at, one) => {
    const place = at < 0 ? list.length + at : at;
    if (place < 0 || place >= list.length) throw new RangeError();
    return list.map((held, index) => index === place ? one : held);
  }`,
  toSpliced: `(list, from, many, items) => {
    const back = from < 0 ? list.length + from : from, start = back < 0 ? 0 : back, end = many < 0 ? start : start + many;
    return [...list.filter((_, index) => index < start), ...items, ...list.filter((_, index) => index >= end)];
  }`,
  cut: `(list, from) => { const start = from < 0 ? list.length + from : from; return list.filter((_, index) => index < start); }`,
  includesFrom: `(list, item, from) => { const start = from < 0 ? list.length + from : from; return list.some((one, index) => index >= start && one === item); }`,
  indexOfFrom: `(list, item, from) => { const start = from < 0 ? list.length + from : from; return list.findIndex((one, index) => index >= start && one === item); }`,
  popped: `(list) => list.filter((_, index) => index < list.length - 1)`,
  shifted: `(list) => list.filter((_, index) => index > 0)`,
  max: `(list, from) => list.reduce((most, one) => most === undefined || one > most ? one : most, from) ?? -Infinity`,
  min: `(list, from) => list.reduce((least, one) => least === undefined || one < least ? one : least, from) ?? Infinity`,
  abs: `(value) => value < 0 ? -value : value`,
  sign: `(value) => value < 0 ? -1 : value > 0 ? 1 : 0`,
  // A set is the list of what it holds, each once, in the order it was put in.
  unique: `(list) => list.reduce((kept, one) => kept.includes(one) ? kept : [...kept, one], [])`,
  added: `(list, one) => list.includes(one) ? list : [...list, one]`,
  removed: `(list, item) => list.filter(one => one !== item)`,
  // A map is the list of its entries.
  got: `(list, key) => list.find(one => one.key === key)?.value`,
  named: `(list, key) => list.some(one => one.key === key)`,
  put: `(list, key, value) => list.some(one => one.key === key) ? list.map(one => one.key === key ? { key, value } : one) : [...list, { key, value }]`,
  paired: `(list, pair) => list.reduce((kept, one) => { const [key, value] = pair(one); return kept.some(held => held.key === key) ? kept.map(held => held.key === key ? { key, value } : held) : [...kept, { key, value }]; }, [])`,
  pairedAt: `(list, pair) => list.reduce((kept, one, index) => { const [key, value] = pair(one, index, list); return kept.some(held => held.key === key) ? kept.map(held => held.key === key ? { key, value } : held) : [...kept, { key, value }]; }, [])`,
  itself: `(one) => one`,
  entries: `(list) => list.map(one => [one.key, one.value])`,
  counted: `(list) => list.map((one, index) => [index, one])`,
  dropped: `(list, key) => list.filter(one => one.key !== key)`,
  keys: `(list) => list.map(one => one.key)`,
  values: `(list) => list.map(one => one.value)`,
  eachEntry: `(list, asks) => { for (const one of list) asks(one.value, one.key); }`,
} as const;
