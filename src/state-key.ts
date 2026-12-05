// The identity of a state in the search of `checkMachine`, kept in place of the state itself.

// An object with more shapes than this writes its key names out instead of interning them, so a record keyed by
// arbitrary strings cannot grow the table without bound.
const SHAPE_LIMIT = 4096;

// A state of plain data (booleans, strings, finite numbers other than -0, null, arrays, plain objects) is written to a
// string that two states share exactly when `deepEqual` takes them as equal: every value is self-delimiting and an
// object names its keys by the id of the key list, so `{"a":true}` costs `{0:t}` after the first. Anything else (a
// bigint, a Decimal, a Temporal value, a Date, `undefined`, -0, NaN) is no plain data: it gets the JSON text with a
// leading `~`, and the caller keeps the state itself to tell two of them apart as before. A plain key reads back
// (`decode`) to a state `deepEqual` to the one it was made of, so a search needs to keep only the key.
export function stateKeys(): {
  readonly of: (state: unknown) => { readonly key: string; readonly plain: boolean };
  readonly decode: (key: string) => unknown;
} {
  // The key lists seen, as a tree walked one name at a time (no text is built to look one up) with the id a list that ends at a node was given.
  type Shape = { readonly next: Map<string, Shape>; id?: number };
  const shapes: Shape = { next: new Map() };
  let shapeCount = 0, shapeNodes = 0;
  const lists: string[][] = [];
  const encode = (value: unknown): string | undefined => {
    switch (typeof value) {
      case "boolean": return value ? "t" : "f";
      case "string": return JSON.stringify(value);
      case "number": return Number.isFinite(value) && !Object.is(value, -0) ? `${value};` : undefined;
      case "object": break;
      default: return undefined;
    }
    if (value === null) return "n";
    if (Array.isArray(value)) {
      if (Object.getPrototypeOf(value) !== Array.prototype || Reflect.ownKeys(value).length !== value.length + 1) return undefined;
      let out = "[";
      for (const item of value) {
        const part = encode(item);
        if (part === undefined) return undefined;
        out += part;
      }
      return `${out}]`;
    }
    const prototype = Object.getPrototypeOf(value);
    if (prototype !== Object.prototype) return undefined;
    const names = Object.keys(value);
    if (Reflect.ownKeys(value).length !== names.length) return undefined;
    let shape: Shape | undefined = shapes;
    for (const name of names) {
      let step: Shape | undefined = shape.next.get(name);
      if (step === undefined) {
        // The tree is bounded too, not only the lists: one record with a million keys would otherwise grow it before a list is counted.
        if (shapeCount >= SHAPE_LIMIT || shapeNodes >= SHAPE_LIMIT * 16) { shape = undefined; break; }
        shapeNodes++;
        shape.next.set(name, step = { next: new Map() });
      }
      shape = step;
    }
    let id = shape?.id;
    if (shape !== undefined && id === undefined && shapeCount < SHAPE_LIMIT) { id = shape.id = shapeCount++; lists.push(names); }
    let out = id === undefined ? `{=${JSON.stringify(names)}` : `{${id}:`;
    for (const name of names) {
      const part = encode((value as Record<string, unknown>)[name]);
      if (part === undefined) return undefined;
      out += part;
    }
    return `${out}}`;
  };
  const of = (state: unknown) => {
    const plain = encode(state);
    if (plain !== undefined) return { key: plain, plain: true };
    // What JSON drops or confuses is written out (a key holding undefined, a bigint against the string that reads like it, -0, NaN, an infinity), so
    // two states a search must tell apart by this text alone, as `fingerprint` does, keep different texts.
    const text = JSON.stringify(state, (_key, value) => typeof value === "bigint" ? `\u0001${value}n` : value === undefined ? "\u0001undefined" : typeof value === "string" && value.startsWith("\u0001") ? `\u0001s${value}`
      : typeof value === "number" && (!Number.isFinite(value) || Object.is(value, -0)) ? `\u0001${Object.is(value, -0) ? "-0" : value}` : value) ?? "\u0001undefined";
    return { key: `~${text}`, plain: false };
  };
  const decode = (text: string): unknown => {
    let at = 0;
    const afterString = (open: number): number => {
      let index = open + 1;
      while (text[index] !== "\"") index += text[index] === "\\" ? 2 : 1;
      return index + 1;
    };
    const afterList = (from: number): number => {
      let index = from;
      while (text[index] !== "]") index = text[index] === "\"" ? afterString(index) : index + 1;
      return index + 1;
    };
    const read = (): unknown => {
      const head = text[at]!;
      if (head === "t" || head === "f" || head === "n") { at++; return head === "t" ? true : head === "f" ? false : null; }
      if (head === "\"") { const start = at; at = afterString(at); return JSON.parse(text.slice(start, at)); }
      if (head === "[") {
        at++;
        const items: unknown[] = [];
        while (text[at] !== "]") items.push(read());
        at++;
        return items;
      }
      if (head === "{") {
        at++;
        let names: string[];
        if (text[at] === "=") {
          const start = ++at;
          at = afterList(at);
          names = JSON.parse(text.slice(start, at));
        } else {
          const colon = text.indexOf(":", at);
          names = lists[Number(text.slice(at, colon))]!;
          at = colon + 1;
        }
        const object: Record<string, unknown> = {};
        for (const name of names) Object.defineProperty(object, name, { value: read(), enumerable: true, writable: true, configurable: true });
        at++;
        return object;
      }
      const end = text.indexOf(";", at);
      const value = Number(text.slice(at, end));
      at = end + 1;
      return value;
    };
    return read();
  };
  return { of, decode };
}

// 128 bits of a text (cyrb128, public domain; not cryptographic), as eight characters. Two states whose keys hash alike
// are taken as one, so a run that keeps only this misses states with probability under `collisionBound(states)`,
// on the assumption that the hash spreads keys uniformly.
export function fingerprint(text: string): string {
  let a = 1779033703, b = 3144134277, c = 1013904242, d = 2773480762;
  for (let index = 0; index < text.length; index++) {
    const code = text.charCodeAt(index);
    a = b ^ Math.imul(a ^ code, 597399067);
    b = c ^ Math.imul(b ^ code, 2869860233);
    c = d ^ Math.imul(c ^ code, 951274213);
    d = a ^ Math.imul(d ^ code, 2716044179);
  }
  a = Math.imul(c ^ (a >>> 18), 597399067);
  b = Math.imul(d ^ (b >>> 22), 2869860233);
  c = Math.imul(a ^ (c >>> 17), 951274213);
  d = Math.imul(b ^ (d >>> 19), 2716044179);
  a ^= b ^ c ^ d; b ^= a; c ^= a; d ^= a;
  return [a, b, c, d].map(word => String.fromCharCode((word >>> 16) & 0xffff, word & 0xffff)).join("");
}

// The chance that some two of `states` distinct states share a fingerprint: states (states - 1) / 2 over 2^128.
export function collisionBound(states: number): number {
  return (states * (states - 1)) / 2 ** 129;
}

// The states a search has found, in the order it found them, with the way back to each: parent, command (an index into the command list), which of
// the command's outcomes it was, depth, and the first state of its run. All but the state are Int32 columns (a few bytes a state, not an object).
// A state's object is dropped once it is expanded (`release`), as a seen state is told by its key.
export class Nodes<State> {
  private states: (State | undefined)[] = [];
  private keys: (string | undefined)[] = [];
  private columns = { parent: new Int32Array(1024), command: new Int32Array(1024), outcome: new Int32Array(1024), depth: new Int32Array(1024), root: new Int32Array(1024) };
  get length(): number { return this.states.length; }
  // Either the state or, instead of it, the key it reads back from (`stateKeys().decode`).
  push(state: State | undefined, at: { readonly key?: string; readonly parent?: number; readonly command?: number; readonly outcome: number; readonly depth: number; readonly root?: number }): number {
    const index = this.states.length;
    if (index === this.columns.parent.length) {
      for (const name of Object.keys(this.columns) as (keyof typeof this.columns)[]) {
        const grown = new Int32Array(index * 2);
        grown.set(this.columns[name]);
        this.columns[name] = grown;
      }
    }
    this.states.push(state);
    this.keys.push(at.key);
    this.columns.parent[index] = at.parent ?? -1;
    this.columns.command[index] = at.command ?? -1;
    this.columns.outcome[index] = at.outcome;
    this.columns.depth[index] = at.depth;
    this.columns.root[index] = at.root ?? index;
    return index;
  }
  state(index: number): State | undefined { return this.states[index]; }
  key(index: number): string | undefined { return this.keys[index]; }
  release(index: number): void { this.states[index] = undefined; this.keys[index] = undefined; }
  parent(index: number): number | undefined { const parent = this.columns.parent[index]!; return parent < 0 ? undefined : parent; }
  command(index: number): number { return this.columns.command[index]!; }
  outcome(index: number): number { return this.columns.outcome[index]!; }
  depth(index: number): number { return this.columns.depth[index]!; }
  root(index: number): number { return this.columns.root[index]!; }
}
