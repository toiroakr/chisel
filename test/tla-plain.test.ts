import { describe, expect, it } from "vitest";
import { Decimal } from "decimal.js";
import * as c from "../src/index.js";
import { machine, same, specify } from "../src/plain.js";
import { terms } from "../src/lift.js";
import { attach } from "../src/source.js";
import * as v from "../src/verification.js";

// What a loop makes, read as a walk that carries whole numbers, truths, names, and lists and objects of them, as TLC and TypeScript both run it.
const Key = c.enum(["x", "y"]);
const State = c.object({ log: c.array(Key).max(2), os: c.array(c.object({ k: Key, q: c.int().min(0).max(1) })).max(2), n: c.int().min(0).max(2), on: c.boolean() });
const Command = c.variants("type", { put: c.object({ k: Key, q: c.int().min(0).max(1) }), go: c.object({}) });
type S = c.Infer<typeof State>;
const states: S[] = v.valuesOf(State);
const PUT = "if (command.type === 'put') return state.log.length + state.os.length > 2 || state.log.length > 1 || state.os.length > 1 ? { state } : { state: command.q === 1 ? { ...state, log: [...state.log, command.k] } : { ...state, os: [...state.os, { k: command.k, q: 1 }] } };";

function specified(body: string) {
  const update = new Function("same", `${attach(`const update = (state, command) => { ${PUT} ${body} };\n`, "written.js")}return update;`)(same) as never;
  return specify(machine("written", { state: State, command: Command, initial: [{ log: [], os: [], n: 0, on: false }], update }), {});
}

describe("a loop that carries a list or an object, in TLA+", { timeout: 60_000 }, () => {
  it.each([
    ["a list pushed to", "const log = []; for (const k of state.log) if (k === 'x') log.push(k); return { state: { ...state, log } };"],
    ["a list of objects, of which some are changed", "const os = []; for (const o of state.os) os.push(o.k === 'x' ? { ...o, q: 0 } : o); return { state: { ...state, os, on: !state.on } };"],
    ["what a list of its own holds, walked once more", "const kept = []; for (const o of state.os) if (o.q === 1) kept.push(o.k); let n = 0; for (const k of kept) if (k === 'x') n += 1; return { state: { ...state, n } };"],
    ["one list turned into another", "const log = state.os.map(o => o.k); return { state: { ...state, log } };"],
    ["a list whose first is left off", "return { state: { ...state, log: state.log.slice(1), on: state.log.length > 1 } };"],
    ["a list in another order", "const log = []; for (const k of state.log) log.unshift(k); return { state: { ...state, log } };"],
    ["a list sorted", "return { state: { ...state, log: state.log.toSorted(), os: state.os.toSorted((a, b) => b.q - a.q) } };"],
    ["a set and a map made on the way", "const seen = new Set(), times = new Map(); for (const k of state.log) { seen.add(k); times.set(k, (times.get(k) ?? 0) + 1); } return { state: { ...state, n: seen.size, on: (times.get('x') ?? 0) > 1 } };"],
    ["pairs of unlike values", "const pairs = state.os.map((o, i) => [o, i]); const last = pairs.findLast(([o]) => o.k === 'x'); return { state: { ...state, n: last === undefined ? 0 : last[1], on: state.n % 2 === 1 } };"],
    ["a loop of as many turns as the state says", "let on = state.on; for (let i = 0; i < state.n; i++) on = !on; return { state: { ...state, on } };"],
    ["a name kept from a list", "let last = 'y'; for (const o of state.os) last = o.k; return { state: { ...state, on: last === 'x' } };"],
    ["a count for each name", "const n = { x: 0, y: 0 }; for (const k of state.log) n[k] += 1; return { state: { ...state, n: n.x, on: n.x < n.y } };"],
    ["leaving a loop", "let n = 0; for (const k of state.log) { if (k === 'y') break; n += 1; } return { state: { ...state, n } };"],
    ["answering within a loop", "for (const o of state.os) { if (o.k === 'y') return { state: { ...state, on: o.q === 1, n: 1 } }; } return { state: { ...state, n: 2 } };"],
    ["what is held where it is there", "let found; for (const o of state.os) if (o.q === 1) found = o; return found === undefined ? { state: { ...state, n: 0 } } : { state: { ...state, n: 1, on: found.k === 'x' } };"],
    ["a loop in a loop", "let n = 0; for (const o of state.os) for (const k of state.log) if (o.k === k && n < 2) n += 1; return { state: { ...state, n } };"],
  ])("%s", async (_, body) => {
    const { machine: read } = terms(specified(body)).specification;
    const goal = (state: S, index: number) => v.reach<S>(`state ${index}`, held => (held as never as { $eq(other: unknown): never }).$eq(state));
    const mine = v.checkMachine(v.specifyMachine(read, { reaches: states.map(goal) }));
    expect(mine).toMatchObject({ status: "held" });
    const found = states.filter((_, index) => mine.reached![index]!.status === "reached");
    expect(found.length).toBeGreaterThan(20);
    // TLC finds no other state, and finds these of them.
    const asked = v.specifyMachine(read, { invariants: [c.invariant<S>("one of those", held => c.or(...found.map(state => (held as never as { $eq(other: unknown): never }).$eq(state))) as never)], reaches: [found.at(-1)!, found[Math.floor(found.length / 2)]!].map(goal) });
    const theirs = await v.checkMachineTla(asked);
    expect(theirs, theirs.reason).toMatchObject({ status: "held", reached: [{ status: "reached" }, { status: "reached" }] });
  });
});

// TypeScript parses what a bind holds under its schema, and writes an element as the schema of its list says: TLA+ does neither, so a translation that would need it is refused.
describe("a list bound or chosen under a schema of its own, in TLA+", { timeout: 60_000 }, () => {
  const One = c.int().min(0).max(2), Short = c.array(One).max(1), Long = c.array(One).max(2);
  it("does not take a map into a list whose own rule may refuse it", async () => {
    const Held = c.object({ ns: Long, n: c.int().min(0).max(2) }), Go = c.variants("type", { go: c.object({}) });
    const specification = (made: typeof Short) => v.specifyMachine(c.machine("mapped", { state: Held, command: Go, initial: [{ ns: [1, 2], n: 0 }],
      update: state => ({ state: { ...state, n: c.bind(made, c.map(One, One, state.ns, n => n) as never, kept => kept.$length()) as never } }) }));
    expect(await v.checkMachineTla(specification(Short))).toMatchObject({ status: "undetermined", reason: expect.stringContaining("bind schema validation") as string });
  });
  it("does not append to a choice between lists whose decimals are written in two scales", async () => {
    const Cents = c.array(c.decimal(2).min(new Decimal(0)).max(new Decimal("0.02"))).max(1), Mills = c.array(c.decimal(3).min(new Decimal(0)).max(new Decimal("0.002"))).max(1);
    const Held = c.object({ on: c.boolean(), a: Cents, b: Mills }), Go = c.variants("type", { go: c.object({}) });
    const specification = v.specifyMachine(c.machine("chosen", { state: Held, command: Go, initial: [{ on: false, a: [], b: [] }],
      update: state => ({ state: { ...state, a: c.choose(state.a.$length().$eq(0), c.append(c.choose(state.on, state.a, state.b) as never, new Decimal("0.01") as never) as never, state.a) as never } }) }));
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("preserve append") as string });
  });
});
