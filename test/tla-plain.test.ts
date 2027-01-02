import { describe, expect, it } from "vitest";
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
