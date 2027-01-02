import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { machine, specify } from "../src/plain.js";
import { terms } from "../src/lift.js";
import { attach } from "../src/source.js";
import * as v from "../src/verification.js";

// What the source asks of JavaScript's own functions, as TLC and TypeScript both run it: TLC finds no state but those TypeScript finds, and finds these of them.
const Name = c.enum(["", "ab", "A-1"]);
const State = c.object({ name: c.string().max(4), n: c.int().min(-3).max(3), ids: c.array(c.int().min(0).max(2)).max(2), tags: c.array(c.string().max(4)).max(2), on: c.boolean() });
const Command = c.variants("type", { put: c.object({ text: Name, q: c.int().min(-2).max(2) }), go: c.object({}) });
type S = c.Infer<typeof State>;
const PUT = "if (command.type === 'put') { const room = s.ids.length + s.tags.length < 2; if (command.q > 0) return { state: room ? { ...s, ids: [...s.ids, command.q] } : s }; if (command.q === 0) return { state: room ? { ...s, tags: [...s.tags, command.text] } : s }; return { state: { ...s, name: command.text, n: command.q } }; }";

describe("what JavaScript's own functions answer, in TLA+", { timeout: 60_000 }, () => {
  it.each([
    ["what is left of a division", "return { state: { ...s, n: (s.n % 2) + 0, on: s.n % 3 === 0 } };"],
    ["a quotient rounded down", "return { state: { ...s, n: Math.floor(s.n / 2) } };"],
    ["a quotient rounded up, by less than nought", "return { state: { ...s, n: Math.ceil(s.n / -2) + 0 } };"],
    ["a quotient rounded to the nearest, and cut off", "return { state: { ...s, n: Math.round(s.n / 2) + 0, on: Math.trunc(s.n / 2) === -1 } };"],
    ["a division by what may be nought", "if (s.ids.length === 0) return { state: s }; return { state: { ...s, n: 3 % s.ids.length, on: Number.isInteger(s.n / 2) } };"],
    ["the length of a text", "return { state: { ...s, n: Math.min(s.name.length, 3), on: s.name.trim().length > 0 } };"],
    ["a regular expression", "return { state: { ...s, on: /^[A-Z]-\\d+$/.test(s.name) || s.tags.some(t => /b/.test(t)) } };"],
    ["texts put together and taken apart", "return { state: { ...s, name: s.name.slice(0, 1).toUpperCase(), on: s.name.startsWith('a') || s.name + '!' === 'ab!' } };"],
    ["a method asked with more and with less", "return { state: { ...s, name: s.name.slice(0), on: s.name.slice(0, s.n) === 'a' } };"],
    ["a list put in order", "return { state: { ...s, ids: s.ids.toSorted((a, b) => b - a), on: s.ids.toReversed()[0] === 1 } };"],
    ["texts put in order", "return { state: { ...s, tags: [...s.tags].sort() } };"],
    ["a list with nothing twice", "return { state: { ...s, ids: [...new Set(s.ids)], on: new Set(s.tags).size < s.tags.length } };"],
    ["counting by a map", "const seen = new Map(); for (const id of s.ids) seen.set(id, (seen.get(id) ?? 0) + 1); return { state: { ...s, n: seen.get(1) ?? 0, on: seen.has(2) } };"],
    ["a loop as long as a number", "let n = s.n; while (n > 1) n -= 2; return { state: { ...s, n } };"],
    ["a refusal from within a loop", "for (const id of s.ids) if (id === 2) return { refused: `no ${id}` }; return { state: { ...s, n: 0 } };"],
  ])("%s", async (_, body) => {
    const written = new Function(`${attach(`const update = (s, command) => { ${PUT} ${body} };\n`, "written.js")}return update;`)() as never;
    const plain = specify(machine("written", { state: State, command: Command, initial: [{ name: "", n: 0, ids: [], tags: [], on: false }], update: written }), {});
    const { machine: read } = terms(plain).specification, found: S[] = [...plain.machine.initial], known = new Set(found.map(state => JSON.stringify(state)));
    // The states the functions themselves lead to.
    for (const state of found) for (const command of v.valuesOf(Command)) { const { state: next } = c.runMachine(plain.machine, state, command); if (!known.has(JSON.stringify(next))) { known.add(JSON.stringify(next)); found.push(next); } }
    expect(found.length).toBeGreaterThan(20);
    const goal = (state: S, index: number) => v.reach<S>(`state ${index}`, held => (held as never as { $eq(other: unknown): never }).$eq(state));
    const asked = v.specifyMachine(read, { invariants: [c.invariant<S>("one of those", held => c.or(...found.map(state => (held as never as { $eq(other: unknown): never }).$eq(state))) as never)], reaches: [found.at(-1)!, found[Math.floor(found.length / 2)]!].map(goal) });
    const theirs = await v.checkMachineTla(asked);
    expect(theirs, theirs.reason).toMatchObject({ status: "held", reached: [{ status: "reached" }, { status: "reached" }] });
  });

  it("is asked of what the command holds, where two cases hold it otherwise", async () => {
    const Held = c.object({ name: c.string().max(4), n: c.int().min(0).max(9), ids: c.array(c.int().min(0).max(5)).max(2) });
    const Says = c.variants("type", { put: c.object({ text: Name, q: c.int().min(0).max(5) }), add: c.object({ text: c.enum(["abc", "x-9"]), q: c.int().min(1).max(3) }), go: c.object({}) });
    const body = `if (command.type === 'go') return { state: { ...s, ids: [] } };
      if (command.type === 'add' && s.n + command.q < 7) return { state: { ...s, n: s.n + command.q, name: command.text.slice(1) } };
      if (/^[a-z]+$/.test(command.text) || s.ids.length === 2) return { state: { ...s, n: command.text.length, name: command.text } };
      return { state: { ...s, ids: [...s.ids, command.q].sort((a, b) => a - b) } };`;
    const written = new Function(`${attach(`const update = (s, command) => { ${body} };\nconst laws = { ordered: s => s.ids.every((id, at) => at === 0 || s.ids[at - 1] <= id), short: s => s.name.length <= 3 };\n`, "written.js")}return { update, laws };`)() as never as { update: never; laws: never };
    const plain = specify(machine("says", { state: Held, command: Says, initial: [{ name: "", n: 0, ids: [] }], update: written.update }), { invariants: written.laws });
    const ours = v.checkMachine(plain), theirs = await v.checkMachineTla(terms(plain).specification);
    expect(ours.status).toBe("held");
    expect(theirs, theirs.reason).toMatchObject({ status: "held", validation: { status: "validated" } });
  });
  it("is asked in a law and a goal as in a step", async () => {
    const written = new Function(`${attach("const update = (s, command) => { " + PUT + " return { state: s }; };\nconst laws = { named: s => s.name.startsWith('A') || s.name.length < 3 };\nconst reaches = { two: s => s.name.includes('-') && /[0-9]$/.test(s.name) };\n", "written.js")}return { update, laws, reaches };`)() as never as { update: never; laws: never; reaches: never };
    const plain = specify(machine("asked", { state: State, command: Command, initial: [{ name: "", n: 0, ids: [], tags: [], on: false }], update: written.update }), { invariants: written.laws, reaches: written.reaches });
    const report = await v.checkMachineTla(terms(plain).specification);
    expect(report, report.reason).toMatchObject({ status: "held", reached: [{ status: "reached" }] });
  });

  it("stops at a bind of a field the command's case has not, whether anything reads it or not", async () => {
    const Item = c.int().min(0).max(1), Held = c.object({ n: c.int().min(0).max(1) }), Either = c.variants("type", { a: c.object({ x: Item }), b: c.object({}) });
    const bound = v.specifyMachine(c.machine("bound", { state: Held, command: Either, initial: [{ n: 0 }], update: (state, command) => c.bind(Item, (command as never as { x: number }).x as never, () => ({ state })) as never }), {});
    for (const options of [{}, { validationLimit: 1 }]) expect((await v.checkMachineTla(bound, options)).status).toBe("undetermined");
  });
});
