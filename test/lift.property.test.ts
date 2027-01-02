import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { effect, each, keep, machine, same, set, specify } from "../src/plain.js";
import { terms, Unread } from "../src/lift.js";
import { attach } from "../src/source.js";
import { interpret } from "../src/model.js";
import { checks, sampler } from "../src/world.js";
import { PRELUDE, program } from "./support/plain-programs.js";

const Tags = set(["x", "y"]);
const Key = c.enum(["x", "y"]);
const State = c.object({
  s: c.enum(["a", "b"]), n: c.int().min(0).max(3), t: c.object({ k: Key, m: c.int().min(0).max(2).optional() }).optional(),
  step: c.variants("at", { idle: c.object({}), busy: c.object({ i: c.int().min(0).max(2), who: Key.optional() }) }),
  on: c.boolean(), log: c.array(Key).max(3), tags: Tags,
  more: c.object({ l: c.array(Key).max(3) }).optional(), st: c.variants("at", { idle: c.object({}), busy: c.object({ q: c.array(Key).max(2) }) }).optional(),
});
const Command = c.variants("type", { go: c.object({}), put: c.object({ v: Key, q: c.int().min(0).max(2).optional() }) });

function random(seed: number): () => number {
  let a = seed;
  return () => { a = a + 0x6d2b79f5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}
const plain = (value: unknown): unknown => Array.isArray(value) ? value.map(plain) : typeof value === "object" && value !== null
  ? Object.fromEntries(Object.entries(value).filter(([, held]) => held !== undefined).map(([key, held]) => [key, plain(held)])) : Object.is(value, -0) ? 0 : value;

// Whether what `terms` read of a drawn program answers as the program does; the number of the answers compared, or undefined where it refused to read it.
function compared(seed: number): number | undefined {
  const next = random(seed), drawing = { pick: <T>(values: readonly T[]) => values[Math.floor(next() * values.length)]!, chance: (p: number) => next() < p };
  const { update, law } = program(drawing);
  const written = `${PRELUDE}const update = ${update};\nconst law = ${law};\n`;
  const functions = new Function("Tags", "each", "keep", "same", "effect", `${attach(written, "drawn.js")}return { update, law };`)(Tags, each, keep, same, effect) as { update: (state: unknown, command: unknown) => unknown; law: (state: unknown) => boolean };
  const spec = specify(machine("drawn", { state: State, command: Command, initial: [{ s: "a", n: 0, step: { at: "idle" }, on: false, log: [], tags: Tags.of() }], update: functions.update as never }), { invariants: { law: functions.law } });
  let read;
  try { read = terms(spec).specification; } catch (error) { if (error instanceof Unread) { if (process.env.CHISEL_TERMS_REFUSED) console.log(seed, error.message); return undefined; } throw new Error(`${(error as Error).message}\n${written}`, { cause: error }); }
  const [states, commands] = [sampler(State as never, [], next), sampler(Command as never, [], next)];
  let answers = 0;
  for (let index = 0; index < 60; index++) {
    const state = states(), command = commands();
    const pairs: [string, () => unknown, () => unknown][] = [
      ["update", () => functions.update(state, command), () => { const refused = interpret(read.machine.refusals, { state, command }) ?? null; return refused === null ? interpret(read.machine.update, { state, command }) : { refused }; }],
      ["law", () => functions.law(state), () => checks(read.invariants[0]!.holds, state)],
    ];
    for (const [what, theirs, ours] of pairs) {
      let expected: unknown;
      try { expected = theirs(); } catch { continue; }
      let actual: unknown;
      try { actual = ours(); } catch (error) { actual = String(error); }
      expect(plain(actual), `seed ${seed}, ${what} from ${JSON.stringify(state)} by ${JSON.stringify(command)}\n${written}`).toStrictEqual(plain(expected));
      answers++;
    }
  }
  return answers;
}

const FROM = Number(process.env.CHISEL_TERMS_SEED ?? 1), PROGRAMS = Number(process.env.CHISEL_TERMS_PROGRAMS ?? 30);
// More of them: CHISEL_TERMS_SEED=1000 CHISEL_TERMS_PROGRAMS=500.
describe("programs drawn at random, read as terms", () => {
  it.each([0, 1, 2])("answer what the programs answer, part %i", part => {
    let answers = 0, refused = 0;
    const each = Math.ceil(PROGRAMS / 3);
    for (let seed = FROM + part * each; seed < FROM + (part + 1) * each; seed++) { const count = compared(seed); if (count === undefined) refused++; else answers += count; }
    // A reader that refused most programs would be held to nothing.
    expect(refused, `${refused} refused`).toBeLessThan(each / 2);
    expect(answers).toBeGreaterThan(each * 50);
  }, Math.max(120_000, PROGRAMS * 4000));
});
