import { expect } from "vitest";
import { Decimal } from "decimal.js";
import * as c from "../../src/index.js";
import { effect, keep, machine, same, specify } from "../../src/plain.js";
import { terms, Unread } from "../../src/lift.js";
import { attach } from "../../src/source.js";
import { runMachineOutcomes } from "../../src/verification.js";
import { checks, mulberry32, sampler } from "../../src/world.js";

// What JavaScript says of each of these is easy to read wrongly: each is read as the function answers, or refused.
const State = c.object({
  log: c.array(c.enum(["x", "y"])).max(3), n: c.int().min(0).max(14), on: c.boolean(), k: c.enum(["x", "y"]).optional(), dig: c.enum(["0", "1"]), str: c.string(),
  t: c.object({ m: c.int().min(0).max(3), u: c.object({ w: c.int().min(0).max(1) }).optional() }).optional(),
  ll: c.array(c.object({ in: c.array(c.enum(["x", "y"])).max(2) })).max(2), a: c.int().min(0), b: c.int().min(0), z: c.int64(), q: c.number(),
  price: c.decimal(2), ps: c.array(c.decimal(2)).max(2), cur: c.object({ q: c.int().min(0).max(1) }), os: c.array(c.object({ q: c.int().min(0).max(1) })).max(2),
  bs: c.array(c.boolean()).max(2), ns: c.array(c.int()).max(3), ss: c.array(c.string()).max(2), zs: c.array(c.int64()).max(2), rs: c.array(c.record(c.int())).max(2), day: c.jsDate(), days: c.array(c.jsDate()).max(2),
  more: c.object({ l: c.array(c.int().min(0).max(3)).max(3) }).optional(),
  r: c.rational(), rl: c.array(c.rational()).max(2),
  vs: c.array(c.variants("at", { idle: c.object({}), busy: c.object({ i: c.int().min(0).max(3) }) })).max(2),
});
const Command = c.variants("type", { go: c.object({}) });
export type Given = Partial<Record<string, unknown>>;
const start: c.Infer<typeof State> = { log: [], n: 0, on: false, dig: "0", str: "", ll: [], a: 0, b: 0, z: 0n, q: 0, price: new Decimal(0), ps: [], cur: { q: 0 }, os: [], bs: [], ns: [], ss: [], zs: [], rs: [], day: new Date(0), days: [], r: new c.Rational(0n), rl: [], vs: [] };
const PRELUDE = `const TAB = { x: 1, y: 2 }, LIST = ["p", "q"];\n`;
// A sum past the exact whole numbers fails what is assumed of it; an assumption that stops otherwise is a mistake of the reader.
const failing = (holds: () => boolean) => { try { return !holds(); } catch (error) { if (/exceeds the safe range|outside the exact number range/.test(String(error))) return true; throw error; } };
export function specified(update: string, law: string) {
  const functions = new Function("keep", "same", "effect", "Rational", `${attach(`${PRELUDE}const update = ${update};\nconst law = ${law};\n`, "written.js")}return { update, law };`)(keep, same, effect, c.Rational) as { update: never; law: never };
  return specify(machine("written", { state: State, command: Command, initial: [start], update: functions.update }), { invariants: { law: functions.law } });
}
// States that lists, texts and the numbers between them are told apart by, which are seldom drawn.
export const GIVEN: readonly Given[] = [
  { log: ["x", "y"], ns: [1], ss: ["a"], n: 1, k: "x", os: [{ q: 1 }] }, { log: ["x", "x"], ns: [1, 2], ss: ["b", "a"], n: 2, k: "y", str: "a", os: [{ q: 0 }, { q: 1 }], on: true },
  { log: ["y", "x", "y"], ns: [2, 1, 2], ss: [" ", "ab"], n: 3, str: "é", os: [{ q: 1 }, { q: 1 }], bs: [true, false], zs: [3n, 1n] }, { log: ["y"], ns: [1, 1, 3], ss: ["A", "b"], n: 5, str: "ab", dig: "1", zs: [1n], os: [{ q: 1 }, { q: 0 }] },
  { log: ["y", "y", "x"], ns: [3, 2, 1], ss: ["", "abc"], n: 0, str: "😀", on: true, cur: { q: 1 }, ll: [{ in: ["x", "x"] }, { in: ["y"] }] }, { log: ["x", "y", "x"], ns: [0, 5, 7], ss: ["x😀", "xﬀ"], n: 14, str: " ", bs: [true], vs: [{ at: "busy", i: 3 }, { at: "idle" }] },
  { log: ["x"], ns: [-1, 1], ss: ["J̌", "ΐ"], n: 4, str: "b", vs: [{ at: "idle" }, { at: "busy", i: 0 }], a: 2 },
];
// "refused", or "read" where every answer over many states is the function's, an assumption failing wherever it throws.
export function reading(update: string, law: string, given: readonly Given[] = []): string {
  const spec = specified(update, law);
  let read;
  try { read = terms(spec); } catch (error) { if (error instanceof Unread) { if (process.env.WHY) console.error(error.message); return "refused"; } throw error; }
  const draw = sampler(State as never, [], mulberry32(7)), command = { type: "go" } as const;
  const ran = (run: () => unknown) => { try { return { answer: run() }; } catch { return "throws"; } };
  for (const state of [...given.map(one => ({ ...start, ...one })), ...Array.from({ length: 1500 }, () => draw())] as c.Infer<typeof State>[]) {
    for (const [what, scope, ask] of [["update", { state, command }, (one: typeof spec) => outcomesOf(one.machine, state, command)], ["law", state, (one: typeof spec) => checks(one.invariants[0]!.holds, state)]] as const) {
      // The one that answers the same whatever the state is not what is asked about.
      if (what === "update" ? update === stays : law === holds) continue;
      if (read.assumes.some(one => one.in === what && failing(() => checks(one.holds, scope)))) continue;
      expect(ran(() => ask(read.specification)), `${what} of ${law}\n${update}`).toStrictEqual(ran(() => ask(spec)));
    }
  }
  return "read";
}
function outcomesOf(...asked: Parameters<typeof runMachineOutcomes>) { const outcomes = runMachineOutcomes(...asked); if (outcomes.some(one => one.error !== undefined)) throw new Error("stopped"); return outcomes; }
export const stays = "s => ({ state: s })", holds = "s => true";
