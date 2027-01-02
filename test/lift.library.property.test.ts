import { Decimal } from "decimal.js";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { effect, keep, machine, same, specify } from "../src/plain.js";
import { terms, Unread } from "../src/lift.js";
import { attach } from "../src/source.js";
import { interpret } from "../src/model.js";
import { checks, mulberry32 } from "../src/world.js";
import { PRELUDE, program } from "./support/library-programs.js";

const Kind = c.enum(["draft", "open", "closed"]);
// No bounds, so an update the program writes is a state whatever it is worked out to.
const State = c.object({
  name: c.string(), email: c.string(), code: c.string().optional(), kind: Kind, n: c.int().min(0).max(9), z: c.int(), on: c.boolean(), price: c.decimal(2), day: c.date(),
  ids: c.array(c.int()), tags: c.array(c.string()), lines: c.array(c.object({ sku: c.string(), kind: Kind, qty: c.int(), at: c.int() })), stock: c.record(c.int()),
});
const Command = c.object({ sku: c.string(), by: c.int() });
const TEXTS = ["", "a", "b", "A", "ab", "a-b", "b-1", " a", "a ", "  ", "open", "\u00e9", "e", "\u00e9a", "\u{1f600}", "\uff5e", "toString", "__proto__", "none", "12", "\u01c6", "stra\u00dfe", "a\n"];
const plain = (value: unknown): unknown => value instanceof Decimal ? `decimal ${value.toString()}` : value instanceof Temporal.PlainDate ? `day ${value.toString()}` : typeof value === "string" ? value.normalize("NFC") : Array.isArray(value) ? value.map(plain) : typeof value === "object" && value !== null
  ? Object.fromEntries(Object.entries(value).filter(([, held]) => held !== undefined).map(([key, held]) => [key, plain(held)])) : Object.is(value, -0) ? 0 : value;
const exactly = (error: unknown) => /outside the exact number range|exceeds the safe range/.test(String(error));

function compared(seed: number): { answers: number; updates: number; excused: number } | undefined {
  const next = mulberry32(seed), pick = <T>(values: readonly T[]) => values[Math.floor(next() * values.length)]!, chance = (p: number) => next() < p;
  const { update, law } = program({ pick, chance }), written = `${PRELUDE}const update = ${update};\nconst law = ${law};\n`;
  new Function(written);
  const functions = new Function("Decimal", "keep", "same", "effect", `${attach(written, "drawn.js")}return { update, law };`)(Decimal, keep, same, effect) as { update: (state: unknown, command: unknown) => unknown; law: (state: unknown) => boolean };
  const upTo = <T>(most: number, make: () => T): T[] => Array.from({ length: Math.floor(next() * (most + 1)) }, make), int = () => pick([0, 1, 2, 3, -1, -2, 5, 7, 12]);
  const state = () => ({ name: pick(TEXTS), email: pick(TEXTS), ...chance(0.5) ? { code: pick(TEXTS) } : {}, kind: pick(["draft", "open", "closed"]), n: Math.floor(next() * 10), z: int(), on: chance(0.5), price: new Decimal(pick(["0", "1", "1.5", "-0.25", "2.05", "10.99"])), day: Temporal.PlainDate.from(pick(["2026-01-01", "2024-02-29", "2026-02-28", "2025-12-31"])),
    ids: upTo(4, int), tags: upTo(3, () => pick(TEXTS)), lines: upTo(3, () => ({ sku: pick(TEXTS), kind: pick(["draft", "open", "closed"]), qty: int(), at: int() })), stock: Object.fromEntries(upTo(3, () => [pick(TEXTS), int()])) });
  const spec = specify(machine("drawn", { state: State, command: Command, initial: [{ name: "", email: "", kind: "draft", n: 0, z: 0, on: false, price: new Decimal(0), day: Temporal.PlainDate.from("2026-01-01"), ids: [], tags: [], lines: [], stock: {} }], update: functions.update as never }), { invariants: { law: functions.law } });
  let read;
  try { read = terms(spec); } catch (error) { if (error instanceof Unread) { if (process.env.CHISEL_TERMS_REFUSED) console.log(seed, error.message); return undefined; } throw new Error(`seed ${seed}: ${(error as Error).message}\n${written}`, { cause: error }); }
  let answers = 0, updates = 0, excused = 0;
  for (let index = 0; index < 60; index++) {
    const before = State.parse(state()), by = Command.parse({ sku: pick(TEXTS), by: int() });
    if (!before.success || !by.success) throw new Error("a drawn state is no state");
    const scope = { state: before.value, command: by.value }, { machine: model, invariants } = read.specification;
    for (const [what, theirs, ours, asked] of [
      ["update", () => functions.update(before.value, by.value), () => { const refused = model.refusals === undefined ? null : interpret(model.refusals, scope) ?? null; return refused === null ? interpret(model.update, scope) : { refused }; }, scope],
      ["law", () => functions.law(before.value), () => checks(invariants[0]!.holds, before.value), before.value],
    ] as const) {
      const holds = read.assumes.every(one => { if (one.in !== what) return true; try { return checks(one.holds, asked); } catch (error) { if (exactly(error)) return false; throw error; } });
      let expected: unknown, actual: unknown, threw = false;
      try { expected = theirs(); } catch { threw = true; }
      // An error, or a number that is none, is claimed of nothing: an assumption says so, and it must.
      if (!holds) { excused++; continue; }
      try { actual = ours(); } catch (error) { if (exactly(error)) { excused++; continue; } actual = String(error); }
      const place = `seed ${seed}, ${what} from ${JSON.stringify(before.value)} by ${JSON.stringify(by.value)}\n${written}`;
      // What the state schema refuses the machine refuses too, by either way of writing it.
      if (typeof actual === "string" && what === "update" && !threw) { const made = (expected as { state?: unknown }).state; if (made !== undefined && !State.parse(made).success) continue; }
      expect(threw, place).toBe(false);
      expect(plain(actual), place).toStrictEqual(plain(expected));
      answers++;
      if (what === "update") updates++;
    }
  }
  return { answers, updates, excused };
}

const FROM = Number(process.env.CHISEL_TERMS_SEED ?? 1), PROGRAMS = Number(process.env.CHISEL_TERMS_PROGRAMS ?? 40);
// More of them: CHISEL_TERMS_SEED=1000 CHISEL_TERMS_PROGRAMS=500.
describe("programs asking JavaScript's own functions, drawn at random and read as terms", () => {
  it("answer what the programs answer", () => {
    let answers = 0, updates = 0, excused = 0, refused = 0;
    const wrong: string[] = [];
    for (let seed = FROM; seed < FROM + PROGRAMS; seed++) {
      try { const count = compared(seed); if (count === undefined) refused++; else { answers += count.answers; updates += count.updates; excused += count.excused; } } catch (error) { wrong.push(`seed ${seed}: ${(error as Error).message}`); if (!process.env.CHISEL_TERMS_ALL) break; }
    }
    if (process.env.CHISEL_TERMS_REFUSED) for (const one of wrong) console.log("WRONG", one);
    if (process.env.CHISEL_TERMS_REFUSED) console.log({ answers, excused, refused, wrong: wrong.length });
    expect(wrong).toStrictEqual([]);
    // A reader that refused most programs, or assumed most answers away, would be held to nothing.
    expect(refused, `${refused} refused`).toBeLessThan(PROGRAMS / 2);
    expect(answers).toBeGreaterThan(excused);
    // The laws alone would say nothing of the updates.
    expect(updates).toBeGreaterThan(answers / 4);
  }, 600_000);
});
