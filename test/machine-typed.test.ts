import { describe, expect, it } from "vitest";
import { Decimal } from "decimal.js";
import * as chisel from "../src/index.js";
import { builtin } from "../src/builtin.js";
import { interpret } from "../src/model.js";
import { compiledOutputs } from "../src/machine-step.js";
import { allowSteps } from "../src/step-limit.js";

// A program read for each command, and one of many parts and more room than a model written by hand, read once for every command: both held here to the general reading,
// on what is told of a value beforehand (the case of a sum in a sum, a field that is there, numbers of one kind).
const c: any = chisel;
const q = (n: number, d = 1) => new chisel.Rational(BigInt(n), BigInt(d));
const Row = c.object({ id: c.int(), amount: c.rational(), kind: c.enum(["in", "out"]), note: c.string().optional() });
const Rows = c.array(Row);
const Inner = c.variants("is", { cash: c.object({ paid: c.rational() }), card: c.object({ digits: c.string(), rows: Rows }) });
const Source = c.variants("is", { none: c.object({}), some: c.object({ rows: Rows, by: Inner }), other: c.object({ id: c.int(), by: Inner.optional() }) });
const State = c.object({ rows: Rows, few: c.array(c.int()), big: c.int(), source: Source, price: c.decimal(2), on: c.boolean(), last: Row.optional() });
const row = (id: number, amount: chisel.Rational, kind = "in", note?: string) => ({ id, amount, kind, ...note === undefined ? {} : { note } });
const states = [
  { rows: [], few: [], big: 0, source: { is: "none" }, price: new Decimal("1.50"), on: true },
  { rows: [row(0, q(1)), row(1, q(-1, 2), "out", "n")], few: [1, 2], big: Number.MAX_SAFE_INTEGER, source: { is: "some", rows: [row(3, q(3))], by: { is: "cash", paid: q(1) } }, price: new Decimal("0"), on: false, last: row(1, q(0), "out") },
  { rows: [row(2, q(1, 3)), row(1, q(2, 3), "out"), row(0, q(5), "in", "")], few: [0, 4, 4], big: -3, source: { is: "some", rows: [], by: { is: "card", digits: "é1", rows: [row(0, q(0))] } }, price: new Decimal("-0.25"), on: true, last: row(0, q(5), "in", "n") },
  { rows: [row(1, q(0))], few: [0], big: 2, source: { is: "other", id: 7, by: { is: "card", digits: "", rows: [] } }, price: new Decimal("12"), on: false },
  { rows: [row(1, q(0), "out"), row(1, q(0), "out")], few: [3], big: 1, source: { is: "other", id: 0 }, price: new Decimal("12"), on: true, last: row(9, q(-4)) },
];
// Parts enough for the program to be read once for all of its commands.
const MANY = Array.from({ length: 1_100 }, () => 0);
const programOf = (build: (state: any) => unknown) => {
  const machine = c.machine("m", { state: State, command: c.enum(["go"]), initial: [states[0]], update: (state: any, _command: any) => c.bind(c.array(c.int()), MANY, () => build(state)) });
  const each = compiledOutputs(machine, ["go"] as never[]);
  allowSteps(machine.update, 10_000_000);
  return { update: machine.update, runs: [each, compiledOutputs(machine, ["go"] as never[])] };
};
const general = (update: unknown, state: unknown) => { try { return { answer: interpret(update, { state, command: "go" }) }; } catch (error) { return { error }; } };
const agrees = (build: (state: any) => unknown) => {
  const { update, runs } = programOf(build);
  let answered = 0;
  // Asked again and in another order, since a part keeps what it answered.
  for (const index of [0, 1, 1, 2, 3, 4, 2, 0, 4, 1, 3]) {
    const { answer, error } = general(update, states[index]);
    if (error === undefined) answered++;
    for (const run of runs) expect(run(states[index] as never, 0)).toStrictEqual(error === undefined ? answer : undefined);
  }
  return answered;
};

describe("a program the search reads beforehand", () => {
  const sum = (rows: any) => c.fold(Row, c.rational(), rows, q(0), (all: any, one: any) => c.arithmetic("add", all, one.amount));
  const programs: Record<string, [number, (state: any) => unknown]> = {
    "stops where a value nobody reads divides by nought": [9, s => c.bind(c.rational(), c.quotient(1, s.big), () => c.choose(s.on, "a", "b"))],
    "stops where a value nobody reads is past the safe integers": [8, s => c.bind(c.int(), c.arithmetic("add", s.big, 1), () => "a")],
    "stops where its schema refuses a value nobody reads": [9, s => c.bind(c.array(c.int()).max(2), c.map(Row, c.int(), s.rows, (one: any) => one.id), () => "a")],
    "goes on where the value that would stop it stands in the branch not taken": [11, s => c.choose(s.big.$eq(0), "none", c.bind(c.rational(), c.quotient(1, s.big), (part: any) => part))],
    "keeps the element of a walk while a value bound outside it walks": [11, s => c.bind(Rows, c.fold(Row, Rows, s.rows, [], (kept: any, one: any) => c.choose(one.kind.$eq("in"), c.append(kept, one), kept)), (kept: any) =>
      c.map(Row, c.object({ others: c.int(), id: c.int() }), s.rows, (one: any) => ({ others: kept.$length(), id: one.id })))],
    "stops where a comparison nobody reads the answer of has none": [0, s => c.bind(c.boolean(), c.choose(s.price.$gt("not a number"), true, false), () => "a")],
    "tells the case of a sum in a sum": [11, s => c.choose(s.source.is.$eq("some"), c.choose(s.source.by.is.$eq("card"), s.source.by.digits, sum(s.source.rows)), "none")],
    "reads a field that is known to be there": [11, s => c.choose(c.and(s.$hasKey("last"), s.last.kind.$eq("out")), s.last.amount, c.choose(s.$hasKey("last"), c.choose(s.last.$hasKey("note"), s.last.note, "no note"), "none"))],
    "compares with a field that may be missing": [11, s => [c.choose(s.last.kind.$eq("out"), 1, 0), c.choose(s.last.kind.$ne("out"), 1, 0), c.choose(s.last.id.$lt(1), 1, 0), c.choose(s.source.by.digits.$ne(""), 1, 0)]],
    "comes to one answer by a line of choices": [11, s => {
      const line = (then: unknown) => c.choose(s.on, c.choose(s.rows.$length().$gt(1), c.choose(s.big.$lt(0), then, "no"), "no"), "no");
      return [line("a"), line(sum(s.rows)), c.choose(s.on, c.choose(s.rows.$length().$gt(1), "b", "no"), "no"), c.choose(s.on, "no", c.choose(s.big.$eq(2), "no", "c"))];
    }],
    "walks a list in a walk of another": [11, s => c.fold(Row, c.rational(), s.rows, q(0), (all: any, one: any) => c.bind(c.rational(), c.fold(Row, c.rational(), s.rows, all, (inner: any, other: any) => c.choose(other.id.$lte(one.id), c.arithmetic("add", inner, other.amount), inner)), (part: any) => c.arithmetic("multiply", part, one.amount)))],
  };
  it.each(Object.entries(programs))("%s", (_name, [answered, build]) => { expect(agrees(build)).toBe(answered); });

  // Programs drawn from what the reader knows, each part one that may stop a run or not.
  type Names = { ints: any[]; rationals: any[]; lists: any[]; rows: any[] };
  const drawnBy = (seed: number) => {
    let at = seed;
    const random = () => { at = at + 0x6d2b79f5 | 0; let t = Math.imul(at ^ at >>> 15, 1 | at); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 2 ** 32; };
    const among = <T>(all: readonly T[]): T => all[Math.floor(random() * all.length)]!;
    const within = (names: Names, more: Partial<Names>): Names => ({ ints: [...names.ints, ...more.ints ?? []], rationals: [...names.rationals, ...more.rationals ?? []], lists: [...names.lists, ...more.lists ?? []], rows: [...names.rows, ...more.rows ?? []] });
    const build = (s: any) => {
      const start: Names = { ints: [s.big, s.rows.$length(), s.few.$length()], rationals: [], lists: [s.rows], rows: [] };
      const condition = (names: Names, depth: number): any => {
        const one = names.rows.length > 0 ? among(names.rows) : undefined;
        return among<() => any>([
          () => among(names.ints)[among(["$lt", "$gte", "$eq", "$ne"])](among([0, 1, 2])), () => s.on.$eq(among([true, false])), () => s.price.$gt(new Decimal("1")),
          () => s.source.is[among(["$eq", "$ne"])](among(["none", "some", "other"])), () => s.source.by.is.$eq(among(["cash", "card"])), () => s.$hasKey("last"), () => s.last.$hasKey("note"), () => s.last.note[among(["$eq", "$ne"])]("n"),
          () => s.last.amount.$lt(q(1)), () => s.source.by.digits.$startsWith("é"), () => among(names.lists).$any((row: any) => row.kind.$eq("out")), () => among(names.lists).$all((row: any) => row.id.$lt(among(names.ints))),
          ...one === undefined ? [] : [() => one.kind.$eq("in"), () => one.$hasKey("note"), () => one.amount[among(["$eq", "$ne", "$lt"])](names.rationals.length > 0 ? among(names.rationals) : q(0)), () => one.id.$eq(among(names.ints))],
          ...names.rationals.length === 0 ? [] : [() => among(names.rationals).$gte(q(0)), () => among(names.rationals).$eq(among(names.rationals))],
          ...depth === 0 ? [] : [() => c.and(condition(names, depth - 1), condition(names, depth - 1)), () => c.or(condition(names, depth - 1), condition(names, depth - 1)), () => c.not(condition(names, depth - 1))],
        ])();
      };
      const rational = (names: Names, depth: number): any => depth === 0 ? among([q(0), q(1, 2), q(-2), ...names.rationals, ...names.rows.map(one => one.amount)]) : among<() => any>([
        () => rational(names, 0), () => c.arithmetic(among(["add", "subtract", "multiply"]), rational(names, depth - 1), rational(names, depth - 1)), () => c.arithmetic("divide", rational(names, depth - 1), rational(names, depth - 1)),
        () => c.quotient(among(names.ints), among([2, 3, among(names.ints)])), () => c.choose(condition(names, 1), rational(names, depth - 1), rational(names, depth - 1)),
        () => c.fold(Row, c.rational(), list(names, depth - 1), rational(names, 0), (all: any, one: any) => rational(within(names, { rationals: [all], rows: [one] }), depth - 1)), () => bound(names, depth - 1, rational),
      ])();
      const integer = (names: Names, depth: number): any => depth === 0 ? among([0, 1, ...names.ints, ...names.rows.map(one => one.id)]) : among<() => any>([
        () => integer(names, 0), () => c.arithmetic(among(["add", "subtract", "multiply"]), integer(names, depth - 1), integer(names, depth - 1)), () => among(names.ints).$plus(1), () => c.choose(condition(names, 1), integer(names, depth - 1), integer(names, depth - 1)),
        () => c.fold(Row, c.int(), list(names, depth - 1), 0, (all: any, one: any) => c.choose(condition(within(names, { rows: [one] }), 1), c.arithmetic("add", all, 1), all)), () => bound(names, depth - 1, integer),
      ])();
      const list = (names: Names, depth: number): any => depth === 0 ? among(names.lists) : among<() => any>([
        () => among(names.lists), () => c.fold(Row, Rows, list(names, depth - 1), [], (kept: any, one: any) => c.choose(condition(within(names, { rows: [one] }), 1), c.append(kept, one), kept)),
        () => c.map(Row, Row, list(names, depth - 1), (one: any) => ({ id: integer(within(names, { rows: [one] }), depth - 1), amount: rational(within(names, { rows: [one] }), depth - 1), kind: one.kind })),
        () => c.choose(condition(names, 1), list(names, depth - 1), list(names, depth - 1)), () => c.choose(s.source.is.$eq("some"), s.source.rows, list(names, depth - 1)), () => bound(names, depth - 1, list),
      ])();
      const bound = (names: Names, depth: number, then: (names: Names, depth: number) => any): any => among<() => any>([
        () => c.bind(c.rational(), rational(names, depth), (value: any) => then(within(names, { rationals: [value] }), depth)),
        () => c.bind(among([c.int(), c.int().max(2)]), integer(names, depth), (value: any) => then(within(names, { ints: [value] }), depth)),
        () => c.bind(among([Rows, c.array(Row).max(2)]), list(names, depth), (value: any) => then(within(names, { lists: [value], ints: [value.$length()] }), depth)),
      ])();
      const early = (names: Names, depth: number): any => depth === 0 ? "none" : c.choose(condition(names, 1), bound(names, 1, (inner, left) => random() < 0.5 ? early(inner, depth - 1) : rational(inner, left)), "none");
      return bound(start, 2, names => bound(names, 2, more => [early(more, 3), rational(more, 2), integer(more, 2), list(more, 2), c.choose(condition(more, 2), c.choose(condition(more, 2), rational(more, 1), "no"), "no")]));
    };
    return build;
  };
  it("answers what the general reading answers of programs drawn at random, and stops where it stops", () => {
    const count = Number(process.env.CHISEL_TYPED_PROGRAMS ?? 150), from = Number(process.env.CHISEL_TYPED_SEED ?? 1);
    let answered = 0, asked = 0, refused = 0;
    for (let seed = from; seed < from + count; seed++) {
      let build: (state: any) => unknown;
      try { programOf(build = drawnBy(seed)); } catch { refused++; continue; }
      // The same draws again, for the program that is asked.
      try { answered += agrees(build = drawnBy(seed)); } catch (error) { throw new Error(`seed ${seed}: ${(error as Error).message}`, { cause: error }); }
      asked += 11;
    }
    expect(refused).toBeLessThan(count / 5);
    expect(answered).toBeGreaterThan(asked / 5);
    expect(answered).toBeLessThan(asked);
  });

  // Told apart by what stands for an answer where there is none, they are not one part.
  it("keeps apart two calls that differ only in what they answer of a missing value", () => {
    expect(agrees(s => [true, false].map(other => builtin("text startsWith", [s.last.note, "n"], other)))).toBe(11);
  });

  // One program for all of the commands, each a value it is given, against the general reading of each.
  it("answers each command of an update read once for all of them", () => {
    const Command = c.variants("do", { add: c.object({ row: Row }), take: c.object({ id: c.int(), many: c.int().optional() }), none: c.object({}) });
    const commands = [{ do: "add", row: row(4, q(1, 4)) }, { do: "add", row: row(0, q(0), "out", "n") }, { do: "take", id: 1 }, { do: "take", id: 0, many: 2 }, { do: "none" }];
    const { update } = c.machine("m", { state: State, command: Command, initial: [states[0]], update: (state: any, command: any) => c.bind(c.array(c.int()), MANY, () =>
      c.choose(command.do.$eq("add"), { rows: c.append(state.rows, command.row), by: command.row.amount }, c.choose(command.do.$eq("take"), {
        rows: c.fold(Row, Rows, state.rows, [], (kept: any, one: any) => c.choose(one.id.$eq(command.id), kept, c.append(kept, one))),
        by: c.choose(command.$hasKey("many"), c.quotient(state.big, command.many), q(1)),
      }, { rows: state.rows, by: c.quotient(1, state.big) }))) });
    allowSteps(update, 10_000_000);
    const run = compiledOutputs({ state: State, command: Command, update } as never, commands as never[]);
    let stopped = 0;
    for (const state of [...states, ...states.toReversed()]) for (const [index, command] of commands.entries()) {
      let expected: unknown;
      try { expected = interpret(update, { state, command }); } catch { stopped++; }
      expect(run(state as never, index)).toStrictEqual(expected);
    }
    expect(stopped).toBe(2);
  });
});
