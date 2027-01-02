import { describe, expect, it } from "vitest";
import * as chisel from "../src/index.js";
import { deepEqual } from "../src/equal.js";
import { compiledOutputs } from "../src/machine-step.js";
import { takes } from "../src/machine-types.js";
import { interpret } from "../src/model.js";
import { mulberry32 } from "../src/world.js";

// Without the types of what is built: what is asked here is how each is read.
const c: any = chisel;
const q = (n: number, d = 1) => new chisel.Rational(BigInt(n), BigInt(d));
const Row = c.object({ id: c.int(), amount: c.rational(), on: c.boolean() });
const Doc = c.variants("is", { none: c.object({}), some: c.object({ n: c.int(), rows: c.array(Row) }) });
const State = c.object({ a: c.int(), b: c.int(), on: c.boolean(), r: c.rational(), rows: c.array(Row), doc: Doc });
const Small = c.int().max(2), Few = c.array(Row).max(1);

// The updates `terms` reads off functions name every value they work out, hundreds in a row, each written with the choices that led to it. Drawn here in
// small: names one after another that share and nest their conditions, name others within them, walk lists and are refused by their schema now and then.
type Kind = "int" | "rational" | "boolean" | "row" | "rows" | "doc";
const KINDS: readonly Kind[] = ["int", "int", "int", "rational", "boolean", "row", "rows", "rows", "doc"];
interface Names { readonly of: Record<Kind, readonly any[]>; readonly conditions: readonly any[] }
function drawn(seed: number): (state: any) => unknown {
  const random = mulberry32(seed), below = (n: number) => Math.floor(random() * n), pick = <T>(list: readonly T[]): T => list[below(list.length)]!;
  const schemaOf = (kind: Kind): any => kind === "int" ? below(8) === 0 ? Small : c.int() : kind === "rational" ? c.rational() : kind === "boolean" ? c.boolean() : kind === "row" ? Row : kind === "doc" ? Doc : below(8) === 0 ? Few : c.array(Row);
  const named = (names: Names, kind: Kind, place: any): Names => {
    const asked = kind === "int" ? place.$gt(below(4) - 1) : kind === "boolean" ? place.$eq(true) : kind === "rational" ? place.$lt(q(1)) : kind === "row" ? place.on.$eq(true) : kind === "rows" ? place.$length().$gte(below(3)) : place.is.$eq("some");
    return { of: { ...names.of, [kind]: [...names.of[kind], place] }, conditions: below(2) === 0 ? [...names.conditions, asked] : names.conditions };
  };
  const condition = (names: Names): any => {
    const one = pick(names.conditions);
    return below(4) === 0 ? (below(2) === 0 ? c.and : c.or)(one, pick(names.conditions)) : below(5) === 0 ? c.not(one) : one;
  };
  const constant = (kind: Kind): any => kind === "int" ? below(5) : kind === "rational" ? q(below(3), 2) : kind === "boolean" ? below(2) === 0 : kind === "row" ? { id: below(3), amount: q(1), on: false } : kind === "rows" ? [] : { is: "none" };
  const plain = (kind: Kind, names: Names, depth: number): any => {
    const place = () => pick(names.of[kind]);
    if (below(4) === 0) return constant(kind);
    if (below(3) === 0) return place();
    switch (kind) {
      case "int": return below(3) === 0
        ? c.fold(Row, c.int(), pick(names.of.rows), pick(names.of.int), (sum: any, row: any) => value("int", named(named(names, "int", sum), "row", row), depth + 1))
        : c.arithmetic(pick(["add", "subtract"]), place(), pick(names.of.int));
      case "rational": return c.arithmetic("add", place(), pick(names.of.row).amount);
      case "boolean": return place();
      case "row": return { id: pick(names.of.int), amount: pick(names.of.rational), on: pick(names.of.boolean) };
      case "rows": return below(2) === 0 ? c.append(place(), pick(names.of.row)) : c.map(Row, Row, place(), (row: any) => value("row", named(names, "row", row), depth + 1));
      default: return { is: "some", n: pick(names.of.int), rows: pick(names.of.rows) };
    }
  };
  const value = (kind: Kind, names: Names, depth: number): any => {
    if (depth > 3) return plain(kind, names, depth);
    if (below(4) === 0) { const inner = pick(KINDS); return c.bind(schemaOf(inner), value(inner, names, depth + 1), (place: any) => value(kind, named(names, inner, place), depth + 1)); }
    return below(2) === 0 ? c.choose(condition(names), value(kind, names, depth + 1), value(kind, names, depth + 1)) : plain(kind, names, depth);
  };
  // A run of names under one condition, as the branch of an `if` comes out, then another.
  const inRow = (names: Names, left: number, under: readonly any[], answer: any[]): any => {
    if (left === 0) return { kept: answer.slice(-6), ends: value("int", names, 1) };
    const conditions = below(4) === 0 ? under.slice(0, -1) : below(4) === 0 && under.length < 3 ? [...under, condition(names)] : under;
    const kind = pick(KINDS), inside = conditions.reduceRight((made, one) => c.choose(one, made, constant(kind)), value(kind, names, 2));
    return c.bind(schemaOf(kind), inside, (place: any) => inRow(named(names, kind, place), left - 1, conditions, [...answer, place]));
  };
  return (state: any) => {
    const of: Names["of"] = { int: [state.a, state.b], rational: [state.r], boolean: [state.on], row: [state.rows.$at(0)], rows: [state.rows], doc: [state.doc] };
    const names: Names = { of, conditions: [state.on.$eq(true), state.a.$gt(1), state.a.$lt(state.b), state.doc.is.$eq("some")] };
    return inRow(names, 12, [pick(names.conditions)], []);
  };
}
const row = (id: number, on = false) => ({ id, amount: q(id, 2), on });
const states = [0, 1, 2, 3].flatMap(a => [true, false].map(on => ({
  a, b: 3 - a, on, r: q(a, 3), rows: [row(a, on), row(1, !on), row(2)].slice(0, 1 + a % 3), doc: on ? { is: "some", n: a, rows: [row(1)] } : { is: "none" },
})));
const command = c.enum(["go"]);
const updateOf = (build: (state: any) => unknown) => c.machine("m", { state: State, command, initial: [states[0]], update: (state: any) => build(state) }).update;

describe("names worked out one after another", () => {
  // Each state is asked twice in turn, so what is kept of one is not read of the next.
  it.each(Array.from({ length: 8 }, (_, part) => part))("answer, stop and take as many steps as the general reading does (part %i)", part => {
    let answered = 0, stopped = 0, unread = 0;
    for (let seed = part * 50; seed < part * 50 + 50; seed++) {
      const update = updateOf(drawn(seed)), counted = { steps: 0 }, output = compiledOutputs({ state: State, command, update } as never, ["go"], counted);
      for (const state of [...states, ...states.toReversed()]) {
        const scope = { state, command: "go" };
        const general = (steps = 100_000) => { try { return interpret(update, scope, { steps }); } catch { return undefined; } };
        const before = counted.steps, answer = output(state as never, 0), took = counted.steps - before, expected = general();
        // One that writes a constant its schema refuses is left to the general reading as a whole.
        if (took === 0) { expect(answer).toBeUndefined(); unread++; continue; }
        expect(answer, `seed ${seed}`).toStrictEqual(expected);
        if (expected === undefined) { stopped++; continue; }
        answered++;
        expect([general(took) !== undefined, general(took - 1)], `steps of seed ${seed}`).toStrictEqual([true, undefined]);
      }
    }
    expect([answered > 400, stopped > 10, unread < 200]).toStrictEqual([true, true, true]);
  });
  // Parted by each condition in turn, two names that read one value on both sides of 16 choices would be written out 2^16 times.
  it("are read where a value stands on both sides of many choices", () => {
    const update = updateOf(state => {
      const both = (value: any) => Array.from({ length: 16 }, (_, at) => state.a.$gt(at)).reduce((inner, condition) => c.choose(condition, inner, inner), value);
      return c.bind(c.int(), both(c.arithmetic("add", state.a, 1)), (one: any) => c.bind(c.int(), both(c.arithmetic("add", one, 1)), (two: any) => ({ one, two })));
    });
    expect(compiledOutputs({ state: State, command, update } as never, ["go"])(states[2] as never, 0)).toStrictEqual({ one: 2, two: 3 });
  });
});

describe("a value a schema would answer as it is", () => {
  const Rich = c.object({ a: c.int(), n: c.int().optional(), e: c.enum(["x", "y"]), l: c.literal("k"), r: c.rational(), s: Doc, list: c.array(c.boolean()) });
  const rich = { a: 1, e: "x", l: "k", r: q(1, 2), s: { is: "none" }, list: [true] };
  const values: unknown[] = [0, -0, 1.5, 2 ** 53, NaN, 1n, "x", "k", "z", true, null, undefined, q(1), { numerator: 1n, denominator: 2n }, [], [1], [true], [undefined], [, true], {}, { is: "none" }, { is: "none", n: 1 }, { is: "other" }, { n: 1 },
    { is: "some", n: 1, rows: [] }, { is: "some", rows: [], n: 1 }, { is: "some", n: 1 }, { is: "some", n: 1, rows: [{ id: 0, amount: 1, on: true }] }, row(1), { ...row(1), extra: 1 }, [row(1)], Object.create({ is: "none" }), Object.assign(Object.create(null), row(1)),
    rich, { ...rich, n: 2 }, { ...rich, n: undefined }, { ...rich, n: "2" }, { ...rich, s: { is: "some", n: 1, rows: [row(2)] } }, { ...rich, s: {} }, { ...rich, list: [1] }, { ...rich, a: undefined }];
  const schemas: Record<string, any> = {
    integer: c.int(), boolean: c.boolean(), rational: c.rational(), enum: c.enum(["x", "y"]), literal: c.literal("k"), optional: c.int().optional(), list: c.array(c.boolean()), "list of optionals": c.array(c.boolean().optional()),
    row: Row, rows: c.array(Row), sum: Doc, "a sum whose case declares its discriminant": c.variants("is", { none: c.object({ is: c.literal("none") }) }), rich: Rich, string: c.string(), number: c.number(), bounded: Small, "a bounded list": Few, record: c.record(c.int()),
  };
  it.each(Object.keys(schemas))("is taken only where parsing it answers the same: %s", name => {
    for (const value of values) if (takes(schemas[name])(value)) {
      const parsed = schemas[name].parse(value);
      expect(parsed.success && deepEqual(parsed.value, value), `${name} of ${String(value)}`).toBe(true);
    }
  });
  it("is told for the values a search builds", () => {
    expect([takes(Rich)(rich), takes(Rich)({ ...rich, n: 2 }), takes(Doc)({ is: "some", n: 1, rows: [row(1)] }), takes(c.array(Row))([row(1), row(2)])]).toStrictEqual([true, true, true, true]);
  });
});
