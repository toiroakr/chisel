// Test vectors for the Lean model: rules built with the term API a user writes them with, evaluated with the real `holds` of
// src/rule.ts, and written with their answer as JSON for `lake exe conformance`. Run from the repository root:
//   npx tsx lean/conformance/generate.ts lean/conformance/vectors.json
import { interleavingVectors, mixedVectors } from "./interleavings.js";
import { writeFileSync } from "node:fs";
import { Model } from "@soasme/manyan";
import * as c from "../../src/index.js"; // registers what the rules read decimals with
import * as v from "../../src/verification.js";
import Decimal from "decimal.js";
import { holds, isDecimal, isTerm, rootTerm, termData } from "../../src/rule.js";
import { digitsOf, lowerDecimals } from "../../src/tla-decimal.js";
import type { Rule } from "../../src/rule.js";
import { interpret, nodeOf } from "../../src/model.js";
import { Rational, roundedAt, type Rounding } from "../../src/exact.js";
import { Compiler, interleavingsToTla, inductionToTla, toTla } from "../../src/tla.js";
import { domainOf, integralBounds } from "../../src/domain.js";
import { checks } from "../../src/world.js";
import { isEffectRecord, MachineFailure, MachineLimitError, runMachineOutcomes } from "../../src/machine.js";
import { orderSpecification } from "../../examples/order-machine.spec.js";

type Json = null | boolean | number | string | Json[] | { [key: string]: Json };
type Term = any; // a proxy: its keys are fields, and `$` keys are operators

// An object whose fields may all be left out stands for the empty value as `<<>>`, the empty function (`Compiler.value` with a schema as its target): TLC reads it
// as equal to the empty sequence, so the model writes it as the empty sequence. An object that declares no field at all stays `{{}}`.
const underOptional = (schema: any): any => { let inner = schema; while (inner?.kind === "optional") inner = inner.schema; return inner; };
const emptyFunction = (schema: any): boolean => {
  const inner = underOptional(schema);
  return inner?.kind === "record" || (inner?.kind === "object" && Object.keys(inner.shape).length > 0);
};
const childTarget = (schema: any, key: string, literal: Record<string, unknown>): any => {
  const inner = underOptional(schema);
  if (inner?.kind === "object") return inner.shape[key];
  if (inner?.kind === "record") return inner.value;
  if (inner?.kind === "variants") { const tag = literal[inner.discriminant]; return typeof tag === "string" ? inner.variants[tag]?.shape[key] : undefined; }
  return undefined;
};
const valAst = (value: unknown, target?: any): Json => {
  if (value === null) return null;
  if (typeof value === "boolean") return { t: "bool", v: value };
  if (typeof value === "bigint") return { t: "int", v: Number(value) };
  if (typeof value === "number") return { t: "int", v: value };
  if (typeof value === "string") return { t: "tag", v: value };
  if (Array.isArray(value)) { const inner = underOptional(target); return { t: "arr", v: value.map(item => valAst(item, inner?.kind === "array" ? inner.element : undefined)) }; }
  if (typeof value === "object") {
    const entries = Object.entries(value as object).filter(([, item]) => item !== undefined);
    if (entries.length === 0 && emptyFunction(target)) return { t: "arr", v: [] };
    return { t: "obj", v: entries.map(([key, item]) => [key, valAst(item, childTarget(target, key, value as Record<string, unknown>))]) };
  }
  throw new Error(`no value form for ${String(value)}`);
};

const posAst = (path: readonly string[]): Json => {
  const [root, ...rest] = path;
  return root === "state" || root === "command" ? { root, path: rest } : { root: "local", name: root!, path: rest };
};

const termAst = (operand: unknown): Json => {
  if (!isTerm(operand)) return { t: "lit", v: valAst(operand) };
  const data = termData(operand);
  if (data.kind === "linear") {
    return { t: "linear", parts: data.parts.map(part => {
      if (part.measure !== "value") throw new Error("a part measures its value");
      return { c: part.coefficient, pos: posAst(part.path) };
    }), k: data.constant };
  }
  if (data.measure === "length") return { t: "length", pos: posAst(data.path) };
  if (data.measure !== "value") throw new Error(`measure ${data.measure}`);
  return { t: "pos", ...(posAst(data.path) as object) };
};

const fold = (kind: "and" | "or", parts: Json[]): Json => parts.length === 1 ? parts[0]! : { t: kind, a: parts[0]!, b: fold(kind, parts.slice(1)) };

const ruleAst = (rule: Rule): Json => {
  switch (rule.kind) {
    case "compare": return { t: "cmp", op: rule.operator, l: termAst(rule.left), r: termAst(rule.right) };
    case "not": return { t: "not", r: ruleAst(rule.rule) };
    case "and": return fold("and", rule.rules.map(ruleAst));
    case "or": return fold("or", rule.rules.map(ruleAst));
    case "all": case "any": return { t: rule.kind, of: termAst(rule.of), name: rule.element, each: ruleAst(rule.each) };
    default: throw new Error(`no rule form for ${rule.kind}`);
  }
};

const states = [
  { flag: true, n: 3, tag: "a", nothing: null, inner: { x: 1, y: "b" }, list: [1, 2, 3], words: ["a", "b"], objs: [{ id: "p", v: 1 }, { id: "q", v: 2 }], empty: {}, none: [] },
  { flag: false, n: -2, tag: "b", nothing: null, inner: { y: "b", x: 1 }, list: [], words: ["b"], objs: [], empty: {}, none: [] },
  { flag: true, n: 0, tag: "ab", nothing: null, inner: { x: 2, y: "c" }, list: [5], words: [], objs: [{ id: "q", v: 0 }], empty: {}, none: [] },
  // the largest integer TLC reads, so that a partial sum of n + x - 2 leaves 32 bits though the total fits
  { flag: true, n: 2147483647, tag: "a", nothing: null, inner: { x: 1, y: "b" }, list: [1], words: [], objs: [], empty: {}, none: [] },
];
const commands = [{ type: "go", by: 2 }, { type: "stop", by: 0 }];

const state = rootTerm<any>("state") as Term;
const command = rootTerm<any>("command") as Term;
const operandsOf = (): unknown[] => [
  state.flag, state.n, state.tag, state.nothing, state.inner, state.inner.x, state.inner.y, state.list, state.words, state.objs, state.empty, state.none,
  state.missing, state.inner.missing, command.by, command.type,
  state.list.$length(), state.words.$length(), state.objs.$length(), state.none.$length(),
  state.n.$plus(1), state.n.$minus(command.by), state.n.$plus(state.inner.x), state.n.$plus(state.inner.x).$minus(2),
  true, false, 0, 1, -2, 3, "a", "b", "ab", "go", null, [], [1, 2, 3], ["b"], {}, { x: 1, y: "b" }, { y: "b", x: 1 }, { x: 1 },
];
const operators = ["$eq", "$ne", "$lt", "$lte", "$gt", "$gte"] as const;

const rules: Rule[] = [];
let refusedByApi = 0;
const operands = operandsOf();
for (const left of operands) {
  if (!isTerm(left)) continue;
  for (const right of operands) for (const operator of operators) {
    try { rules.push((left as Term)[operator](right) as Rule); } catch { refusedByApi++; }
  }
}
const compares = [...rules];
// connectives of two and three comparisons, taken at intervals so that the set stays small
for (let index = 0; index + 2 < compares.length; index += 61) {
  const a = compares[index]!, b = compares[index + 1]!, c = compares[index + 2]!;
  rules.push((a as any).$and(b), (a as any).$or(b), (a as any).$not(), (a as any).$and(b).$or(c), (a as any).$not().$and((b as any).$not()));
}
// a field that is absent on the right of a connective, which TLC and tla-ts do not read once the left side settles the answer
for (const side of [state.flag.$eq(true), state.flag.$eq(false)]) {
  rules.push((side as any).$or(state.missing.$eq(1)), (side as any).$and(state.missing.$eq(1)),
    (side as any).$or(state.inner.missing.$eq("a")), (side as any).$and(state.inner.missing.$eq("a")));
}
// quantifiers over the arrays of the state, whose elements are named for the body
for (const list of [state.list, state.words, state.objs, state.none, state.missing]) {
  rules.push(list.$all((element: Term) => element.$eq(1)), list.$any((element: Term) => element.$eq(1)),
    list.$all((element: Term) => element.$gt(0)), list.$any((element: Term) => element.$lte(command.by)),
    list.$all((element: Term) => element.$eq("b")), list.$any((element: Term) => element.$ne("a")));
}
rules.push(state.objs.$all((element: Term) => element.id.$ne("z")), state.objs.$any((element: Term) => element.id.$eq("q")),
  state.objs.$all((element: Term) => element.v.$gte(state.n)), state.objs.$any((element: Term) => element.v.$lt(command.by)),
  state.list.$all((element: Term) => state.list.$any((other: Term) => other.$gte(element))));

// What the translator is given of the machine: the schemas of the state and of the command it reads fields of.
const nSchema = c.int(), elementSchema = c.int(), listSchema = c.array(elementSchema);
const stateSchema = c.object({
  flag: c.boolean(), n: nSchema, tag: c.string(), nothing: c.literal(null), inner: c.object({ x: c.int(), y: c.string() }),
  list: listSchema, words: c.array(c.string()), objs: c.array(c.object({ id: c.string(), v: c.int() })), empty: c.object({}), none: c.array(c.int()),
});
const commandSchema = c.object({ type: c.string(), by: c.int() });
const compiler = new Compiler(stateSchema as never, commandSchema as never);
const names = new Map([["state", "S"], ["command", "C"]]);

// Forms the sampled rules above do not reach: a connective of three or more rules (one flat `(a /\\ b /\\ c)` in the text), a rule of one,
// linear terms with a coefficient other than 1, a negative one and a constant alone, a string to escape, a field that is not an identifier,
// and quantifiers inside quantifiers (the counter of the names they bind).
const odd = state as any;
const extraRules: Rule[] = [
  odd.n.$gt(0).$and(odd.n.$lt(9)).$and(command.by.$gte(1)) as Rule, odd.n.$gt(0).$or(odd.n.$lt(9)).$or(command.by.$gte(1)) as Rule,
  odd.n.$gt(0).$and(odd.n.$lt(9).$or(command.by.$eq(1))).$and(odd.flag.$eq(true)) as Rule,
  odd.n.$gt(0).$and(odd.n.$lt(9)).$not() as Rule,
  odd.n.$plus(1).$gt(odd.inner.x) as Rule, odd.n.$minus(command.by).$lte(-3) as Rule, odd.n.$plus(odd.inner.x).$minus(2).$ne(0) as Rule,
  odd.tag.$eq("a\"b\\c\n\t") as Rule, odd["a b"].$eq(1) as Rule, odd.inner["x-y"].$ne("q") as Rule,
  odd.list.$all((outer: Term) => odd.list.$any((inner: Term) => inner.$gte(outer))).$and(odd.flag.$eq(true)) as Rule,
  odd.objs.$any((o: Term) => (o as any).v.$gt(0).$and((o as any).id.$ne("z"))) as Rule,
  // literals: a record with a field that is no identifier is written as a CASE whose name `fieldN` is taken from the same counter, before the
  // values of its fields, so the nested ones and the names a quantifier binds before them tell the order
  odd.inner.$eq({ "x-y": 1, z: "b" }) as Rule, odd.inner.$ne({ "p q": [1, { "r s": null }] }) as Rule, odd.inner.$eq({ x: 1, y: "b" }) as Rule,
  odd.words.$eq(["a\tb", "c\"d"]) as Rule, odd.list.$ne([[1], []]) as Rule, odd.empty.$eq({}) as Rule, odd.none.$eq([]) as Rule,
  odd.nothing.$eq(null) as Rule, odd.flag.$ne(false) as Rule, odd.tag.$eq("") as Rule, odd.inner.$eq({ "q\"": -2, "\\": true }) as Rule,
  odd.objs.$all((o: Term) => (o as any).id.$ne("z")).$and(odd.inner.$eq({ "p q": [{ "r s": 1 }] })) as Rule,
  odd.flag.$eq(true).$and(odd.inner.$eq({ "a b": 1 })).$and(odd.inner.$ne({ "c d": { "e f": 2, g: [] } })) as Rule,
];
const literalExprs: unknown[] = [
  c.choose(odd.flag.$eq(true), { "a b": 1 } as never, [] as never), c.choose(odd.n.$gt(0), { "x y": { "z w": null }, ok: [1, "a"] } as never, {} as never),
  c.choose(odd.flag.$eq(true), [{ "a b": 1 }, { c: 2 }] as never, [{ "d e": 3 }] as never),
];

// Reuse a Manyan model to evaluate independent Boolean formulas. An evaluation
// error does not invalidate the rest of the model; loading errors are bisected.
const tlaErrors: string[] = [];
type OracleRow = { formula: string; accept(value: boolean | null): void };
const oracleRows: OracleRow[] = [];
const tlaValue = (formula: string, stateText: string, commandText: string, table: string[], accept: OracleRow["accept"]) => {
  const rank = table.length === 0 ? "" : ` Rank == <<${table.map(item => JSON.stringify(item)).join(", ")}>>`;
  oracleRows.push({ formula: `(LET S == ${stateText} C == ${commandText}${rank} IN ${formula})`, accept });
};
async function evaluateRows(rows: readonly OracleRow[]): Promise<void> {
  const source = ["---- MODULE V ----", "EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", "VARIABLE ok",
    ...rows.map((row, index) => `F${index} == ${row.formula}`),
    "Init == ok = TRUE", "Next == ok' = ok", "===="].join("\n");
  let model: Model | undefined;
  try {
    // Only Boolean values cross the JS boundary here, never wide integers.
    model = await Model.load(["-strict", "V.tla"], { files: { "V.tla": source, "V.cfg": "CONSTANT Null = Null INIT Init NEXT Next CHECK_DEADLOCK FALSE" } });
    const [state] = await model.initial();
    if (state === undefined) throw new Error("Manyan did not initialize the oracle");
    for (const [index, row] of rows.entries()) {
      try {
        const value = await model.eval(state, `F${index}`);
        if (typeof value !== "boolean") throw new Error("Manyan returned a non-Boolean value");
        row.accept(value);
      } catch (error) {
        tlaErrors.push(String(error));
        row.accept(null);
      }
    }
    return;
  } catch (error) {
    if (rows.length === 1) {
      tlaErrors.push(String(error));
      rows[0]!.accept(null);
      return;
    }
  } finally { model?.close(); }
  // Isolate a formula that prevents the complete module from loading.
  const mid = Math.floor(rows.length / 2);
  await evaluateRows(rows.slice(0, mid));
  await evaluateRows(rows.slice(mid));
}

// The strings a vector holds, in code point order: what an ordering of text reads its place in.
const tagsOf = (json: Json, found: Set<string>): void => {
  if (Array.isArray(json)) json.forEach(item => tagsOf(item, found));
  else if (json !== null && typeof json === "object") {
    if (json.t === "tag" && typeof json.v === "string") found.add(json.v);
    Object.values(json).forEach(item => tagsOf(item, found));
  }
};
const codePoints = (text: string): number[] => [...text].map(char => char.codePointAt(0)!);
const byCodePoint = (a: string, b: string): number => {
  const x = codePoints(a), y = codePoints(b);
  for (let index = 0; index < Math.min(x.length, y.length); index++) if (x[index] !== y[index]) return x[index]! - y[index]!;
  return x.length - y.length;
};

const vectors: Json[] = [];
let skipped = 0, refused = 0, undefinedInTla = 0;
for (const rule of rules) {
  let ast: Json;
  try { ast = ruleAst(rule); } catch { skipped++; continue; }
  let formula: string | undefined;
  try { formula = compiler.rule(rule, names, "S"); } catch { formula = undefined; refused++; }
  for (const s of states) for (const cm of commands) {
    const found = new Set<string>();
    tagsOf(ast, found); tagsOf(valAst(s), found); tagsOf(valAst(cm), found);
    const table = [...found].sort(byCodePoint);
    const vector: { [key: string]: Json } = { rule: ast, state: valAst(s), command: valAst(cm), table, expected: holds(rule, { state: s, command: cm }) };
    if (formula !== undefined) {
      tlaValue(formula, compiler.value(s, new Map()), compiler.value(cm, new Map()), table, value => {
        vector.tla = value;
        if (value === null) undefinedInTla++;
      });
    }
    vectors.push(vector);
  }
}

// Model expressions: choose, bind, map and the arithmetic of whole numbers, built with the API a user writes them with and run with the
// real `interpret`. A run that throws (an element or a bound value its schema refuses, an overflow past the safe integers) is a vector with
// no value, which the model of chisel must not give either.
const arithSymbol: Record<string, string> = { add: "add", subtract: "sub", multiply: "mul" };
// A plain object whose values are (or hold) terms or nodes is a record of expressions, which `interpret` reads value by value; one that holds none is a value.
const holdsExpression = (value: unknown): boolean =>
  isTerm(value) || nodeOf(value) !== undefined ||
  (Array.isArray(value) ? value.some(holdsExpression)
    : value !== null && typeof value === "object" && Object.getPrototypeOf(value) === Object.prototype && Object.values(value).some(holdsExpression));
const exprAst = (value: unknown, rule: (rule: Rule) => Json = ruleAst): Json => {
  if (!isTerm(value) && nodeOf(value) === undefined && holdsExpression(value)) {
    if (Array.isArray(value)) throw new Error("no expression form for an array of expressions");
    return { t: "rec", effect: false, fields: Object.entries(value as object).map(([key, child]) => [key, exprAst(child, rule)]) };
  }
  if (isTerm(value) || nodeOf(value) === undefined) return { t: "term", term: termAst(value) };
  const node = nodeOf(value)!;
  switch (node.kind) {
    case "choose": return { t: "choose", c: rule(node.condition), yes: exprAst(node.yes, rule), no: exprAst(node.no, rule) };
    case "bind": return { t: "bind", name: node.name, value: termAst(node.value), body: exprAst(node.body, rule) };
    case "map": return { t: "map", of: termAst(node.values), name: node.name, body: exprAst(node.body, rule) };
    case "fold": return { t: "fold", of: termAst(node.values), init: exprAst(node.initial, rule), acc: node.accumulator, name: node.name, body: exprAst(node.body, rule) };
    case "operation": {
      const op = arithSymbol[node.operator];
      if (op === undefined) throw new Error(`no expression form for ${node.operator}`);
      return { t: "arith", op, l: exprAst(node.left, rule), r: exprAst(node.right, rule) };
    }
    default: throw new Error(`no expression form for ${node.kind}`);
  }
};
const holdsNegativeZero = (value: unknown): boolean =>
  Object.is(value, -0) || (Array.isArray(value) && value.some(holdsNegativeZero)) ||
  (value !== null && typeof value === "object" && Object.values(value).some(holdsNegativeZero));
// A field of a record that reads a name the state does not hold stays in the object `interpret` returns, as `{ a: undefined }`; the model has no value
// for a read of an absent name, so the whole record has none there and no claim is made: the generator leaves such a run out of the vectors.
const holdsUndefined = (value: unknown): boolean =>
  value === undefined || (Array.isArray(value) && value.some(holdsUndefined)) ||
  (value !== null && typeof value === "object" && Object.values(value).some(holdsUndefined));
const exprs: unknown[] = [];
const ints = [state.n, command.by, state.inner.x, 0, 1, -2, 7, 2147483647];
for (const left of ints) for (const right of ints) for (const operator of ["add", "subtract", "multiply"] as const) exprs.push(c.arithmetic(operator, left as never, right as never));
exprs.push(c.arithmetic("add", c.arithmetic("multiply", state.n as never, 3 as never), c.arithmetic("subtract", command.by as never, 1 as never)));
// 2^26 * 2^27 is 2^53, the first integer past the safe ones
exprs.push(c.arithmetic("multiply", 67108864 as never, 134217728 as never), c.arithmetic("multiply", 67108864 as never, 134217727 as never));
for (const condition of [state.flag.$eq(true), state.n.$gt(0), state.n.$lt(command.by), state.tag.$eq("a").$or(state.n.$gte(3)), state.list.$length().$gte(2), state.missing.$eq(1)]) {
  exprs.push(c.choose(condition as Rule, state.n as never, command.by as never), c.choose(condition as Rule, c.arithmetic("add", state.n as never, 1 as never), c.arithmetic("multiply", state.n as never, -1 as never)),
    c.choose(condition as Rule, c.choose(state.flag.$eq(true), 1 as never, 2 as never), 3 as never), c.choose(condition as Rule, state.list as never, state.none as never));
}
exprs.push(c.bind(nSchema, state.n as never, (v: Term) => c.arithmetic("add", v, v)), c.bind(nSchema, state.n as never, (v: Term) => c.choose(v.$gt(0), v, c.arithmetic("multiply", v, -1 as never))),
  c.bind(nSchema, state.inner.x as never, (v: Term) => c.arithmetic("multiply", v, state.n as never)),
  c.bind(nSchema, state.n as never, (v: Term) => c.bind(nSchema, command.by as never, (w: Term) => c.arithmetic("subtract", v, w))),
  c.bind(nSchema, state.n as never, (v: Term) => c.bind(nSchema, v as never, (w: Term) => c.arithmetic("add", v, w))));
exprs.push(c.map(elementSchema, elementSchema, state.list as never, (x: Term) => c.arithmetic("add", x, 1 as never)),
  c.map(elementSchema, elementSchema, state.list as never, (x: Term) => c.arithmetic("multiply", x, state.n as never)),
  c.map(elementSchema, elementSchema, state.list as never, (x: Term) => c.choose(x.$gt(1), x, c.arithmetic("multiply", x, -1 as never))),
  c.map(elementSchema, elementSchema, state.none as never, (x: Term) => c.arithmetic("add", x, 1 as never)),
  c.map(elementSchema, elementSchema, state.list as never, (x: Term) => c.arithmetic("subtract", x, command.by as never)),
  // the translator writes a map only whose body takes the element or a constant, so these reach tla-ts and the ones above stay with the model
  c.map(elementSchema, elementSchema, state.list as never, (x: Term) => x as never),
  c.map(elementSchema, elementSchema, state.list as never, (x: Term) => c.choose(x.$gt(1), x, 0 as never)),
  c.map(elementSchema, elementSchema, state.none as never, (x: Term) => c.choose(x.$gt(1), x, 0 as never)));
// A fold: an integer or a boolean accumulator started from a literal, a field or an expression, with a step that adds, multiplies, chooses, or reads the
// names around it; one over an empty list gives its seed; an accumulator past TLC's integers is a run with a value the formula cannot be compared on.
const noneOfList = state.none as never;
exprs.push(c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)),
  c.fold(elementSchema, nSchema, state.list as never, state.n as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)),
  c.fold(elementSchema, nSchema, state.list as never, c.arithmetic("add", state.n as never, 1 as never) as never, (acc: Term, x: Term) => c.arithmetic("subtract", acc, x)),
  c.fold(elementSchema, nSchema, state.list as never, 1 as never, (acc: Term, x: Term) => c.arithmetic("multiply", acc, x)),
  c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", c.arithmetic("multiply", acc, 2 as never), x)),
  c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.choose(x.$gt(acc), x, acc)),
  c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.choose(state.flag.$eq(true), c.arithmetic("add", acc, x), c.arithmetic("subtract", acc, command.by as never))),
  c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, c.arithmetic("multiply", x, state.inner.x as never))),
  c.fold(elementSchema, nSchema, state.list as never, 2147483647 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)),
  c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("multiply", c.arithmetic("add", acc, x), 1073741824 as never)),
  c.fold(elementSchema, c.boolean(), state.list as never, false as never, (seen: Term, x: Term) => c.choose(x.$eq(0), true as never, seen)),
  c.fold(elementSchema, c.boolean(), state.list as never, state.flag as never, (seen: Term, x: Term) => c.choose(x.$gt(1), false as never, seen)),
  c.fold(elementSchema, nSchema, noneOfList, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)),
  c.bind(nSchema, state.n as never, (v: Term) => c.fold(elementSchema, nSchema, state.list as never, v as never, (acc: Term, x: Term) => c.arithmetic("add", acc, v))),
  c.choose(state.flag.$eq(true), c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)), command.by as never),
  { total: c.fold(elementSchema, nSchema, state.list as never, 0 as never, (acc: Term, x: Term) => c.arithmetic("add", acc, x)), n: state.n });
// Objects whose values are expressions: terms, literals, arithmetic, a choice, a bind, a map, objects inside objects, a name that is no identifier, a field
// that is left out, and a choice between two objects.
const part = state as any, by = command as any;
exprs.push(
  { a: part.n, b: by.by }, { a: part.n, b: 1 }, { b: by.by, a: part.n }, { a: part.n, b: { c: part.inner.x, d: c.arithmetic("add", part.n, by.by) } },
  { a: {}, b: part.n }, { a: part.inner, b: part.list }, { n: part.n, n2: part.n }, { "x y": part.n, ok: part.flag }, { a: part.missing }, { a: part.n, b: part.missing },
  { a: part.n.$plus(1), b: part.n.$minus(by.by) }, { a: c.arithmetic("add", 2147483647, 1) }, { a: c.arithmetic("multiply", 67108864, 134217728) },
  { a: c.choose(part.n.$gt(0), part.n, by.by), b: c.choose(part.flag.$eq(true), { c: part.n }, { c: by.by }) },
  c.choose(part.flag.$eq(true), { a: part.n }, { a: by.by }), c.choose(part.n.$gt(0), { a: part.n, b: 1 }, { a: 0, b: by.by }), c.choose(part.flag.$eq(true), { a: part.n }, { b: part.n }),
  c.choose(part.n.$gt(0), { a: part.n }, part.inner as never),
  { a: c.bind(nSchema, part.n as never, (v: Term) => c.arithmetic("add", v, v)), b: c.bind(nSchema, part.n as never, (v: Term) => ({ w: v, z: by.by })) },
  c.bind(nSchema, part.n as never, (v: Term) => ({ w: v, z: c.arithmetic("multiply", v, v) })),
  { a: c.map(elementSchema, elementSchema, part.list as never, (x: Term) => c.arithmetic("add", x, 1 as never)) },
  c.map(elementSchema, c.object({ w: c.int() }), part.list as never, (x: Term) => ({ w: x })),
  { outer: { inner: { deep: part.n, flat: by.by }, other: part.flag }, last: 2 },
);
const exprVectors: Json[] = [];
let exprRefusedByTla = 0, exprUndefined = 0, exprPastTlc = 0, exprNegativeZero = 0, exprAbsent = 0;
for (const template of exprs) {
  let ast: Json;
  try { ast = exprAst(template); } catch { skipped++; continue; }
  let formula: string | undefined;
  try { formula = compiler.value(template, names, false); } catch { exprRefusedByTla++; }
  for (const s of states) for (const cm of commands) {
    let expected: unknown, failed = false;
    try { expected = interpret(template, { state: s, command: cm }); } catch { failed = true; }
    // The model's integers are whole numbers with no sign of zero, so an answer holding -0 (which chisel tells from 0) cannot be a vector.
    if (!failed && holdsNegativeZero(expected)) { exprNegativeZero++; continue; }
    if (!failed && holdsUndefined(expected)) { exprAbsent++; continue; }
    const vector: { [key: string]: Json } = { expr: ast, state: valAst(s), command: valAst(cm), failed };
    if (!failed) vector.expected = valAst(expected);
    // An answer past TLC's integers cannot be written as a TLA+ value, so the translated expression is not compared there.
    let expectedText: string | undefined;
    try { expectedText = failed ? undefined : compiler.value(expected, new Map()); } catch (error) {
      if (!/cannot represent the integer/.test(String(error))) throw error;
      exprPastTlc++;
    }
    if (formula !== undefined && expectedText !== undefined) {
      tlaValue(`(${formula}) = ${expectedText}`, compiler.value(s, new Map()), compiler.value(cm, new Map()), [], value => {
        vector.tla = value;
        if (value === null) exprUndefined++;
      });
    }
    exprVectors.push(vector);
  }
}
vectors.push(...exprVectors);
for (let start = 0; start < oracleRows.length; start += 512) {
  await evaluateRows(oracleRows.slice(start, start + 512));
  if (start % 4096 === 0) console.log(`Manyan oracle: ${Math.min(start + 512, oracleRows.length)}/${oracleRows.length}`);
}
console.log(`Manyan evaluated ${oracleRows.length} conformance rows (${tlaErrors.length} undefined)`);
if (tlaErrors.length === oracleRows.length) throw new Error("Manyan oracle evaluated no conformance rows");

// The text the real translator writes for each rule and expression, with the tree it was written from, for `lake exe validate`: that program
// writes the text from the tree itself and compares the two. A new Compiler per pair, so that the counter of the names it binds starts at 0.
// How the translator reads an operand (`comparable` and `unitsOf` of src/tla.ts), written again here from the schemas, so that a form it picks that this does not
// shows as a pair whose text differs. `schemaOf` finds the schema of a path in the machine and in the names a quantifier binds; `term` and `pos` write a term and
// a position as the Lean decoders read them.
type Schema = { kind: string; shape?: Record<string, Schema>; element?: Schema; schema?: Schema; scale?: number };
const schemaAt = (root: Schema | undefined, path: readonly string[]): Schema | undefined =>
  path.reduce<Schema | undefined>((schema, key) => {
    let inner = schema;
    while (inner?.kind === "optional") inner = inner.schema;
    return inner?.kind === "object" ? inner.shape?.[key] : undefined;
  }, root);
// `schemaOf` finds a schema in the machine and in the names a quantifier binds; `visible` only in the machine, since the translator does not know what a quantifier's element holds
// (it reads such an order as one of integers, and a decimal there as no decimal), though the Lean side is told that the element is an integer where it is (`ints`).
type Resolve = { schemaOf: (path: readonly string[]) => Schema | undefined; visible: (path: readonly string[]) => Schema | undefined; term: (operand: unknown) => Json; pos: (path: readonly string[]) => Json };
const kindOf = (operand: unknown, r: Resolve): string | undefined => {
  if (operand === null) return "null";
  if (isTerm(operand)) {
    const data = termData(operand);
    if (data.kind !== "position") return undefined;
    if (data.measure === "length") return "integer";
    const schema = r.visible(data.path);
    return schema === undefined ? undefined : schema.kind === "int64" ? "integer" : schema.kind;
  }
  return typeof operand === "number" || typeof operand === "bigint" ? "integer" : typeof operand === "string" ? "string" : typeof operand === "boolean" ? "boolean" : undefined;
};
const integerAt = (operand: unknown, r: Resolve): boolean => {
  if (!isTerm(operand)) return typeof operand === "number" || typeof operand === "bigint";
  const data = termData(operand);
  if (data.kind === "linear" || data.measure === "length") return true;
  const found = r.schemaOf(data.path);
  return found?.kind === "integer" || found?.kind === "int64";
};
type Units = { scale: number; decimal: boolean; json: Json };
const unitsOfOperand = (operand: unknown, r: Resolve): Units | undefined => {
  const constant = digitsOf(operand);
  if (constant !== undefined && !isTerm(operand)) return { scale: constant.places, decimal: isDecimal(operand) || constant.places > 0, json: { t: "const", places: constant.places, units: Number(constant.units) } };
  if (!isTerm(operand)) return undefined;
  const data = termData(operand);
  const scaleOf = (path: readonly string[], measure: string): { scale: number; decimal: boolean } | undefined => {
    if (measure === "length") return { scale: 0, decimal: false };
    const schema = r.visible(path);
    if (schema?.kind === "integer" || schema?.kind === "int64") return { scale: 0, decimal: false };
    return schema?.kind === "decimal" && schema.scale !== undefined ? { scale: schema.scale, decimal: true } : undefined;
  };
  if (data.kind === "position") {
    const found = scaleOf(data.path, data.measure);
    return found === undefined ? undefined : { ...found, json: { t: "term", term: r.term(operand), scale: found.scale } };
  }
  const offset = digitsOf(data.constant);
  const parts = data.parts.map(part => ({ part, found: scaleOf(part.path, part.measure) }));
  if (offset === undefined || parts.some(item => item.found === undefined)) return undefined;
  return {
    scale: Math.max(offset.places, ...parts.map(item => item.found!.scale)),
    decimal: isDecimal(data.constant) || offset.places > 0 || parts.some(item => item.found!.decimal),
    json: { t: "linear", places: offset.places, units: Number(offset.units), parts: parts.map(({ part, found }) => ({
      c: part.coefficient, scale: found!.scale, term: part.measure === "length" ? { t: "length", pos: r.pos(part.path) } : { t: "pos", ...(r.pos(part.path) as object) },
    })) },
  };
};
// A comparison as one of the forms the translator writes: in units where a decimal is in it, through `Rank` for text, as equality for booleans, or on integers.
const compareAst = (rule: Extract<Rule, { kind: "compare" }>, r: Resolve): Json => {
  const left = unitsOfOperand(rule.left, r), right = unitsOfOperand(rule.right, r);
  if (left !== undefined && right !== undefined && (left.decimal || right.decimal)) return { t: "dec", op: rule.operator, l: left.json, r: right.json };
  if (rule.operator !== "==" && rule.operator !== "!=") {
    const kinds = [kindOf(rule.left, r), kindOf(rule.right, r)].filter(kind => kind !== undefined).map(kind => kind === "string" || kind === "enum" ? "text" : kind);
    if (kinds[0] === "text") return { t: "rank", op: rule.operator, l: r.term(rule.left), r: r.term(rule.right) };
    if (kinds[0] === "boolean") return { t: "order", op: rule.operator, l: r.term(rule.left), r: r.term(rule.right) };
  }
  return { t: "cmp", op: rule.operator, l: r.term(rule.left), r: r.term(rule.right), ints: integerAt(rule.left, r) && integerAt(rule.right, r) };
};
const elementOf = (of: unknown, r: Resolve): Schema | undefined => {
  if (!isTerm(of)) return undefined;
  const data = termData(of);
  if (data.kind !== "position") return undefined;
  let found = r.schemaOf(data.path);
  while (found?.kind === "optional") found = found.schema;
  return found?.kind === "array" ? found.element : undefined;
};
const relationAst = (rule: Extract<Rule, { kind: "relation" }>, r: Resolve): Json => {
  if (rule.relation !== "hasKey" && rule.relation !== "includes") throw new Error(`no rule form for ${rule.relation}`);
  return { t: rule.relation, subject: r.term(rule.subject), other: r.term(rule.other) };
};
// The roots of a machine written as rules read it, and the schema each name a quantifier binds holds.
type Roots = { state: Schema; command: Schema };
const resolveIn = (roots: Roots, scope: Map<string, Schema>): Resolve => {
  const schemaOf = (path: readonly string[]): Schema | undefined => {
    const [head, ...rest] = path;
    const root = head === "state" ? roots.state : head === "command" ? roots.command : head === undefined ? undefined : scope.get(head);
    return schemaAt(root, rest);
  };
  return { schemaOf, visible: path => (path[0] !== undefined && scope.has(path[0]) ? undefined : schemaOf(path)), term: termAst, pos: posAst };
};
const ruleAstN = (rule: Rule, roots: Roots = { state: stateSchema as Schema, command: commandSchema as Schema }, scope: Map<string, Schema> = new Map()): Json => {
  const r = resolveIn(roots, scope);
  switch (rule.kind) {
    case "compare": return compareAst(rule, r);
    case "relation": return relationAst(rule, r);
    case "not": return { t: "not", r: ruleAstN(rule.rule, roots, scope) };
    case "and": case "or": return { t: rule.kind, rs: rule.rules.map(child => ruleAstN(child, roots, scope)) };
    case "all": case "any": {
      const element = elementOf(rule.of, r);
      return { t: rule.kind, of: termAst(rule.of), name: rule.element, each: ruleAstN(rule.each, roots, element === undefined ? scope : new Map([...scope, [rule.element, element]])) };
    }
    default: throw new Error(`no rule form for ${rule.kind}`);
  }
};
const pairs: Json[] = [];
const fresh = () => new Compiler(stateSchema as never, commandSchema as never);
const nameOf = { state: "S", command: "C" };
const pairRules: Rule[] = [...rules, ...extraRules];
for (const rule of pairRules) {
  let ast: Json, text: string;
  try { ast = ruleAstN(rule); text = fresh().rule(rule, names, "S"); } catch { continue; }
  pairs.push({ kind: "rule", names: nameOf, next: 0, ast, text });
}
for (const template of [...exprs, ...literalExprs]) {
  let ast: Json, text: string;
  try { ast = exprAst(template, rule => ruleAstN(rule)); text = fresh().value(template, names, false); } catch { continue; }
  pairs.push({ kind: "expr", names: nameOf, next: 0, ast, text });
}
// A comparison with a decimal in it is written in units of the finest scale, so its rules are read against a machine that holds decimals of several scales (a machine
// that holds one makes the translator refuse a field whose scale it cannot tell, so they are not read together with the rules above).
const moneyState = c.object({
  price: c.decimal(2), cost: c.decimal(2), rate: c.decimal(4), qty: c.int(), name: c.string(), prices: c.array(c.decimal(2)), tags: c.array(c.string()), flag: c.boolean(),
  inner: c.object({ x: c.int(), y: c.string() }),
});
const moneyCommand = c.object({ type: c.string(), tip: c.decimal(1), by: c.int() });
const money = state as any, tip = command as any;
const decimalRules: Rule[] = [
  money.price.$lt(money.cost), money.price.$eq(money.cost), money.price.$ne(money.cost), money.price.$gte(money.rate), money.rate.$lte(money.price),
  money.price.$gt(new Decimal("1.5")), money.price.$lte(2), money.price.$lt(0.25), money.price.$eq(new Decimal("0.30")), money.rate.$gt(0.0001), money.price.$ne(-1),
  money.qty.$lt(money.price), money.price.$gte(money.qty), money.qty.$eq(3), tip.tip.$gt(money.price), money.price.$lt(tip.tip), tip.by.$lt(tip.tip),
  money.price.$plus(money.cost).$lt(money.rate), money.price.$minus(tip.tip).$gte(-1), money.price.$plus(1).$eq(money.cost), money.price.$plus(money.qty).$gt(money.rate),
  money.qty.$plus(2).$lt(money.price), money.prices.$length().$lt(money.price), money.price.$gt(money.prices.$length()),
  money.prices.$all((p: Term) => p.$gt(0)), money.prices.$any((p: Term) => p.$lt(money.price)), money.prices.$all((p: Term) => p.$gte(new Decimal("0.5"))),
  money.prices.$all((p: Term) => money.prices.$any((q: Term) => q.$gte(p))),
  money.price.$lt(money.cost).$and(money.qty.$gt(0)), money.price.$lt(money.cost).$or(money.flag.$eq(true)), money.price.$gt(0).$not(),
  // text, boolean and relations in the same machine
  money.name.$lt("b"), money.name.$gte(money.inner.y), money.name.$gt("b").$and(money.price.$gt(0)), money.flag.$lt(true), money.flag.$gte(money.flag),
  money.inner.$hasKey("x"), money.inner.$hasKey(money.name), money.tags.$includes("a"), money.tags.$includes(money.name),
  money.tags.$includes("a").$and(money.inner.$hasKey("y")), money.inner.$hasKey("x").$not(),
  money.tags.$all((t: Term) => money.tags.$includes(t)), money.tags.$any((t: Term) => money.inner.$hasKey(t)),
];
const moneyRoots: Roots = { state: moneyState as Schema, command: moneyCommand as Schema };
const decimalRefusals: string[] = [];
for (const rule of decimalRules) {
  let ast: Json, text: string;
  try { ast = ruleAstN(rule, moneyRoots); text = new Compiler(moneyState as never, moneyCommand as never).rule(rule, names, "S"); } catch (error) { decimalRefusals.push(String(error).slice(0, 140)); continue; }
  pairs.push({ kind: "rule", names: nameOf, next: 0, ast, text });
}
console.log(`${decimalRules.length - decimalRefusals.length} of ${decimalRules.length} rules read against decimals written${decimalRefusals.length > 0 ? `; refused: ${decimalRefusals.join(" | ")}` : ""}`);
// The module `toTla` writes for a machine, with the pieces of the machine it is written from. The names a rule reads differ by where it stands in the module
// (`Step` reads `state` and `command` as `s` and `c`, an invariant reads fields of the state by their own names, a transition reads `before` and `after`,
// a precondition reads the state and the command), and the Lean side names two roots only, so each rule is written with the root its names stand for.
type Scope = {
  roots: Map<string, "state" | "command">; locals: Set<string>; self: "state" | "command";
  // what the machine knows of the names: the schema each root and each bound name stands for, and what a field read from the value itself reads
  schemas: Map<string, Schema | undefined>; selfSchema: Schema | undefined;
  // where the value a rule reads itself stands in the command (a schema's own invariants, in `CommandOK`)
  selfPrefix?: readonly string[];
  // the value a rule reads itself is the local of this name (an element of an array, in the schema of the state or the command)
  selfLocal?: string;
};
const schemaOfPosition = (path: readonly string[], scope: Scope): Schema | undefined => {
  const [head, ...rest] = path;
  if (head !== undefined && scope.schemas.has(head)) return schemaAt(scope.schemas.get(head), rest);
  return schemaAt(scope.selfSchema, path);
};
const resolveIn2 = (scope: Scope): Resolve => ({ schemaOf: path => schemaOfPosition(path, scope), visible: path => (path[0] !== undefined && scope.locals.has(path[0]) ? undefined : schemaOfPosition(path, scope)), term: operand => termM(operand, scope), pos: path => positionM(path, scope) });
const elementOfPosition = (of: unknown, scope: Scope): Schema | undefined => {
  if (!isTerm(of)) return undefined;
  const data = termData(of);
  if (data.kind !== "position") return undefined;
  let found = schemaOfPosition(data.path, scope);
  while (found?.kind === "optional") found = found.schema;
  return found?.kind === "array" ? found.element : undefined;
};
const bound = (scope: Scope, name: string, schema: Schema | undefined): Scope =>
  ({ ...scope, locals: new Set([...scope.locals, name]), schemas: new Map([...scope.schemas, [name, schema]]) });
const positionM = (path: readonly string[], scope: Scope): Json => {
  const [head, ...rest] = path;
  if (head !== undefined && scope.locals.has(head)) return { root: "local", name: head, path: rest };
  const root = head === undefined ? undefined : scope.roots.get(head);
  if (root === undefined && scope.selfLocal !== undefined) return { root: "local", name: scope.selfLocal, path: [...path] };
  return root !== undefined ? { root, path: rest } : { root: scope.self, path: [...(scope.selfPrefix ?? []), ...path] };
};
const termM = (operand: unknown, scope: Scope): Json => {
  if (!isTerm(operand)) return { t: "lit", v: valAst(operand) };
  const data = termData(operand);
  if (data.kind === "linear") {
    return { t: "linear", parts: data.parts.map(part => {
      if (part.measure !== "value") throw new Error("a part measures its value");
      return { c: part.coefficient, pos: positionM(part.path, scope) };
    }), k: data.constant };
  }
  if (data.measure === "length") return { t: "length", pos: positionM(data.path, scope) };
  if (data.measure !== "value") throw new Error(`measure ${data.measure}`);
  return { t: "pos", ...(positionM(data.path, scope) as object) };
};
const ruleM = (rule: Rule, scope: Scope): Json => {
  switch (rule.kind) {
    case "compare": return compareAst(rule, resolveIn2(scope));
    case "relation": return relationAst(rule, resolveIn2(scope));
    case "not": return { t: "not", r: ruleM(rule.rule, scope) };
    case "and": case "or": return { t: rule.kind, rs: rule.rules.map(child => ruleM(child, scope)) };
    case "all": case "any":
      return { t: rule.kind, of: termM(rule.of, scope), name: rule.element, each: ruleM(rule.each, bound(scope, rule.element, elementOfPosition(rule.of, scope))) };
    default: throw new Error(`no rule form for ${rule.kind}`);
  }
};
const stepM = (value: unknown, scope: Scope, target?: any, result = false): Json => {
  if (isTerm(value)) return { t: "term", term: termM(value, scope) };
  const node = nodeOf(value);
  if (node !== undefined) {
    switch (node.kind) {
      case "choose": return { t: "choose", c: ruleM(node.condition, scope), yes: stepM(node.yes, scope, target, result), no: stepM(node.no, scope, target, result) };
      case "bind": return { t: "bind", name: node.name, value: termM(node.value, scope), body: stepM(node.body, bound(scope, node.name, node.schema as Schema), target, result) };
      case "map": return { t: "map", of: termM(node.values, scope), name: node.name, body: stepM(node.body, bound(scope, node.name, node.element as Schema), (node as any).output) };
      case "fold": return { t: "fold", of: termM(node.values, scope), init: stepM(node.initial, scope, (node as any).output), acc: node.accumulator, name: node.name,
        body: stepM(node.body, bound(bound(scope, node.accumulator, (node as any).output as Schema), node.name, node.element as Schema), (node as any).output) };
      case "operation": {
        const op = arithSymbol[node.operator];
        if (op === undefined) throw new Error(`no expression form for ${node.operator}`);
        return { t: "arith", op, l: stepM(node.left, scope), r: stepM(node.right, scope) };
      }
      case "construct": return stepM(node.schema.parse(node.value).value, scope, node.schema);
      default: throw new Error(`no expression form for ${node.kind}`);
    }
  }
  const stateSchema = scope.schemas.get("state");
  if (Array.isArray(value)) return { t: "list", items: value.map(item => stepM(item, scope, underOptional(target)?.kind === "array" ? underOptional(target).element : undefined)) };
  if (value !== null && typeof value === "object" && Object.getPrototypeOf(value) === Object.prototype) {
    const effect = isEffectRecord(value);
    const entries = Object.entries(value);
    if (entries.length === 0 && !effect && !result && emptyFunction(target)) return { t: "list", items: [] };
    const targetOf = (key: string): any => effect || result ? (key === "state" || (effect && key === "failure") ? stateSchema : undefined) : childTarget(target, key, value as Record<string, unknown>);
    return { t: "rec", effect, fields: entries.map(([key, child]) => [key, stepM(child, scope, targetOf(key))]) };
  }
  return { t: "term", term: { t: "lit", v: valAst(value, target) } };
};
// `roots` are the names a rule reads, the root each stands for in the Lean tree and the schema it holds; `self` is the root, and the schema, of a field
// read from the value itself.
const scoped = (machine: any, roots: [string, "state" | "command", "state" | "command"][], self: "state" | "command", selfSchema: "state" | "command"): Scope => {
  const schema = { state: machine.state as Schema, command: machine.command as Schema };
  return { roots: new Map(roots.map(([name, root]) => [name, root])), locals: new Set(), self,
    schemas: new Map(roots.map(([name, , held]) => [name, schema[held]])), selfSchema: schema[selfSchema] };
};
const moduleSpecifications: [string, any][] = [
  ["order fulfillment", orderSpecification],
];
const Checkout = c.object({ reserved: c.boolean(), charged: c.boolean() });
type CheckoutState = c.Infer<typeof Checkout>;
const checkout = c.machine("checkout", {
  state: Checkout, command: c.enum(["checkout"] as const), initial: [{ reserved: false, charged: false }],
  update: state => ({
    effects: [
      c.effect<CheckoutState>("reserve", { reserved: true, charged: state.charged }, { failure: state }),
      c.effect<CheckoutState>("charge", { reserved: true, charged: true }, { failure: state }),
    ],
  }),
});
const unpaid = c.invariant<CheckoutState>("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
for (const crashes of [false, true]) moduleSpecifications.push([`checkout ${crashes}`, v.specifyMachine(checkout, { invariants: [unpaid], crashes })]);
const Pay = c.variants("type", { pay: c.object({}), cancel: c.object({}) });
type PayCommand = c.Infer<typeof Pay>;
const paying = c.machine("paying", {
  state: Checkout, command: Pay, initial: [{ reserved: false, charged: false }],
  update: (state, command) => c.matchValue<typeof Pay, any>(Pay, command, {
    pay: () => ({ effects: [c.effect<CheckoutState>("charge", { reserved: true, charged: true }, { failure: state })] }),
    cancel: () => ({ effects: [c.effect<CheckoutState>("release", { reserved: false, charged: false })] }),
  }),
});
moduleSpecifications.push(["paying", v.specifyMachine(paying, { requires: { pay: state => state.charged.$eq(false) } })]);
void (null as unknown as PayCommand);
const Counter = c.object({ n: c.int().min(0).max(3), tags: c.array(c.int().min(0).max(1)).max(2) });
type CounterState = c.Infer<typeof Counter>;
const counter = c.machine("counter", {
  state: Counter, command: c.enum(["up", "down"] as const), initial: [{ n: 0, tags: [] }],
  update: (state, command) => ({
    state: { n: c.choose<number>(command.$eq("up").$and(state.n.$lt(3)), state.n.$plus(1), c.choose<number>(command.$eq("down").$and(state.n.$gt(0)), state.n.$minus(1), state.n)), tags: state.tags },
  }),
});
moduleSpecifications.push(["counter", v.specifyMachine(counter, {
  reaches: [v.reach<CounterState>("a set bit", state => state.tags.$any(tag => tag.$eq(1))),
    v.reach<CounterState>("the top", state => state.n.$eq(3))],
  terminal: state => state.tags.$all(tag => tag.$lte(state.n)),
  invariants: [c.invariant<CounterState>("tags are bits", state => state.tags.$all(tag => tag.$lte(1)))],
  transitions: [c.transition<CounterState>("n moves by at most one", (before, after) => after.n.$lte(before.n.$plus(1)))],
})]);
// An order of text writes the table `Rank` of the strings of the module; a relation writes `\\in DOMAIN` and a `\\E` over the indices; a comparison with a decimal is written in units.
const Rated = c.object({ level: c.enum(["low", "mid", "high"] as const), flag: c.boolean() });
type RatedState = c.Infer<typeof Rated>;
const rated = c.machine("rated", {
  state: Rated, command: c.enum(["raise", "lower"] as const), initial: [{ level: "low", flag: false }],
  update: (state, command) => ({ state: { level: c.choose<string>(command.$eq("raise"), "high", "low"), flag: state.flag } }),
});
moduleSpecifications.push(["ranked", v.specifyMachine(rated, {
  invariants: [c.invariant<RatedState>("level is at most mid or flagged", state => state.level.$lte("mid").$or(state.flag.$eq(true)))],
  requires: {},
})]);
const Linked = c.object({ tags: c.array(c.enum(["a", "b"] as const)).max(2), obj: c.object({ x: c.int().min(0).max(1) }) });
type LinkedState = c.Infer<typeof Linked>;
const linked = c.machine("linked", {
  state: Linked, command: c.enum(["go"] as const), initial: [{ tags: [], obj: { x: 0 } }],
  update: state => ({ state: { tags: state.tags, obj: state.obj } }),
});
moduleSpecifications.push(["relations", v.specifyMachine(linked, {
  invariants: [c.invariant<LinkedState>("a tag or a key", state => (state.tags as any).$includes("a").$or((state.obj as any).$hasKey("x")))],
})]);
// a string only the relation writes, next to an order of text: the table `Rank` must hold it too
const Tagged = c.object({ level: c.enum(["low", "mid", "high"] as const), tags: c.array(c.enum(["a", "b"] as const)).max(1) });
type TaggedState = c.Infer<typeof Tagged>;
const tagged = c.machine("tagged", {
  state: Tagged, command: c.enum(["go"] as const), initial: [{ level: "low", tags: [] }],
  update: state => ({ state: { level: state.level, tags: state.tags } }),
});
moduleSpecifications.push(["ranked relation", v.specifyMachine(tagged, {
  invariants: [c.invariant<TaggedState>("a low level or a vip tag", state => state.level.$lte("mid").$or((state.tags as any).$includes("vip")))],
})]);
const Wallet = c.object({ balance: c.decimal(1).min(0).max(0.2), spent: c.decimal(2).min(0).max(0.02) });
type WalletState = c.Infer<typeof Wallet>;
const wallet = c.machine("wallet", {
  state: Wallet, command: c.enum(["spend"] as const), initial: [{ balance: new Decimal("0.2"), spent: new Decimal("0") }],
  update: state => ({ state: { balance: state.balance, spent: state.spent } }),
});
moduleSpecifications.push(["decimals", v.specifyMachine(wallet, {
  invariants: [c.invariant<WalletState>("spent is within the balance", state => state.spent.$lte(state.balance))],
})]);
// transitions paired by the key of the elements of an array (`Compiler.paired`): the same machine with an enum, an integer, a key that is no identifier and a path of two fields
const Line = c.object({ "line id": c.enum(["a", "b"] as const), qty: c.int().min(0).max(2), phase: c.enum(["open", "shipped"] as const) });
type LineValue = c.Infer<typeof Line>;
const Cart = c.object({ lines: c.array(Line).max(1), box: c.object({ items: c.array(c.object({ id: c.enum(["x"] as const), n: c.int().min(0).max(1) })).max(1) }) });
const cart = c.machine("cart", {
  state: Cart, command: c.enum(["keep"] as const),
  initial: [{ lines: [{ "line id": "a", qty: 1, phase: "open" }], box: { items: [{ id: "x", n: 0 }] } }],
  update: state => ({ state: { lines: state.lines, box: state.box } }),
});
moduleSpecifications.push(["paired lines", v.specifyMachine(cart, {
  transitions: [
    c.transition<LineValue>("a shipped line stays shipped", { each: "lines", by: "line id" }, (before, after) => before.phase.$ne("shipped").$or(after.phase.$eq("shipped"))),
    c.transition<LineValue>("a quantity never drops", { each: "lines", by: "line id" }, (before, after) => after.qty.$gte(before.qty)),
    c.transition<{ id: "x"; n: number }>("a count never drops", { each: "box.items", by: "id" }, (before, after) => after.n.$gte(before.n)),
  ],
})]);
// An update that writes a new nested record: its fields are terms, arithmetic and a choice, the record itself is one of two in a choice, and a record sits in a record.
const Stocked = c.object({ phase: c.enum(["open", "closed"] as const), stock: c.object({ onHand: c.int().min(0).max(2), reserved: c.int().min(0).max(2) }) });
type StockedState = c.Infer<typeof Stocked>;
const stocked = c.machine("stocked", {
  state: Stocked, command: c.object({ by: c.int().min(0).max(1) }), initial: [{ phase: "open", stock: { onHand: 2, reserved: 1 } }],
  update: (state, command) => ({
    state: {
      phase: c.choose<string>(command.by.$eq(1), "closed", "open"),
      stock: c.choose<any>(command.by.$eq(1), { onHand: command.by.$plus(1), reserved: command.by }, { reserved: c.choose<number>(state.stock.reserved.$gt(0), 0, state.stock.reserved), onHand: state.stock.onHand }),
    },
  }),
});
moduleSpecifications.push(["constructed record", v.specifyMachine(stocked, {
  invariants: [c.invariant<StockedState>("reserved within on hand", state => state.stock.reserved.$lte(state.stock.onHand))],
})]);
const Nested = c.object({ box: c.object({ inner: c.object({ n: c.int().min(0).max(2), "odd key": c.boolean() }), count: c.int().min(0).max(2) }) });
type NestedState = c.Infer<typeof Nested>;
const nesting = c.machine("nesting", {
  state: Nested, command: c.enum(["go"] as const), initial: [{ box: { inner: { n: 0, "odd key": false }, count: 0 } }],
  update: state => ({ state: { box: { count: state.box.count, inner: { "odd key": state.box.inner["odd key"], n: c.choose<number>(state.box.inner.n.$lt(2), state.box.inner.n.$plus(1), 0) } } } }),
});
moduleSpecifications.push(["constructed nested records", v.specifyMachine(nesting, {
  invariants: [c.invariant<NestedState>("the count is at most two", state => state.box.count.$lte(2))],
})]);
// A state whose fields may all be left out has the empty object as a value, written `<<>>` (the empty function; `{{}}` is a set TLC cannot compare with a record), and so has a command.
const Flags = c.object({ a: c.int().min(0).max(1).optional(), b: c.boolean().optional() });
type FlagsState = c.Infer<typeof Flags>;
const flagging = c.machine("flagging", {
  state: Flags, command: c.boolean(), initial: [{}, { b: true }],
  update: (_state, command) => ({ state: c.choose<any>((command as any).$eq(true), { a: 1 }, {}) }),
});
moduleSpecifications.push(["an all-optional state", v.specifyMachine(flagging, {
  invariants: [c.invariant<FlagsState>("not a one", state => (state as any).$ne({ a: 1 }))],
})]);
const flagged = c.machine("flagged", { state: c.boolean(), command: c.object({ n: c.int().min(0).max(1).optional() }), initial: [false], update: state => ({ state }) });
moduleSpecifications.push(["an all-optional command", v.specifyMachine(flagged)]);
const Part = c.int().min(0).max(2);
const Summed = c.object({ xs: c.array(Part).max(3), total: c.int().min(0).max(6) });
type SummedState = c.Infer<typeof Summed>;
const summing = c.machine("summing", {
  state: Summed, command: c.boolean(), initial: [{ xs: [], total: 0 }, { xs: [1, 2], total: 0 }],
  update: ((state: any) => ({ state: { xs: state.xs, total: c.fold(Part, c.int(), state.xs, 0 as never, ((acc: never, x: never) => c.arithmetic("add", acc, x)) as never) } })) as never,
});
moduleSpecifications.push(["folded sum", v.specifyMachine(summing, {
  invariants: [c.invariant<SummedState>("total at most 3", state => (state.total as any).$lte(3))],
})]);
let modulesOutside = 0;
for (const [label, specification] of moduleSpecifications) {
  let tla: ReturnType<typeof toTla>;
  try { tla = toTla(specification); } catch (error) { modulesOutside++; console.log(`module ${label} outside: toTla ${String(error).slice(0, 100)}`); continue; }
  const machine = specification.machine;
  const dispatch = (machine.command as { discriminant?: string }).discriminant;
  try {
    const states = domainOf(machine.state as never, 10000).values;
    const ast = {
      name: tla.name, maxCommands: 1000, effectful: tla.source.includes("\nOutcomes(s, c) =="), crashes: specification.crashes === true,
      disc: dispatch === undefined ? null : dispatch,
      step: stepM(machine.update, scoped(machine, [["state", "state", "state"], ["command", "command", "command"]], "state", "state"), undefined, true),
      invariants: specification.invariants.map((item: { holds: Rule }) => ruleM(item.holds, scoped(machine, [], "state", "state"))),
      transitions: specification.transitions.map((item: { holds: Rule; each?: { path: readonly string[]; by?: string } }) => {
        if (item.each === undefined) return ruleM(item.holds, scoped(machine, [["before", "state", "state"], ["after", "command", "state"]], "command", "state"));
        const collection = schemaAt(machine.state as Schema, item.each.path);
        if (collection?.kind !== "array" || item.each.by === undefined) throw new Error("only transitions paired by the key of an array are written");
        const both = bound(bound(scoped(machine, [], "state", "state"), "before", collection.element as Schema), "after", collection.element as Schema);
        return { t: "paired", path: [...item.each.path], key: item.each.by, rule: ruleM(item.holds, both) };
      }),
      goals: specification.reaches.map((goal: { holds: Rule }) => ruleM(goal.holds, scoped(machine, [], "state", "state"))),
      terminal: specification.terminal === undefined ? null : ruleM(specification.terminal, scoped(machine, [], "state", "state")),
      requires: Object.entries(specification.requires).map(([tag, holds]) => [tag, ruleM(holds as Rule, scoped(machine, [["state", "state", "state"], ["command", "command", "command"]], "state", "state"))]),
      states: states.map(value => valAst(lowerDecimals(machine.state, value), machine.state)),
      commands: domainOf(machine.command as never, 10000).values.map(value => valAst(lowerDecimals(machine.command, value), machine.command)),
      initial: machine.initial.map((value: unknown) => valAst(lowerDecimals(machine.state, value), machine.state)),
    };
    // Use the original values, before lowering, and the positive goals as the user wrote them.
    const predicates = [...specification.reaches.map((goal: { holds: Rule }) => goal.holds),
      ...(specification.terminal === undefined || ast.effectful ? [] : [specification.terminal])];
    const answers = predicates.map(rule => states.map(state => checks(rule, state)));
    pairs.push({ kind: "module", label, names: { state: "s", command: "c" }, next: null, ast, text: tla.source, answers });
  } catch (error) { modulesOutside++; console.log(`module ${label} outside: ${String(error).slice(0, 100)}`); }
}
console.log(`${moduleSpecifications.length - modulesOutside} of ${moduleSpecifications.length} machine modules written, ${modulesOutside} outside the fragment`);

// The module `interleavingsToTla` writes (`kind: "interleave"`): the schema of the command as a formula (`CommandOK`) is written from `schemaM`, each invariant of a schema
// as a rule that reads the value at the place the schema stands.
// `root` is the side the schema is of; `rich` also writes arrays of a leaf and optional fields, which the schema formula of `proveMachine` has and that of the interleavings module refuses.
const schemaM = (machine: any, schema: Schema, prefix: readonly string[], root: "state" | "command" = "command", rich = false, local = false): Json => {
  const invs = (schema as any).invariants.map((rule: Rule) => ruleM(rule, { ...scoped(machine, [], root, root), selfSchema: schema, selfPrefix: prefix, ...(local ? { selfLocal: "self" } : {}) }));
  const field = (key: string, child: Schema): Json => {
    if ((child as any).kind === "optional") {
      if (!rich) throw new Error("optional fields are refused by the interleavings translation");
      return [key, { t: "optional", invs: [], inner: schemaM(machine, (child as any).schema, [...prefix, key], root, rich) }];
    }
    return [key, schemaM(machine, child, [...prefix, key], root, rich)];
  };
  switch ((schema as any).kind) {
    case "integer": return { t: "int", invs };
    case "int64": return { t: "int64", invs };
    case "decimal":
      // the schema formula is a whole count of units, so a decimal with no scale has no form (the translator refuses it)
      if ((schema as any).scale === undefined) throw new Error("decimal() without a scale has no schema form");
      return { t: "decimal", invs };
    case "boolean": return { t: "boolean", invs };
    case "string": return { t: "string", invs };
    case "enum": return { t: "enum", values: [...(schema as any).values], invs };
    case "literal": return { t: "literal", v: valAst((schema as any).value), invs };
    case "object": return { t: "object", fields: Object.entries((schema as any).shape).map(([key, child]) => field(key, child as Schema)), invs };
    case "variants": {
      const sum = schema as any;
      return { t: "variants", disc: sum.discriminant, invs, cases: sum.variantTags.map((tag: string) => [tag, Object.entries(sum.variants[tag].shape).map(([key, child]) => field(key, child as Schema))]) };
    }
    case "array": {
      if (!rich) throw new Error("no schema form for array");
      const bounds = integralBounds(schema as any, "length");
      return { t: "array", element: schemaM(machine, (schema as any).element, prefix, root, rich, true), lower: bounds.lower, upper: bounds.upper ?? null, invs };
    }
    default: throw new Error(`no schema form for ${(schema as any).kind}`);
  }
};
const interleaveSpecifications: [string, any, unknown[]][] = [];
const Stock = c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean() });
type Shop = c.Infer<typeof Stock>;
const Buy = c.variants("type", { buy: c.object({ customer: c.enum(["a", "b"] as const), n: c.int().min(0).max(2) }), stop: c.object({}) });
const shopCopies = [{ type: "buy", customer: "a", n: 1 }, { type: "buy", customer: "b", n: 0 }];
for (const options of [{}, { ifUnchanged: true }, { writes: ["stock"] }]) {
  const shop = c.machine("shop", {
    state: Stock, command: Buy, initial: [{ stock: 1, a: false, b: false }],
    update: ((state: c.TermOf<Shop>, command: any) => ({
      effects: c.choose<readonly c.Effect<Shop>[]>(state.stock.$gte(1), [
        c.effect<Shop>("take", { stock: state.stock.$minus(1), a: c.choose<boolean>(command.customer.$eq("a"), true, state.a), b: c.choose<boolean>(command.customer.$eq("b"), true, state.b) }, options),
      ], []),
    })) as never,
  });
  interleaveSpecifications.push([`shop ${JSON.stringify(options)}`, v.specifyMachine(shop, { invariants: [c.invariant<Shop>("the last unit is sold once", state => state.a.$eq(false).$or(state.b.$eq(false)))] }), shopCopies]);
}
const Tick = c.object({ n: c.int().min(0).max(3), level: c.enum(["low", "mid", "high"] as const) });
type TickState = c.Infer<typeof Tick>;
const ticking = c.machine("ticking", {
  state: Tick, command: c.enum(["up", "down"] as const), initial: [{ n: 0, level: "low" }],
  update: (state, command) => ({
    state: { n: c.choose<number>(command.$eq("up").$and(state.n.$lt(3)), state.n.$plus(1), state.n), level: c.choose<string>(command.$eq("up"), "high", state.level) },
  }),
});
interleaveSpecifications.push(["ticking with an order of text", v.specifyMachine(ticking, {
  invariants: [c.invariant<TickState>("level is at most mid or counted", state => state.level.$lte("mid").$or(state.n.$gte(1)))],
  transitions: [c.transition<TickState>("n moves by at most one", (before, after) => after.n.$lte(before.n.$plus(1)))],
}), ["up", "down"]]);
const Cargo = c.object({ lines: c.array(Line).max(1) });
const cargo = c.machine("cargo", {
  state: Cargo, command: c.enum(["keep"] as const), initial: [{ lines: [{ "line id": "a", qty: 1, phase: "open" }] }],
  update: state => ({ state: { lines: state.lines } }),
});
interleaveSpecifications.push(["cargo paired", v.specifyMachine(cargo, {
  transitions: [c.transition<LineValue>("a quantity never drops", { each: "lines", by: "line id" }, (before, after) => after.qty.$gte(before.qty))],
}), ["keep", "keep"]]);
// A state with a field that may be left out: one effect drops it, one adds it, and one names it in `writes` where the state may not hold it.
const Memo = c.object({ n: c.int().min(0).max(1), flag: c.boolean().optional(), note: c.enum(["a", "b"] as const).optional() });
type MemoState = c.Infer<typeof Memo>;
for (const [label, effects] of [
  ["drops", (state: c.TermOf<MemoState>) => [c.effect<MemoState>("drop", { n: state.n })]],
  ["adds", (state: c.TermOf<MemoState>) => [c.effect<MemoState>("add", { n: state.n, flag: true })]],
  ["names", (state: c.TermOf<MemoState>) => [c.effect<MemoState>("name", { n: state.n, flag: true }, { writes: ["flag"] })]],
] as const) {
  const memo = c.machine("memo", {
    state: Memo, command: c.enum(["go"] as const), initial: [{ n: 0, flag: true, note: "a" }, { n: 1 }],
    update: ((state: c.TermOf<MemoState>) => ({ effects: effects(state) })) as never,
  });
  interleaveSpecifications.push([`memo ${label} an optional field`, v.specifyMachine(memo, {
    invariants: [c.invariant<MemoState>("n is a count", state => state.n.$gte(0))],
    transitions: [c.transition<MemoState>("n does not fall", (before, after) => after.n.$gte(before.n))],
  }), ["go", "go"]]);
}
// The same state under interleavings: it holds no field in some states.
for (const [label, written] of [["drops", {}], ["adds", { b: true }]] as const) {
  const flagInterleaved = c.machine("flaginterleaved", {
    state: Flags, command: c.enum(["go"] as const), initial: [{ a: 1 }, {}],
    update: (() => ({ effects: [c.effect<FlagsState>(label, written)] })) as never,
  });
  interleaveSpecifications.push([`flags ${label} an all-optional state`, v.specifyMachine(flagInterleaved), ["go", "go"]]);
}
// These fixtures must translate in all four scheduler modes. Let a generation error fail the run.
const schedulers: typeof interleaveSpecifications = [
  ...interleaveSpecifications,
  ["checkout with failure states", v.specifyMachine(checkout, { invariants: [unpaid] }), ["checkout", "checkout"]],
];
for (const [name, specification, copies] of schedulers) {
  const machine = specification.machine;
  const domain = domainOf(machine.state as never, 10000).values;
  const endpoint = (value: unknown) => valAst(lowerDecimals(machine.state, value), machine.state);
  const a = machine.initial[0];
  const b = domain.at(-1)!;
  for (const faults of [false, true]) for (const writes of [false, true]) {
    const label = `${name} faults=${faults} external=${writes}`;
    const maxCommands = writes ? 7 : 1000;
    const external = writes ? [{ before: a, after: b }, { before: b, after: a }, { before: a, after: a }] : [];
    const tla = interleavingsToTla(specification, { copies: copies as never, faults, external, maxCommands });
    const ast = {
      name: tla.name, maxCommands, faults,
      external: external.map(({ before, after }) => ({ before: endpoint(before), after: endpoint(after) })),
      step: stepM(machine.update, scoped(machine, [["state", "state", "state"], ["command", "command", "command"]], "state", "state"), undefined, true),
      invariants: specification.invariants.map((item: { holds: Rule }) => ruleM(item.holds, scoped(machine, [], "state", "state"))),
      transitions: specification.transitions.map((item: { holds: Rule; each?: { path: readonly string[]; by?: string } }) => {
        if (item.each === undefined) return ruleM(item.holds, scoped(machine, [["before", "state", "state"], ["after", "command", "state"]], "command", "state"));
        const collection = schemaAt(machine.state as Schema, item.each.path);
        if (collection?.kind !== "array" || item.each.by === undefined) throw new Error("only transitions paired by the key of an array are written");
        const both = bound(bound(scoped(machine, [], "state", "state"), "before", collection.element as Schema), "after", collection.element as Schema);
        return { t: "paired", path: [...item.each.path], key: item.each.by, rule: ruleM(item.holds, both) };
      }),
      schema: schemaM(machine, machine.command as Schema, []),
      states: domain.map(endpoint),
      initial: machine.initial.map(endpoint),
      commands: (copies as unknown[]).map(value => valAst(lowerDecimals(machine.command, value), machine.command)),
      keys: Object.keys((machine.state as any).shape),
    };
    pairs.push({ kind: "interleave", label, names: { state: "s", command: "c" }, next: null, ast, text: tla.source });
  }
}
console.log(`${schedulers.length * 4} interleavings modules written across four scheduler modes`);
// The line `Compiler.paired` writes for a transition over a record (`kind: "pairedRecord"`): `toTla` never reaches it (TLC cannot enumerate the keys of a record), `proveMachine` writes it into
// the formulas of its theorems. The same entry with an enum, an integer, a field that is no identifier, and a path of two fields.
{
  const Entry = c.object({ n: c.int().min(0).max(2), phase: c.enum(["open", "shipped"] as const), "line id": c.enum(["a", "b"] as const) });
  type EntryValue = c.Infer<typeof Entry>;
  const Shelf = c.object({ entries: c.record(Entry), box: c.object({ things: c.record(c.object({ n: c.int().min(0).max(1) })) }) });
  const shelf = c.machine("shelf", { state: Shelf, command: c.enum(["keep"] as const), initial: [{ entries: {}, box: { things: {} } }], update: state => ({ state }) });
  const recordTransitions: [string, string[], Rule][] = [
    ["n never drops", ["entries"], c.transition<EntryValue>("n never drops", { each: "entries" }, (before, after) => after.n.$gte(before.n)).holds],
    ["shipped stays shipped", ["entries"], c.transition<EntryValue>("shipped stays shipped", { each: "entries" }, (before, after) => before.phase.$ne("shipped").$or(after.phase.$eq("shipped"))).holds],
    ["same line", ["entries"], c.transition<EntryValue>("same line", { each: "entries" }, (before, after) => after["line id"].$eq(before["line id"])).holds],
    ["a thing", ["box", "things"], c.transition<{ n: number }>("a thing", { each: "box.things" }, (before, after) => after.n.$gte(before.n).$and(after.n.$lte(1))).holds],
  ];
  const stateRoot = scoped(shelf, [], "state", "state");
  for (const [, path, holds] of recordTransitions) {
    const collection = schemaAt(shelf.state as Schema, path) as unknown as { value: Schema };
    const both = bound(bound(stateRoot, "before", collection.value), "after", collection.value);
    const text = new Compiler(shelf.state as never, shelf.command as never).paired(holds, { path }, "record");
    pairs.push({ kind: "pairedRecord", names: { state: "previous", command: "state" }, next: 0, ast: { path, rule: ruleM(holds, both) }, text });
  }
}

// The module `proveMachine` writes (`kind: "induction"`): the schemas of the state and of the command as formulas (with arrays and optional fields), a transition reading the state a step
// leaves as the local `after` (`r.state` with effects, `Step(s, c).state` without), and a theorem for each precondition.
const Note = c.object({ n: c.int().min(0).max(2), note: c.string().optional(), tags: c.array(c.enum(["a", "b"] as const)).max(2) });
type NoteState = c.Infer<typeof Note>;
const NoteCommand = c.variants("type", { set: c.object({ n: c.int().min(0).max(2) }), clear: c.object({}) });
const noting = c.machine("noting", {
  state: Note, command: NoteCommand, initial: [{ n: 0, tags: [] }],
  update: (state, command) => c.matchValue<typeof NoteCommand, any>(NoteCommand, command, {
    set: (set: any) => ({ state: { n: set.n, tags: state.tags } }),
    clear: () => ({ state: { n: 0, tags: state.tags } }),
  }),
});
const inductionSpecifications: [string, any][] = [
  ...moduleSpecifications,
  ...interleaveSpecifications.map(([label, specification]): [string, any] => [`interleaving ${label}`, specification]),
  ["optional and array fields", v.specifyMachine(noting, {
    requires: { set: (state: any) => state.n.$lt(2) },
    transitions: [c.transition<NoteState>("n stays small", (before, after) => after.n.$lte(before.n.$plus(2)))],
  })],
];
let inductionsOutside = 0;
for (const [label, specification] of inductionSpecifications) {
  const machine = specification.machine;
  try {
    const source = inductionToTla(specification);
    const dispatch = (machine.command as { discriminant?: string }).discriminant;
    const ast = {
      effectful: source.includes("\nOutcomes(s, c) =="), crashes: specification.crashes === true,
      disc: dispatch === undefined ? null : dispatch,
      step: stepM(machine.update, scoped(machine, [["state", "state", "state"], ["command", "command", "command"]], "state", "state"), undefined, true),
      state: schemaM(machine, machine.state as Schema, [], "state", true),
      command: schemaM(machine, machine.command as Schema, [], "command", true),
      invariants: specification.invariants.map((item: { holds: Rule }) => ruleM(item.holds, scoped(machine, [], "state", "state"))),
      transitions: specification.transitions.map((item: { holds: Rule; each?: { path: readonly string[]; by?: string } }) => {
        // a transition paired by the key of an array needs an array of objects in the state, whose schema formula `proveMachine` refuses
        if (item.each !== undefined) throw new Error("a paired transition cannot reach the induction module");
        return ruleM(item.holds, bound(scoped(machine, [["before", "state", "state"]], "state", "state"), "after", machine.state as Schema));
      }),
      requires: Object.entries(specification.requires).map(([tag, holds]) => [tag, ruleM(holds as Rule, scoped(machine, [["state", "state", "state"], ["command", "command", "command"]], "state", "state"))]),
      initial: machine.initial.map((value: unknown) => valAst(lowerDecimals(machine.state, value), machine.state)),
    };
    pairs.push({ kind: "induction", label, names: { state: "s", command: "c" }, next: null, ast, text: source });
  } catch (error) { inductionsOutside++; console.log(`induction ${label} outside: ${String(error).slice(0, 140)}`); }
}
console.log(`${inductionSpecifications.length - inductionsOutside} of ${inductionSpecifications.length} induction modules written, ${inductionsOutside} outside the fragment`);
// The pair format: lean/Validate.lean reads only this version (`pairVersion`); change both together.
const PAIR_VERSION = 6;
writeFileSync(process.argv[3] ?? "lean/conformance/pairs.json", JSON.stringify({ version: PAIR_VERSION, pairs }));
// The version of the vector format: lean/Conformance.lean reads only this one (`vectorVersion`); change both together.
// `runMachineOutcomes` of src/machine.ts, run on machines whose one command declares n effects (some with a failure state) and emits commands
// (which run as steps of their own and leave the state alone), compared by `lake exe conformance` with `tsOutcomes` of lean/ChiselTla/RuntimeOutcomes.lean,
// the model written from that function. The states are the integers `n` holds, the commands the indices of `Cmd`.
{
  const Cell = c.object({ n: c.int().min(0).max(999) });
  type Cell = c.Infer<typeof Cell>;
  const Cmd = c.enum(["run", "a", "b"] as const);
  for (const crashes of [false, true]) for (let count = 0; count <= 4; count++) for (let mask = 0; mask < 2 ** count; mask++) for (const emitted of [[], [1], [1, 2]]) {
    const effects = Array.from({ length: count }, (_, index) => ({ after: index + 1, ...(mask >> index & 1 ? { failure: 100 + index } : {}) }));
    const emittedNames = emitted.map(index => Cmd.values[index]!);
    const cell = c.machine("outcomes", {
      state: Cell, command: Cmd, initial: [{ n: 0 }],
      update: ((_state: unknown, command: any) => ({
        effects: c.choose<readonly c.Effect<Cell>[]>(command.$eq("run"),
          effects.map(effect => c.effect<Cell>(`e${effect.after}`, { n: effect.after }, effect.failure === undefined ? {} : { failure: { n: effect.failure } })), []),
        commands: c.choose<readonly string[]>(command.$eq("run"), emittedNames, []),
      })) as never,
    });
    const expected: Json[] = [];
    for (const outcome of runMachineOutcomes(cell, { n: 0 }, "run", { crashes })) {
      if (outcome.result === undefined) throw new Error(`outcomes vector: ${String(outcome.error)}`);
      const [first, ...rest] = outcome.result.steps;
      expected.push({ state: first!.after.n, commands: rest.map(step => Cmd.values.indexOf(step.command as never)),
        stopped: first!.died !== undefined || first!.performed?.some(done => done.outcome === "failed") === true, died: first!.died !== undefined });
    }
    vectors.push({ kind: "outcomes", crashes, state: 0, effects, emitted, expected });
  }
}

// `runMachineOutcomes` over a whole run (vectors of kind `run`): machines of three commands whose transition is a table (what each command declares does not depend on the state),
// where a command may be a direct state or effects, emit commands (which run as steps of their own and may themselves declare effects), and declare a state or a command the
// schema refuses (a `MachineFailure`: the whole transition is read before its first effect), under small `maxCommands` and `maxOutcomes` (a `MachineLimitError`).
// `lake exe conformance` compares each outcome with `tsRunOutcomes` of lean/ChiselTla/RuntimeRun.lean, the model written from `follow` and `runMachineOutcomes`.
{
  const Cell = c.object({ n: c.int().min(0).max(999) });
  type Cell = c.Infer<typeof Cell>;
  const Cmd = c.enum(["run", "a", "b"] as const);
  const NAMES = ["run", "a", "b", "zzz"] as const; // "zzz" is no command of the schema
  type Declared = { effects?: { after: number; failure?: number }[]; state?: number; emitted: number[] };
  // what a command can declare: a direct state (inside and outside the schema), effects (none, one, several, with a failure state, with a state or a failure state outside the schema)
  const shapes: Omit<Declared, "emitted">[] = [
    { state: 3 }, { state: 5000 }, { effects: [] }, { effects: [{ after: 1 }] }, { effects: [{ after: 1, failure: 101 }] },
    { effects: [{ after: 1, failure: 101 }, { after: 2 }, { after: 3, failure: 103 }] }, { effects: [{ after: 1 }, { after: 1000 }] }, { effects: [{ after: 1, failure: 1000 }] },
  ];
  const emits: number[][] = [[], [1], [2], [1, 2], [0], [3], [1, 3]];
  const build = (decls: Declared[]) => {
    const answerOf = (declared: Declared) => ({
      ...(declared.effects === undefined ? { state: { n: declared.state! } }
        : { effects: declared.effects.map(effect => c.effect<Cell>(`e${effect.after}`, { n: effect.after }, effect.failure === undefined ? {} : { failure: { n: effect.failure } })) }),
      commands: declared.emitted.map(index => NAMES[index]!),
    });
    return c.machine("run", {
      state: Cell, command: Cmd, initial: [{ n: 0 }],
      update: ((_state: unknown, command: any) => [0, 1].reduceRight<any>((rest, index) => c.choose<any>(command.$eq(NAMES[index]!), answerOf(decls[index]!), rest), answerOf(decls[2]!))) as never,
    });
  };
  const endOf = (outcome: { result?: { state: Cell; steps: readonly { command: unknown; after: Cell; performed?: readonly { outcome: string }[]; died?: unknown }[] }; error?: unknown }): Json => {
    if (outcome.result === undefined) {
      if (outcome.error instanceof MachineLimitError) return { error: "limit" };
      if (outcome.error instanceof MachineFailure) return { error: "failure" };
      // `follow` parses the current state before it enters the loop that wraps a refusal in a MachineFailure, so a state outside the schema is the bare error
      if (outcome.error instanceof Error && outcome.error.message.startsWith("Current state")) return { error: "state" };
      throw new Error(`run vector: an error that is neither a failure nor a limit: ${String(outcome.error)}`);
    }
    return { state: outcome.result.state.n, steps: outcome.result.steps.map(step => ({ command: NAMES.indexOf(step.command as never), after: step.after.n,
      stopped: step.died !== undefined || step.performed?.some(done => done.outcome === "failed") === true, died: step.died !== undefined })) };
  };
  let seed = 20240607;
  const next = (bound: number) => { seed = (Math.imul(seed, 1103515245) + 12345) >>> 0; return (seed >>> 8) % bound; };
  const options = [{ maxCommands: 6, maxOutcomes: 1000 }, { maxCommands: 3, maxOutcomes: 1000 }, { maxCommands: 6, maxOutcomes: 4 }, { maxCommands: 6, maxOutcomes: 25 }, { maxCommands: 2, maxOutcomes: 7 }];
  const seen = { failure: 0, limitCommands: 0, limitOutcomes: 0, emittedWithEffects: 0, died: 0, multiStep: 0 };
  let runs = 0;
  for (let index = 0; index < 400; index++) {
    const decls: Declared[] = [0, 1, 2].map(() => ({ ...shapes[next(shapes.length)]!, emitted: emits[next(emits.length)]! }));
    const machine = build(decls);
    for (const crashes of [false, true]) {
      const { maxCommands, maxOutcomes } = options[(index + (crashes ? 2 : 0)) % options.length]!;
      const command = next(10) === 0 ? 3 : next(3);
      const state = next(20) === 0 ? 5000 : 0;
      const expected = runMachineOutcomes(machine, { n: state }, NAMES[command]! as never, { crashes, maxCommands, maxOutcomes }).map(endOf);
      for (const [place, end] of (expected as { error?: string; steps?: { command: number; died: boolean }[] }[]).entries()) {
        if (end.error === "failure") seen.failure++;
        // the outcome after the `maxOutcomes`-th is always the limit of outcomes; an earlier limit is that of commands
        if (end.error === "limit") { if (place === maxOutcomes) seen.limitOutcomes++; else seen.limitCommands++; }
        if ((end.steps ?? []).length > 1) seen.multiStep++;
        if ((end.steps ?? []).slice(1).some(step => decls[step.command]!.effects !== undefined && decls[step.command]!.effects!.length > 0)) seen.emittedWithEffects++;
        if ((end.steps ?? []).some(step => step.died)) seen.died++;
      }
      vectors.push({ kind: "run", crashes, maxCommands, maxOutcomes, state, command, decls, expected });
      runs++;
    }
  }
  for (const [label, count] of Object.entries(seen)) if (count === 0) throw new Error(`run vectors: no outcome with ${label}, so they would not test it`);
  console.log(`${runs} run vectors: ${Object.entries(seen).map(([label, count]) => `${count} outcomes with ${label}`).join(", ")}`);
}

{
  // `roundedAt` of src/exact.ts on n / d at 0, 1 and 2 places, in every mode: the signs, the exact ties, both parities and a fraction that reduces, and a zero divisor
  // (a Rational refuses it). `lake exe conformance` compares them with the source model and with the formula the translator writes for TLC.
  const modes: Rounding[] = ["half-up", "half-down", "half-even", "up", "down", "ceiling", "floor"];
  let rounds = 0, ties = 0, refused = 0;
  for (const mode of modes) for (const scale of [0, 1, 2]) for (let n = -13; n <= 13; n++) for (const d of [-8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 12]) {
    let expected: number | undefined;
    try {
      const rounded = roundedAt(new Rational(BigInt(n), BigInt(d)), scale, mode);
      expected = Number(rounded.numerator * 10n ** BigInt(scale) / rounded.denominator);
      if (rounded.numerator * 10n ** BigInt(scale) % rounded.denominator !== 0n) throw new Error("units are not whole");
      // a tie: twice the scaled fraction is odd (n * 10^scale / d is a half of a whole number)
      const scaled = BigInt(n) * 10n ** BigInt(scale), divisor = BigInt(d < 0 ? -d : d);
      if (scaled % divisor !== 0n && (2n * (scaled < 0n ? -scaled : scaled)) % divisor === 0n && ((2n * (scaled < 0n ? -scaled : scaled)) / divisor) % 2n === 1n) ties++;
    } catch { if (d !== 0) throw new Error(`round vector: ${n} / ${d} at ${scale} places in ${mode} is refused`); }
    if (expected === undefined) refused++;
    vectors.push({ kind: "round", mode, n, d, scale, failed: expected === undefined, ...(expected === undefined ? {} : { expected }) });
    rounds++;
  }
  if (ties === 0 || refused === 0) throw new Error("round vectors: no tie or no zero divisor, so they would not test it");
  console.log(`${rounds} round vectors (${ties} on a tie, ${refused} with a zero divisor)`);
}

const schedules = interleavingVectors();
for (const { guarded, start, choices, expected } of schedules) {
  vectors.push({ kind: "schedule", guarded, start: valAst(start), choices, expected: valAst(expected) });
}
console.log(`${schedules.length} interleaving vectors`);

const mixed = await mixedVectors();
for (const { path, current, edges } of mixed) {
  vectors.push({ kind: "mixed", path, expected: valAst({ current, edges }) });
}
console.log(`${mixed.length} mixed configurations with ${mixed.reduce((n, row) => n + row.edges.length, 0)} outgoing edges`);

const VECTOR_VERSION = 7;
// Count the complete explorations independently of the serialized vector list.
const scheduleCounts = { schedule: schedules.length, mixed: mixed.length };
writeFileSync(process.argv[2] ?? "lean/conformance/vectors.json", JSON.stringify({ version: VECTOR_VERSION, scheduleCounts, vectors }));
console.log(`${vectors.length} vectors from ${rules.length} rules (${skipped} without a form, ${refused} refused by the translator, ${undefinedInTla} undefined in TLA+, ${vectors.filter(vector => ["outcomes", "run"].includes((vector as { kind?: string }).kind ?? "")).length} of them runMachineOutcomes vectors, ${exprVectors.length} of them expressions (${exprRefusedByTla} refused by the translator, ${exprUndefined} undefined in TLA+, ${exprPastTlc} past TLC's integers, ${exprNegativeZero} left out for holding -0, ${exprAbsent} left out for holding an absent value), ${refusedByApi} combinations refused by the term API, ${tlaErrors.length} Manyan errors)`);
console.log(`${pairs.length} pairs written`);
if (tlaErrors.length > 0) console.log(`first Manyan error: ${tlaErrors[0]}`);
