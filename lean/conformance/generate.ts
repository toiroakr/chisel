// Test vectors for the Lean model: rules built with the term API a user writes them with, evaluated with the real `holds` of
// src/rule.ts, and written with their answer as JSON for `lake exe conformance`. Run from the repository root:
//   npx tsx lean/conformance/generate.ts lean/conformance/vectors.json
import { writeFileSync } from "node:fs";
import { check } from "tla-ts";
import * as c from "../../src/index.js"; // registers what the rules read decimals with
import { holds, isTerm, rootTerm, termData } from "../../src/rule.js";
import type { Rule } from "../../src/rule.js";
import { interpret, nodeOf } from "../../src/model.js";
import { Compiler } from "../../src/tla.js";

type Json = null | boolean | number | string | Json[] | { [key: string]: Json };
type Term = any; // a proxy: its keys are fields, and `$` keys are operators

const valAst = (value: unknown): Json => {
  if (value === null) return null;
  if (typeof value === "boolean") return { t: "bool", v: value };
  if (typeof value === "number") return { t: "int", v: value };
  if (typeof value === "string") return { t: "tag", v: value };
  if (Array.isArray(value)) return { t: "arr", v: value.map(valAst) };
  if (typeof value === "object") return { t: "obj", v: Object.entries(value as object).filter(([, item]) => item !== undefined).map(([key, item]) => [key, valAst(item)]) };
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
const nSchema = c.int(), listSchema = c.array(c.int());
const stateSchema = c.object({
  flag: c.boolean(), n: nSchema, tag: c.string(), nothing: c.literal(null), inner: c.object({ x: c.int(), y: c.string() }),
  list: listSchema, words: c.array(c.string()), objs: c.array(c.object({ id: c.string(), v: c.int() })), empty: c.object({}), none: c.array(c.int()),
});
const commandSchema = c.object({ type: c.string(), by: c.int() });
const compiler = new Compiler(stateSchema as never, commandSchema as never);
const names = new Map([["state", "S"], ["command", "C"]]);

// The value of a TLA+ formula by tla-ts, on a module that holds the formula in a variable and an invariant that says it is TRUE:
// true is held, false is an invariant violation, and anything else (TLC refuses the formula) has no value.
const tlaErrors: string[] = [];
const tlaValue = async (formula: string, stateText: string, commandText: string, table: string[] = []): Promise<boolean | null> => {
  const rank = table.length === 0 ? [] : [`Rank == <<${table.map(item => JSON.stringify(item)).join(", ")}>>`, "RankOf(x) == CHOOSE i \\in 1..Len(Rank): Rank[i] = x"];
  const source = ["---- MODULE V ----", "EXTENDS Naturals, Integers, Sequences", "CONSTANT Null", ...rank, "VARIABLE ok", `S == ${stateText}`, `C == ${commandText}`, `F == ${formula}`,
    "Init == ok = F", "Next == ok' = ok", "Inv == ok = TRUE", "===="].join("\n");
  try {
    const result = await check({ source, config: "CONSTANT Null = Null INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE" });
    return result.status === "success" ? true : result.status === "invariant-violation" ? false : null;
  } catch (error) { tlaErrors.push(String(error)); return null; }
};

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
      const value = await tlaValue(formula, compiler.value(s, new Map()), compiler.value(cm, new Map()), table);
      vector.tla = value;
      if (value === null) undefinedInTla++;
    }
    vectors.push(vector);
  }
}

// Model expressions: choose, bind, map and the arithmetic of whole numbers, built with the API a user writes them with and run with the
// real `interpret`. A run that throws (an element or a bound value its schema refuses, an overflow past the safe integers) is a vector with
// no value, which the model of chisel must not give either.
const arithSymbol: Record<string, string> = { add: "add", subtract: "sub", multiply: "mul" };
const exprAst = (value: unknown): Json => {
  if (isTerm(value) || nodeOf(value) === undefined) return { t: "term", term: termAst(value) };
  const node = nodeOf(value)!;
  switch (node.kind) {
    case "choose": return { t: "choose", c: ruleAst(node.condition), yes: exprAst(node.yes), no: exprAst(node.no) };
    case "bind": return { t: "bind", name: node.name, value: termAst(node.value), body: exprAst(node.body) };
    case "map": return { t: "map", of: termAst(node.values), name: node.name, body: exprAst(node.body) };
    case "operation": {
      const op = arithSymbol[node.operator];
      if (op === undefined) throw new Error(`no expression form for ${node.operator}`);
      return { t: "arith", op, l: exprAst(node.left), r: exprAst(node.right) };
    }
    default: throw new Error(`no expression form for ${node.kind}`);
  }
};
const holdsNegativeZero = (value: unknown): boolean =>
  Object.is(value, -0) || (Array.isArray(value) && value.some(holdsNegativeZero)) ||
  (value !== null && typeof value === "object" && Object.values(value).some(holdsNegativeZero));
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
exprs.push(c.map(c.int(), c.int(), state.list as never, (x: Term) => c.arithmetic("add", x, 1 as never)),
  c.map(c.int(), c.int(), state.list as never, (x: Term) => c.arithmetic("multiply", x, state.n as never)),
  c.map(c.int(), c.int(), state.list as never, (x: Term) => c.choose(x.$gt(1), x, c.arithmetic("multiply", x, -1 as never))),
  c.map(c.int(), c.int(), state.none as never, (x: Term) => c.arithmetic("add", x, 1 as never)),
  c.map(c.int(), c.int(), state.list as never, (x: Term) => c.arithmetic("subtract", x, command.by as never)),
  // the translator writes a map only whose body takes the element or a constant, so these reach tla-ts and the ones above stay with the model
  c.map(c.int(), c.int(), state.list as never, (x: Term) => x as never),
  c.map(c.int(), c.int(), state.list as never, (x: Term) => c.choose(x.$gt(1), x, 0 as never)),
  c.map(c.int(), c.int(), state.none as never, (x: Term) => c.choose(x.$gt(1), x, 0 as never)));
const exprVectors: Json[] = [];
let exprRefusedByTla = 0, exprUndefined = 0, exprPastTlc = 0, exprNegativeZero = 0;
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
    const vector: { [key: string]: Json } = { expr: ast, state: valAst(s), command: valAst(cm), failed };
    if (!failed) vector.expected = valAst(expected);
    // An answer past TLC's integers cannot be written as a TLA+ value, so the translated expression is not compared there.
    let expectedText: string | undefined;
    try { expectedText = failed ? undefined : compiler.value(expected, new Map()); } catch (error) {
      if (!/cannot represent the integer/.test(String(error))) throw error;
      exprPastTlc++;
    }
    if (formula !== undefined && expectedText !== undefined) {
      const value = await tlaValue(`(${formula}) = ${expectedText}`, compiler.value(s, new Map()), compiler.value(cm, new Map()));
      vector.tla = value;
      if (value === null) exprUndefined++;
    }
    exprVectors.push(vector);
  }
}
vectors.push(...exprVectors);
// The version of the vector format: lean/Conformance.lean reads only this one (`vectorVersion`); change both together.
const VECTOR_VERSION = 2;
writeFileSync(process.argv[2] ?? "lean/conformance/vectors.json", JSON.stringify({ version: VECTOR_VERSION, vectors }));
console.log(`${vectors.length} vectors from ${rules.length} rules (${skipped} without a form, ${refused} refused by the translator, ${undefinedInTla} undefined in TLA+, ${exprVectors.length} of them expressions (${exprRefusedByTla} refused by the translator, ${exprUndefined} undefined in TLA+, ${exprPastTlc} past TLC's integers, ${exprNegativeZero} left out for holding -0), ${refusedByApi} combinations refused by the term API, ${tlaErrors.length} tla-ts errors)`);
if (tlaErrors.length > 0) console.log(`first tla-ts error: ${tlaErrors[0]}`);
