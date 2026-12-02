import { spawn } from "node:child_process";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { interpret, nodeOf } from "./model.js";
import type { AnySchema, ObjectSchema, ObjectShape } from "./schema.js";
import { holds, isTerm, termData } from "./rule.js";
import type { Rule } from "./rule.js";

// Proof obligations written in Lean 4 from the models chisel already reads, and discharged by a `lean` the caller has. Lean is never a
// dependency of the package: without a `lean` on the path the answer is `undetermined`, as for any construct the translation does not
// cover. A refusal, a failed proof search and a missing tool never count as proof; `refuted` carries an input chisel itself ran.

export interface LeanOptions {
  // The `lean` executable (default: `$CHISEL_LEAN`, else `lean` on the path).
  readonly lean?: string;
  readonly timeoutMs?: number;
  // How many inputs of the schema to run chisel on for a counterexample before asking Lean.
  readonly candidates?: number;
}

export type LeanProofResult =
  | { readonly status: "proved"; readonly engine: "lean"; readonly axioms: readonly string[]; readonly assumptions: readonly string[]; readonly signedZero: "not told apart"; readonly source: string }
  | { readonly status: "refuted"; readonly engine: "chisel"; readonly input: unknown; readonly left: unknown; readonly right: unknown }
  | { readonly status: "undetermined"; readonly reason: string; readonly source?: string };

class Refusal extends Error {}

const refuse = (what: string): never => { throw new Refusal(what); };

interface Scope {
  readonly names: Map<string, string>;
  readonly kinds: Map<string, "int" | "list">;
}

const OPERATORS: Readonly<Record<string, string>> = { "<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "=", "!=": "≠" };

function leanName(raw: string, scope: Scope): string {
  const known = scope.names.get(raw);
  if (known !== undefined) return known;
  if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(raw)) return refuse(`the name ${JSON.stringify(raw)} is not one Lean can read`);
  const name = `v_${raw}`;
  scope.names.set(raw, name);
  return name;
}

function literal(value: number | bigint): string {
  if (typeof value === "number" && !Number.isSafeInteger(value)) return refuse(`the number ${value} is not a whole number`);
  return value < 0 ? `(${value})` : `${value}`;
}

function operand(value: unknown, scope: Scope): string {
  if (typeof value === "number" || typeof value === "bigint") return literal(value);
  if (isTerm(value)) {
    const data = termData(value);
    if (data.kind === "position") return position(data.path, data.measure, scope);
    const parts = data.parts.map(part => `${literal(part.coefficient)} * ${position(part.path, part.measure, scope)}`);
    const constant = typeof data.constant === "number" ? data.constant : refuse("a decimal constant");
    return `(${[...parts, literal(constant)].join(" + ")})`;
  }
  return refuse(`the operand ${typeof value}`);
}

function position(path: readonly string[], measure: string, scope: Scope): string {
  if (path.length > 1) return refuse(`the place ${path.join(".")}`);
  const name = path.length === 0 ? scope.names.get("") ?? refuse("a place of the value itself outside a field's invariant") : leanName(path[0]!, scope);
  if (measure === "length") return `(${name}.length : Int)`;
  if (measure !== "value") return refuse(`the measure ${measure}`);
  return name;
}

function proposition(rule: Rule, scope: Scope): string {
  switch (rule.kind) {
    case "compare": return `(${operand(rule.left, scope)} ${OPERATORS[rule.operator]} ${operand(rule.right, scope)})`;
    case "and": return `(${rule.rules.map(item => proposition(item, scope)).join(" ∧ ")})`;
    case "or": return `(${rule.rules.map(item => proposition(item, scope)).join(" ∨ ")})`;
    case "not": return `(¬ ${proposition(rule.rule, scope)})`;
    default: return refuse(`a ${rule.kind} condition`);
  }
}

function withName<T>(name: string, scope: Scope, run: () => T): T {
  const before = scope.names.get(name);
  scope.names.set(name, `l${scope.names.size}`);
  try { return run(); } finally { if (before === undefined) scope.names.delete(name); else scope.names.set(name, before); }
}

type FoldNode = Extract<NonNullable<ReturnType<typeof nodeOf>>, { kind: "fold" }>;

// The step of a fold as a Lean function (its accumulator and element named l0, l1 inside it), its first value and its list.
function foldParts(node: FoldNode, scope: Scope): { step: string; initial: string; list: string } {
  const list = expression(node.values, scope);
  const initial = expression(node.initial, scope);
  const step = withName(node.accumulator, scope, () => withName(node.name, scope, () =>
    `(fun ${scope.names.get(node.accumulator)} ${scope.names.get(node.name)} => ${expression(node.body, scope)})`));
  return { step, initial, list };
}

function expression(value: unknown, scope: Scope): string {
  if (typeof value === "number" || typeof value === "bigint" || isTerm(value)) return operand(value, scope);
  const node = nodeOf(value);
  if (node === undefined) return refuse("a value that is not a number, a place or a model node");
  const bound = <T>(name: string, run: () => T): T => withName(name, scope, run);
  switch (node.kind) {
    case "choose": return `(if ${proposition(node.condition, scope)} then ${expression(node.yes, scope)} else ${expression(node.no, scope)})`;
    case "operation": {
      const symbol = ({ add: "+", subtract: "-", multiply: "*" } as Record<string, string | undefined>)[node.operator];
      if (symbol === undefined) return refuse(`the operation ${node.operator}`);
      return `(${expression(node.left, scope)} ${symbol} ${expression(node.right, scope)})`;
    }
    case "bind": {
      const text = expression(node.value, scope);
      return bound(node.name, () => `(let ${scope.names.get(node.name)} := ${text}; ${expression(node.body, scope)})`);
    }
    case "map": {
      const list = expression(node.values, scope);
      return bound(node.name, () => `(List.map (fun ${scope.names.get(node.name)} => ${expression(node.body, scope)}) ${list})`);
    }
    case "fold": {
      const { step, initial, list } = foldParts(node, scope);
      return `(List.foldl ${step} ${initial} ${list})`;
    }
    default: return refuse(`the node ${node.kind}`);
  }
}

interface Declared { readonly declarations: string[]; readonly hypotheses: string[]; readonly assumptions: string[]; readonly elements: Map<string, string[]> }

// The fields the models read become the variables of the theorem, and the invariants of the schema their hypotheses. An invariant that
// reads a field the models do not is left out, which only makes the theorem stronger.
function declare(schema: ObjectSchema<ObjectShape>, read: ReadonlySet<string>, scope: Scope): Declared {
  const declared: Declared = { declarations: [], hypotheses: [], assumptions: [], elements: new Map() };
  const assume = (text: string, name: string) => { declared.hypotheses.push(`(h${declared.hypotheses.length} : ${text})`); declared.assumptions.push(name); };
  for (const field of read) {
    const fieldSchema = schema.shape[field] as AnySchema | undefined;
    if (fieldSchema === undefined) return refuse(`the models read ${field}, which the schema does not have`);
    const name = leanName(field, scope);
    const rules = (fieldSchema as { invariants?: readonly Rule[] }).invariants ?? [];
    if (fieldSchema.kind === "integer") {
      declared.declarations.push(`(${name} : Int)`);
      scope.kinds.set(name, "int");
      for (const rule of rules) assume(proposition(rule, { names: new Map([["", name]]), kinds: scope.kinds }), `${field}: invariant`);
    } else if (fieldSchema.kind === "array" && (fieldSchema as unknown as { element: AnySchema }).element.kind === "integer") {
      declared.declarations.push(`(${name} : List Int)`);
      scope.kinds.set(name, "list");
      const element = (fieldSchema as unknown as { element: { invariants?: readonly Rule[] } }).element;
      for (const rule of element.invariants ?? []) {
        assume(`∀ x, x ∈ ${name} → ${proposition(rule, { names: new Map([["", "x"]]), kinds: scope.kinds })}`, `${field}[]: invariant`);
        declared.elements.set(name, [...declared.elements.get(name) ?? [], `h${declared.hypotheses.length - 1}`]);
      }
      for (const rule of rules) assume(proposition(rule, { names: new Map([["", name]]), kinds: scope.kinds }), `${field}: length invariant`);
    } else return refuse(`the field ${field} of kind ${fieldSchema.kind}`);
  }
  for (const rule of schema.invariants ?? []) {
    const fields = new Set<string>();
    ruleFields(rule, fields, new Set());
    if ([...fields].every(field => read.has(field))) assume(proposition(rule, scope), "the invariants of the input");
  }
  return declared;
}

function ruleFields(rule: Rule, into: Set<string>, inner: ReadonlySet<string>): void {
  if (rule.kind === "compare") { fieldsRead(rule.left, into, inner); fieldsRead(rule.right, into, inner); }
  else if (rule.kind === "and" || rule.kind === "or") for (const item of rule.rules) ruleFields(item, into, inner);
  else if (rule.kind === "not") ruleFields(rule.rule, into, inner);
  else into.add("");
}

function fieldsRead(value: unknown, into: Set<string>, locals: ReadonlySet<string> = new Set()): void {
  if (isTerm(value)) {
    const data = termData(value);
    for (const path of data.kind === "position" ? [data.path] : data.parts.map(part => part.path)) if (path.length > 0 && !locals.has(path[0]!)) into.add(path[0]!);
    return;
  }
  const node = nodeOf(value);
  if (node === undefined) {
    for (const part of plainParts(value) ?? []) fieldsRead(part, into, locals);
    return;
  }
  const visitRule = (rule: Rule, inner: ReadonlySet<string>): void => ruleFields(rule, into, inner);
  switch (node.kind) {
    case "choose": visitRule(node.condition, locals); fieldsRead(node.yes, into, locals); fieldsRead(node.no, into, locals); break;
    case "operation": fieldsRead(node.left, into, locals); fieldsRead(node.right, into, locals); break;
    case "bind": fieldsRead(node.value, into, locals); fieldsRead(node.body, into, new Set([...locals, node.name])); break;
    case "map": fieldsRead(node.values, into, locals); fieldsRead(node.body, into, new Set([...locals, node.name])); break;
    case "fold": fieldsRead(node.values, into, locals); fieldsRead(node.initial, into, locals); fieldsRead(node.body, into, new Set([...locals, node.name, node.accumulator])); break;
    default: break;
  }
}

// The values of a plain object or array a model writes (an answer `{ result, effects: [] }`), or undefined where it is neither.
function plainParts(value: unknown): readonly unknown[] | undefined {
  if (Array.isArray(value)) return value;
  if (typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype) return Object.values(value);
  return undefined;
}

// What two answers of one shape are made of, pair by pair: an answer `{ result, effects: [] }` is equal to another when each part is.
// Objects are matched by key, not by the order the keys were written in.
function leafPairs(left: unknown, right: unknown): [unknown, unknown][] {
  const a = plainParts(left);
  const b = plainParts(right);
  if (isTerm(left) || isTerm(right) || nodeOf(left) !== undefined || nodeOf(right) !== undefined || a === undefined || b === undefined) return [[left, right]];
  if (Array.isArray(left) !== Array.isArray(right)) return refuse("answers of different shapes");
  if (Array.isArray(left)) return a.length === b.length ? a.flatMap((part, index) => leafPairs(part, b[index])) : refuse("answers of different shapes");
  const x = left as Record<string, unknown>, y = right as Record<string, unknown>;
  const keys = Object.keys(x);
  if (keys.length !== Object.keys(y).length || !keys.every(key => Object.hasOwn(y, key))) return refuse("answers of different shapes");
  return keys.flatMap(key => leafPairs(x[key], y[key]));
}

const TACTIC = "first | ((repeat' split) <;> omega) | (simp; done)";

const FOLD_CONGRUENCE = `theorem foldl_congr_on (F G : Int → Int → Int) (xs : List Int) (hf : ∀ a x, x ∈ xs → F a x = G a x) (init : Int) :
    List.foldl F init xs = List.foldl G init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [hf init x (List.mem_cons_self ..)]
    exact ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _
`;

// The statement that two models answer alike for every input the schema allows, in Lean.
export function equivalenceSource(left: unknown, right: unknown, schema: ObjectSchema<ObjectShape>): { source: string; assumptions: readonly string[] } {
  const read = new Set<string>();
  fieldsRead(left, read);
  fieldsRead(right, read);
  const scope: Scope = { names: new Map(), kinds: new Map() };
  const { declarations, hypotheses, assumptions, elements } = declare(schema, read, scope);
  const header = (statement: string) => `theorem equivalent ${[...declarations, ...hypotheses].join(" ")} :\n    ${statement}`;
  const goals = leafPairs(left, right).map(([x, y]) => goalOf(x, y, scope, elements));
  const folded = goals.some(goal => goal.folded);
  const statement = goals.length === 0 ? "True" : goals.map(goal => goals.length === 1 ? goal.statement : `(${goal.statement})`).join(" ∧\n    ");
  const proof = goals.length === 0 ? "trivial"
    : goals.length === 1 ? goals[0]!.proof
    : `refine ⟨${goals.map(() => "?_").join(", ")}⟩\n${goals.map(goal => `  · ${goal.proof}`).join("\n")}`;
  return { source: `${folded ? FOLD_CONGRUENCE : ""}${header(`${statement} := by\n  ${proof}`)}\n#print axioms equivalent\n`, assumptions };
}

// One equality of two answers and how to prove it: two folds over one list from one start by what their steps do to each element, anything else by cases.
function goalOf(left: unknown, right: unknown, scope: Scope, elements: ReadonlyMap<string, readonly string[]>): { statement: string; proof: string; folded: boolean } {
  const l = nodeOf(left);
  const r = nodeOf(right);
  if (l?.kind === "fold" && r?.kind === "fold") {
    const a = foldParts(l, scope);
    const b = foldParts(r, scope);
    if (a.initial === b.initial && a.list === b.list) {
      const facts = (elements.get(a.list) ?? []).map(name => `have _ := ${name} x hx;`).join(" ");
      return {
        statement: `(List.foldl ${a.step} ${a.initial} ${a.list}) =\n    (List.foldl ${b.step} ${b.initial} ${b.list})`,
        proof: `exact foldl_congr_on _ _ ${a.list} (by intro a x hx; ${facts} (try dsimp only); (repeat' split) <;> omega) ${a.initial}`,
        folded: true,
      };
    }
  }
  return { statement: `${expression(left, scope)} =\n    ${expression(right, scope)}`, proof: TACTIC, folded: false };
}

function run(lean: string, source: string, timeoutMs: number): Promise<{ readonly code: number | null; readonly output: string; readonly missing: boolean }> {
  return new Promise(resolve => {
    const child = spawn(lean, ["--stdin"], { stdio: ["pipe", "pipe", "pipe"] });
    let output = "";
    child.stdout.on("data", chunk => { output += String(chunk); });
    child.stderr.on("data", chunk => { output += String(chunk); });
    const timer = setTimeout(() => child.kill(), timeoutMs);
    child.on("error", error => { clearTimeout(timer); resolve({ code: null, output: String(error), missing: (error as NodeJS.ErrnoException).code === "ENOENT" }); });
    child.on("close", code => { clearTimeout(timer); resolve({ code, output, missing: false }); });
    child.stdin.on("error", () => {});
    child.stdin.end(source);
  });
}

// An integer field takes -0 (`int().parse(-0)` keeps it) and chisel tells it from 0 (`deepEqual` is `Object.is`), where Lean's `Int` has one zero:
// `multiply(a, 0)` answers -0 for a negative `a`. So a proof is of equality as integers, `proved` says so in `signedZero`, and every
// sampled input is also run with its zeros as -0, where chisel itself can refute a difference.
function negativeZeros(value: unknown): unknown {
  if (value === 0) return -0;
  if (Array.isArray(value)) return value.map(negativeZeros);
  if (typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype) {
    return Object.fromEntries(Object.entries(value).map(([key, entry]) => [key, negativeZeros(entry)]));
  }
  return value;
}

type Checked = Extract<LeanProofResult, { status: "proved" | "undetermined" }>;

// Asks Lean whether `source` is a proof, and reads what it says: a missing tool, a timeout, a failed proof search and a proof that rests on `sorry` are
// all `undetermined`, never proved.
async function checkSource(source: string, assumptions: readonly string[], options: LeanOptions): Promise<Checked> {
  const result = await run(options.lean ?? process.env.CHISEL_LEAN ?? "lean", source, options.timeoutMs ?? 60000);
  if (result.missing) return { status: "undetermined", reason: "no lean executable was found (set options.lean or CHISEL_LEAN)", source };
  if (result.code === null) return { status: "undetermined", reason: `lean did not finish: ${result.output.trim().slice(0, 300)}`, source };
  if (result.code !== 0) return { status: "undetermined", reason: `lean did not prove it: ${result.output.trim().slice(0, 600)}`, source };
  const axioms = /depends on axioms: \[([^\]]*)\]/.exec(result.output)?.[1]?.split(",").map(name => name.trim()).filter(Boolean)
    ?? (/does not depend on any axioms/.test(result.output) ? [] : undefined);
  if (axioms === undefined || axioms.includes("sorryAx")) return { status: "undetermined", reason: `lean accepted it with ${axioms === undefined ? "an unreadable axiom list" : "sorry"}`, source };
  return { status: "proved", engine: "lean", axioms, assumptions, signedZero: "not told apart", source };
}

// The inputs of the schema chisel tries before asking Lean, each also with its zeros as -0.
const sampledInputs = (schema: ObjectSchema<ObjectShape>, limit: number | undefined): unknown[] =>
  domainOf(schema, limit ?? 256).values.flatMap(value => [value, negativeZeros(value)]);

const attempt = (model: unknown, input: unknown): { readonly value: unknown } | undefined => { try { return { value: interpret(model, input) }; } catch { return undefined; } };

// Whether two models answer alike for every input of `schema`. Chisel runs the models on the inputs it enumerates first (a difference
// is `refuted`, with the input); otherwise Lean is asked, and anything it does not settle is `undetermined`.
export async function proveEquivalent(left: unknown, right: unknown, schema: ObjectSchema<ObjectShape>, options: LeanOptions = {}): Promise<LeanProofResult> {
  for (const input of sampledInputs(schema, options.candidates)) {
    const a = attempt(left, input);
    const b = attempt(right, input);
    if (a !== undefined && b !== undefined && !deepEqual(a.value, b.value)) return { status: "refuted", engine: "chisel", input, left: a.value, right: b.value };
  }
  let translated: ReturnType<typeof equivalenceSource>;
  try { translated = equivalenceSource(left, right, schema); } catch (error) {
    if (error instanceof Refusal) return { status: "undetermined", reason: `Lean has no translation of ${error.message}` };
    throw error;
  }
  return checkSource(translated.source, translated.assumptions, options);
}

// A property of models over every input of a schema, stated so that Lean proves it with no proof written by the user.
//  - `relation`: `left` and `right` stand in the relation for every input that keeps `given` (an algebraic law is a relation between two spellings:
//    idempotence is `f(f(x)) == f(x)`, commutativity `f(a, b) == f(b, a)`, associativity, monotonicity is `f(a) <= f(b)` given `a <= b` over two fields,
//    a conditional inverse `g(f(x)) == x` given a rule on `x`).
//  - `fold`: `invariant`, a rule on the accumulator written with `selfTerm`, holds of the result of the fold for every list the schema allows. Lean
//    proves it by induction on the list: it holds of the first value, and each step keeps it for any element the schema allows.
//  - `map`: `every`, a rule on an element (`selfTerm`), holds of every element of the answer of the map, for every list.
export type Property =
  | { readonly kind: "relation"; readonly left: unknown; readonly operator: "==" | "!=" | "<" | "<=" | ">" | ">="; readonly right: unknown; readonly given?: Rule }
  | { readonly kind: "fold"; readonly fold: unknown; readonly invariant: Rule }
  | { readonly kind: "map"; readonly map: unknown; readonly every: Rule };

export type PropertyResult =
  | Checked
  | { readonly status: "refuted"; readonly engine: "chisel"; readonly input: unknown; readonly answers: readonly unknown[] };

const FOLD_INVARIANT = `theorem foldl_invariant (P : Int → Prop) (F : Int → Int → Int) (xs : List Int) (hs : ∀ a x, x ∈ xs → P a → P (F a x)) (init : Int) (h0 : P init) :
    P (List.foldl F init xs) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x t ih =>
    simp only [List.foldl_cons]
    exact ih (fun a y hy => hs a y (List.mem_cons_of_mem _ hy)) _ (hs init x (List.mem_cons_self ..) h0)
`;

// Numbers are compared as integers, as Lean's `Int` has one zero: `multiply(x, 0) == 0` holds at a negative `x` though chisel's `deepEqual` tells -0 from 0.
const ordered = (operator: string, a: unknown, b: unknown): boolean => {
  if (typeof a === "number" && typeof b === "number" && (operator === "==" || operator === "!=")) return (a === b) === (operator === "==");
  if (operator === "==") return deepEqual(a, b);
  if (operator === "!=") return !deepEqual(a, b);
  if (typeof a !== "number" || typeof b !== "number") return true;
  return operator === "<" ? a < b : operator === "<=" ? a <= b : operator === ">" ? a > b : a >= b;
};

export function propertySource(property: Property, schema: ObjectSchema<ObjectShape>): { source: string; assumptions: readonly string[] } {
  const read = new Set<string>();
  const scope: Scope = { names: new Map(), kinds: new Map() };
  const element = (property.kind === "map" ? nodeOf(property.map) : property.kind === "fold" ? nodeOf(property.fold) : undefined);
  if (property.kind === "relation") { fieldsRead(property.left, read); fieldsRead(property.right, read); if (property.given !== undefined) ruleFields(property.given, read, new Set()); }
  else fieldsRead(property.kind === "fold" ? property.fold : property.map, read);
  const { declarations, hypotheses, assumptions, elements } = declare(schema, read, scope);
  const given: string[] = [];
  if (property.kind === "relation" && property.given !== undefined) {
    given.push(`(hg : ${proposition(property.given, scope)})`);
    assumptions.push("the given condition");
  }
  const header = (statement: string) => `theorem property ${[...declarations, ...hypotheses, ...given].join(" ")} :\n    ${statement}`;
  const facts = (list: string) => (elements.get(list) ?? []).map(name => `have _ := ${name} x hx;`).join(" ");
  const finish = (statement: string, proof: string, lemmas = "") => ({ source: `${lemmas}${header(statement)} := by\n  ${proof}\n#print axioms property\n`, assumptions });
  if (property.kind === "relation") {
    const a = expression(property.left, scope);
    const b = expression(property.right, scope);
    return finish(`${a} ${OPERATORS[property.operator]}\n    ${b}`, TACTIC);
  }
  if (property.kind === "fold") {
    if (element?.kind !== "fold") return refuse("a fold property of something that is not a plain fold (a fold whose step is chosen with step() is a choice among folds, which has no induction here)");
    const { step, initial, list } = foldParts(element, scope);
    const invariant = (name: string) => proposition(property.invariant, { names: new Map([["", name]]), kinds: scope.kinds });
    const closing = `(try dsimp only at ha ⊢); (repeat' split) <;> omega`;
    const proof = `exact foldl_invariant (fun a => ${invariant("a")}) ${step} ${list} (by intro a x hx ha; ${facts(list)} ${closing}) ${initial} (by ${TACTIC})`;
    return finish(`${invariant(`(List.foldl ${step} ${initial} ${list})`)}`, proof, FOLD_INVARIANT);
  }
  if (element?.kind !== "map") return refuse("a map property of something that is not a plain map (a map whose step is chosen with step() is a choice among maps)");
  const list = expression(element.values, scope);
  const mapped = expression(property.map, scope);
  const proof = `intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; ${facts(list)} (try dsimp only); (repeat' split) <;> omega`;
  return finish(`∀ y, y ∈ ${mapped} → ${proposition(property.every, { names: new Map([["", "y"]]), kinds: scope.kinds })}`, proof);
}

export async function proveProperty(property: Property, schema: ObjectSchema<ObjectShape>, options: LeanOptions = {}): Promise<PropertyResult> {
  for (const input of sampledInputs(schema, options.candidates)) {
    if (property.kind === "relation") {
      if (property.given !== undefined && !holds(property.given, input)) continue;
      const a = attempt(property.left, input);
      const b = attempt(property.right, input);
      if (a !== undefined && b !== undefined && !ordered(property.operator, a.value, b.value)) return { status: "refuted", engine: "chisel", input, answers: [a.value, b.value] };
    } else {
      const model = property.kind === "fold" ? property.fold : property.map;
      const answer = attempt(model, input);
      if (answer === undefined) continue;
      const broken = property.kind === "fold" ? (holds(property.invariant, answer.value) ? [] : [answer.value])
        : (Array.isArray(answer.value) ? answer.value : []).filter(item => !holds(property.every, item));
      if (broken.length > 0) return { status: "refuted", engine: "chisel", input, answers: broken };
    }
  }
  let translated: ReturnType<typeof propertySource>;
  try { translated = propertySource(property, schema); } catch (error) {
    if (error instanceof Refusal) return { status: "undetermined", reason: `Lean has no translation of ${error.message}` };
    throw error;
  }
  return checkSource(translated.source, translated.assumptions, options);
}
