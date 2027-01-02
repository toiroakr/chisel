import { spawn } from "node:child_process";
import { type Divided, answersOf, builtinOf, dividedOf, runBuiltin } from "./builtin.js";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { fractionOf, isRational } from "./exact.js";
import { interpret, nodeOf } from "./model.js";
import type { ObjectSchema, ObjectShape } from "./schema.js";
import { boolean } from "./schema.js";
import { holds, isDecimal, isTerm, pathsOf, termData } from "./rule.js";
import type { Rule } from "./rule.js";
import { CARRIED, carriedRange, carriedUnits, instantUnit, refusedCalendar } from "./temporal-units.js";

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
  | { readonly status: "proved"; readonly engine: "lean"; readonly axioms: readonly string[]; readonly assumptions: readonly string[]; readonly hypotheses?: readonly string[]; readonly signedZero: "not told apart"; readonly scope: string; readonly source: string }
  | { readonly status: "refuted"; readonly engine: "chisel"; readonly input: unknown; readonly left: unknown; readonly right: unknown }
  | { readonly status: "undetermined"; readonly reason: string; readonly source?: string };

// The schemas are read by their `kind`, as the analyses do, so they are typed loosely here.
interface AnySchema { readonly kind: string; readonly [key: string]: any }

class Refusal extends Error {}

const refuse = (what: string): never => { throw new Refusal(what); };

type Kind = "int" | "decimal" | "rational" | "bool" | "string" | "unit" | "instant" | "time" | "jsDate" | "other";
interface Binding { readonly text: string; readonly schema: AnySchema }
interface Operand { readonly text: string; readonly kind: Kind }
interface Scope {
  readonly input: ObjectSchema<ObjectShape>;
  // The fields of the input the models and the invariants read: each one is a variable of the theorem.
  readonly used: Set<string>;
  // The names a rule or a model gives what it binds (an element, an accumulator, a bound value), with what each stands for.
  readonly locals: Map<string, Binding>;
  // The value an invariant is written on, whose fields its terms read by name; absent in a model, whose terms read the input.
  self?: Binding | undefined;
  counter: number;
  // The models normalise text (`concat`, a string they bind or construct), so `nfc` is a function of the theorem that stands for it.
  nfc: boolean;
  // The same for what JavaScript alone answers of a text (its length, what a regular expression says): a function of the theorem nothing is known of but what `SAID` says, each with its type.
  readonly unseen: Map<string, { readonly args: number; readonly type: string; readonly from: number | undefined; readonly name: string; readonly calls: Map<string, readonly (string | number | boolean | undefined)[]> }>;
  helpers: Set<string>;
  // Every number the models and rules write, as `numerator/denominator`: the places a decimal of a scale is cut between two whole steps.
  readonly constants: Set<string>;
  // What a state or a command must meet after a step is proved, not assumed: an invariant the translation cannot read is then refused, not left out.
  strict?: boolean;
  // What must be there on the way to what a condition reads: a field that may be left out, with the name that stands for what it holds, and the cases of a sum that have a field.
  // The condition is claimed of a value that is there, as `holds` reads it of an absent one.
  through?: ({ readonly name: string; readonly optional: string } | { readonly among: string })[] | undefined;
  // The cases the choices around what is written leave a sum, by the text of its tag.
  readonly left: Map<string, readonly string[]>;
  // The fields that may be left out and that those choices found there, by the text of the optional.
  readonly present: Set<string>;
  // Every one so found anywhere in what is written, which a proof takes apart first.
  readonly asked: Set<string>;
  // The folds written so far that read nothing bound around them, by their text: what an induction on the list can say of each one's answer.
  readonly walks: Map<string, Walk>;
}
interface Walk { readonly step: string; readonly initial: string; readonly list: string; readonly element: AnySchema; readonly output: AnySchema }

const OPERATORS: Readonly<Record<string, string>> = { "<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "=", "!=": "≠" };
const SAFE = 9007199254740991;
const INT64 = ["-9223372036854775808", "9223372036854775807"] as const;

const HELPERS: Readonly<Record<string, string>> = {
  intCut: "theorem int_cut (k f : Int) : (k : Rat) ≤ (f : Rat) ∨ ((f + 1 : Int) : Rat) ≤ (k : Rat) := by\n  rcases (by omega : k ≤ f ∨ f + 1 ≤ k) with h | h\n  · exact Or.inl (Rat.intCast_le_intCast.mpr h)\n  · exact Or.inr (Rat.intCast_le_intCast.mpr h)\n",
  strContains: "def listInfix (p : List Char) : List Char → Bool\n  | [] => p.isPrefixOf []\n  | c :: cs => p.isPrefixOf (c :: cs) || listInfix p cs\ndef strContains (p s : String) : Bool := listInfix p.toList s.toList\n",
};

function fresh(prefix: string, scope: Scope): string { return `${prefix}${scope.counter++}`; }

function variable(field: string): string {
  if (/[»\u0000-\u001f\u007f]/.test(field)) return refuse(`the name ${JSON.stringify(field)} is not one Lean can read`);
  return `«v_${field}»`;
}

function text(value: string): string {
  if (!value.isWellFormed()) return refuse("a string with an unpaired surrogate");
  const escaped = [...value].map(char => {
    const code = char.codePointAt(0)!;
    if (char === "\\") return "\\\\";
    if (char === "\"") return "\\\"";
    if (code < 0x20 || code === 0x7f) return `\\x${code.toString(16).padStart(2, "0")}`;
    return char;
  }).join("");
  return `"${escaped}"`;
}

function integer(value: number | bigint): string {
  if (typeof value === "number" && !Number.isSafeInteger(value)) return refuse(`the number ${value} is not a whole number`);
  return value < 0 ? `(${value})` : `${value}`;
}

// A value of Rat: a decimal and a rational are both the exact fraction they hold.
function fraction(value: number | bigint | { toString(): string }, scope: Scope): string {
  const exact = fractionOf(value as never);
  scope.constants.add(`${exact.numerator}/${exact.denominator}`);
  const numerator = exact.numerator < 0n ? `(${exact.numerator})` : `${exact.numerator}`;
  return exact.denominator === 1n ? `(${numerator} : Rat)` : `((${numerator} : Rat) / ${exact.denominator})`;
}

const NUMERIC: ReadonlySet<Kind> = new Set<Kind>(["int", "decimal", "rational"]);
// What ordering two values reads as one number: a decimal is compared exactly with a whole number, and a rational with a rational only.
function alike(left: Kind, right: Kind): boolean { return left === right || (left === "decimal" && right === "int") || (left === "int" && right === "decimal"); }
const asRat = (operand: Operand): Operand => operand.kind === "int" ? { text: `((${operand.text} : Int) : Rat)`, kind: "decimal" } : operand;

function kindOf(schema: AnySchema): Kind {
  switch (schema.kind) {
    case "integer": case "int64": return "int";
    case "decimal": return "decimal";
    case "rational": return "rational";
    case "boolean": return "bool";
    case "instant": case "time": case "jsDate": return schema.kind;
    case "string": case "rawString": case "enum": return "string";
    case "literal": return schema.value === null ? "unit" : typeof schema.value === "string" ? "string" : typeof schema.value === "number" ? "int" : "bool";
    default: return "other";
  }
}

function fieldsOf(schema: AnySchema): readonly { readonly name: string; readonly schema: AnySchema }[] | undefined {
  if (schema.kind === "object") return Object.entries(schema.shape as Record<string, AnySchema>).map(([name, field]) => ({ name, schema: field }));
  if (schema.kind !== "variants") return undefined;
  const fields: { name: string; schema: AnySchema }[] = [{ name: schema.discriminant, schema: { kind: "enum", values: schema.variantTags } as AnySchema }];
  for (const tag of schema.variantTags as readonly string[]) for (const [name, field] of Object.entries(schema.variants[tag]!.shape as Record<string, AnySchema>)) {
    if (name === schema.discriminant) continue;
    const known = fields.find(item => item.name === name);
    if (known === undefined) fields.push({ name, schema: field });
    else if (tyText(known.schema) !== tyText(field)) return refuse(`the field ${name}, which the cases of a sum declare as different types`);
  }
  return fields;
}

// An object, and a sum as its tag with the fields of every case, is a right-nested pair of its fields in the order the schema lists them.
function tyText(schema: AnySchema): string {
  switch (schema.kind) {
    case "integer": case "int64": return "Int";
    case "decimal": case "rational": return "Rat";
    case "boolean": return "Bool";
    case "instant": case "time": case "jsDate": return "Int";
    case "date": case "datetime": return refuse(refusedCalendar(schema.kind));
    case "string": case "rawString": case "enum": return "String";
    case "literal": return schema.value === null ? "Unit" : kindOf(schema) === "string" ? "String" : kindOf(schema) === "int" ? "Int" : "Bool";
    case "array": return `(List ${tyText(schema.element)})`;
    case "optional": return `(Option ${tyText(schema.schema)})`;
    // The entries in some order: the order is not part of a record, so no rule or model reads it (`==` of two records is refused).
    case "record": return `(List (String × ${tyText(schema.value)}))`;
    case "object": case "variants": {
      const fields = fieldsOf(schema)!;
      return fields.length === 0 ? "Unit" : fields.length === 1 ? tyText(fields[0]!.schema) : `(${fields.map(field => tyText(field.schema)).join(" × ")})`;
    }
    default: return refuse(`a field of kind ${schema.kind}`);
  }
}

function project(expression: string, index: number, count: number): string {
  if (count === 1) return expression;
  return `(${expression})${".2".repeat(index)}${index < count - 1 ? ".1" : ""}`;
}

function bindingAt(path: readonly string[], scope: Scope): Binding {
  const first = path[0];
  let current: Binding;
  let rest = path;
  if (first !== undefined && scope.locals.has(first)) { current = scope.locals.get(first)!; rest = path.slice(1); }
  else if (scope.self !== undefined) current = scope.self;
  else {
    if (first === undefined) return refuse("a place of the input itself");
    const field = scope.input.shape[first] as AnySchema | undefined;
    if (field === undefined) return refuse(`the models read ${first}, which the schema does not have`);
    scope.used.add(first);
    current = { text: variable(first), schema: field };
    rest = path.slice(1);
  }
  const held = (): void => {
    if (current.schema.kind !== "optional") return;
    if (scope.present.has(current.text)) { current = { text: `(${current.text}.getD default)`, schema: current.schema.schema as AnySchema }; return; }
    if (scope.through === undefined) return;
    // A rule reads a place more than once, and asks of it once.
    const asked = scope.through.find(item => "optional" in item && item.optional === current.text) as { readonly name: string } | undefined;
    const name = asked?.name ?? fresh("w", scope);
    if (asked === undefined) scope.through.push({ name, optional: current.text });
    current = { text: name, schema: current.schema.schema as AnySchema };
  };
  for (const key of rest) {
    held();
    const fields = fieldsOf(current.schema);
    if (fields === undefined) return refuse(`the place ${path.join(".")}`);
    const index = fields.findIndex(field => field.name === key);
    if (index < 0) return refuse(`the field ${key}, which the schema does not have`);
    // A field of some cases of a sum stands in the translation of the others too, holding nothing the run reads.
    if (current.schema.kind === "variants" && key !== current.schema.discriminant && scope.through !== undefined) {
      const sum = current.schema, tags = sum.variantTags as readonly string[], left = scope.left.get(project(current.text, 0, fields.length)) ?? tags;
      const having = left.every(tag => Object.hasOwn(sum.variants[tag]!.shape as object, key)) ? tags : tags.filter(tag => Object.hasOwn(sum.variants[tag]!.shape as object, key));
      const among = `(${having.map(tag => `${project(current.text, 0, fields.length)} = ${text(tag)}`).join(" ∨ ")})`;
      if (having.length < tags.length && !scope.through.some(item => "among" in item && item.among === among)) scope.through.push({ among });
      if (having.length < tags.length && having.some(tag => (sum.variants[tag]!.shape as Record<string, AnySchema>)[key]!.kind === "optional") !== having.every(tag => (sum.variants[tag]!.shape as Record<string, AnySchema>)[key]!.kind === "optional")) return refuse(`the field ${key}, which only some cases of a sum may leave out`);
    }
    current = { text: project(current.text, index, fields.length), schema: fields[index]!.schema };
  }
  if (scope.through !== undefined) held();
  return current;
}

function place(path: readonly string[], measure: string, scope: Scope): Operand & { readonly schema: AnySchema } {
  const at = bindingAt(path, scope);
  if (measure === "length") {
    if (at.schema.kind !== "string" && at.schema.kind !== "rawString" && at.schema.kind !== "array" && at.schema.kind !== "record") return refuse(`the length of a ${at.schema.kind}`);
    return { text: `(${at.text}.length : Int)`, kind: "int", schema: at.schema };
  }
  if (measure !== "value") return refuse(`the measure ${measure}`);
  return { text: at.text, kind: kindOf(at.schema), schema: at.schema };
}

// `exact`: text a relation compares is the literal as written, where a comparison reads it as NFC (`startsWith` in `relationHolds` does not normalise).
function operand(value: unknown, scope: Scope, exact = false): Operand {
  if (typeof value === "number" || typeof value === "bigint") { if (Number.isSafeInteger(Number(value))) scope.constants.add(`${value}/1`); return { text: integer(value), kind: "int" }; }
  if (typeof value === "boolean") return { text: String(value), kind: "bool" };
  if (typeof value === "string") return { text: text(exact ? value : value.normalize("NFC")), kind: "string" };
  if (isDecimal(value)) return { text: fraction(value, scope), kind: "decimal" };
  if (isRational(value)) return { text: fraction(value, scope), kind: "rational" };
  const carried = carriedUnits(value);
  if (carried !== undefined) return { text: integer(carried.units), kind: carried.kind };
  if (isTerm(value)) {
    const data = termData(value);
    if (data.kind === "position") return place(data.path, data.measure, scope);
    if (data.kind === "at") return refuse(`the element of ${["$", ...data.list].join(".")} picked by an index, which Lean reads as a List and would need an Option for an index outside it`);
    const placed = data.parts.map(part => ({ coefficient: part.coefficient, at: place(part.path, part.measure, scope) }));
    for (const { at } of placed) if (at.kind !== "int" && at.kind !== "decimal") return refuse(`a sum of ${at.schema.kind} values`);
    const decimal = isDecimal(data.constant) || placed.some(({ at }) => at.kind === "decimal");
    if (!decimal && typeof data.constant !== "number") return refuse("a constant of a sum that is not a number");
    const parts = placed.map(({ coefficient, at }) => `${integer(coefficient)} * ${decimal ? asRat(at).text : at.text}`);
    const constant = decimal ? fraction(data.constant as never, scope) : integer(data.constant as number);
    return { text: `(${[...parts, constant].join(" + ")})`, kind: decimal ? "decimal" : "int" };
  }
  return refuse(`the operand ${typeof value}`);
}

function withLocal<T>(name: string, binding: Binding, scope: Scope, run: () => T): T {
  const before = scope.locals.get(name);
  scope.locals.set(name, binding);
  try { return run(); } finally { if (before === undefined) scope.locals.delete(name); else scope.locals.set(name, before); }
}

function proposition(rule: Rule, scope: Scope): string {
  if (nodeOf(rule) !== undefined) return lawOf(rule, scope);
  if (rule.kind === "and" || rule.kind === "or" || rule.kind === "not") return claimed(rule, scope);
  const outer = scope.through, through: NonNullable<Scope["through"]> = scope.through = [];
  try {
    const written = claimed(rule, scope);
    // Of what is not there a comparison, a relation and `all` hold, and `any` does not.
    const some = rule.kind === "any";
    return through.reduceRight((inner, item) => "among" in item ? `(${item.among} ${some ? "∧" : "→"} ${inner})` : `(${some ? "∃" : "∀"} ${item.name}, ${item.optional} = some ${item.name} ${some ? "∧" : "→"} ${inner})`, written);
  } finally { scope.through = outer; }
}
function claimed(rule: Rule, scope: Scope): string {
  switch (rule.kind) {
    case "compare": {
      // A plain number a decimal is compared with is the exact decimal it is written as (`0.5`), which is no integer.
      const plain = (value: unknown, other: Operand): Operand => typeof value === "number" && other.kind === "decimal" && Number.isFinite(value) ? { text: fraction(value, scope), kind: "decimal" } : operand(value, scope);
      // A literal record with integer/Boolean fields and optional omissions has
      // an exact product/Option representation. Do not coerce other literal
      // shapes or normalize values as that would change deep equality. Zero
      // is refused here: Lean Int does not distinguish 0 from -0.
      const record = (value: unknown, other: unknown): Operand | undefined => {
        if (value === null || typeof value !== "object" || isTerm(value) || nodeOf(value) !== undefined || Object.getPrototypeOf(value) !== Object.prototype || !isTerm(other)) return undefined;
        const data = termData(other);
        if (data.kind !== "position" || data.measure !== "value") return undefined;
        const schema = place(data.path, data.measure, scope).schema;
        if (schema.kind !== "object") return undefined;
        const fields = fieldsOf(schema)!;
        const values = value as Record<string, unknown>;
        if (Reflect.ownKeys(values).some(key => typeof key !== "string" || !Object.prototype.propertyIsEnumerable.call(values, key) || !fields.some(field => field.name === key))) return undefined;
        for (const field of fields) {
          const optional = field.schema.kind === "optional";
          const child = optional ? field.schema.schema as AnySchema : field.schema;
          if (child.kind !== "integer" && child.kind !== "boolean") return undefined;
          if (!Object.hasOwn(values, field.name)) {
            if (!optional) return undefined;
            continue;
          }
          const item = values[field.name];
          if (child.kind === "integer" ? typeof item !== "number" || !Number.isSafeInteger(item) || item === 0 : typeof item !== "boolean") return undefined;
        }
        return { text: constructed(schema, value, scope), kind: "other" };
      };
      const leftRecord = record(rule.left, rule.right), rightRecord = record(rule.right, rule.left);
      let left: Operand, right: Operand;
      if (leftRecord !== undefined) { left = leftRecord; right = operand(rule.right, scope); }
      else if (rightRecord !== undefined) { left = operand(rule.left, scope); right = rightRecord; }
      else if (typeof rule.left === "number" && typeof rule.right !== "number") { right = operand(rule.right, scope); left = plain(rule.left, right); }
      else if (typeof rule.right === "number" && typeof rule.left !== "number") { left = operand(rule.left, scope); right = plain(rule.right, left); }
      else { left = operand(rule.left, scope); right = operand(rule.right, scope); }
      for (const side of [rule.left, rule.right]) if (isTerm(side) && termData(side).kind === "position" && carriesRecord(place((termData(side) as { path: readonly string[] }).path, "value", scope).schema) && (termData(side) as { measure: string }).measure === "value") return refuse("a comparison of a record (the entries have no order, and a list of them has one)");
      if (left.kind === "other" && right.kind === "other" && isTerm(rule.left) && isTerm(rule.right)) {
        const at = (side: unknown) => place((termData(side as never) as { path: readonly string[] }).path, "value", scope).schema;
        const [one, other] = [at(rule.left), at(rule.right)];
        // Two lists whose elements no value is one of both are equal where both are empty, which is how a list written as [] is compared.
        if (one.kind === "array" && other.kind === "array" && (rule.operator === "==" || rule.operator === "!=") && (one.element.kind === "object") !== (other.element.kind === "object") && [one, other].some(list => kindOf(list.element) !== "other")) {
          const empty = `(${left.text} = [] ∧ ${right.text} = [])`;
          return rule.operator === "==" ? empty : `(¬ ${empty})`;
        }
        if (!sameConstructionShape(one, other)) {
          // A value that always has a field equals one that may leave it out where that field is there and the same.
          const turned = fieldwise(one, other, left.text, scope), back = turned === undefined ? fieldwise(other, one, right.text, scope) : undefined;
          if (turned === undefined && back === undefined) return refuse("a comparison of two values whose schema shapes differ");
          if (turned !== undefined) left = { ...left, text: turned }; else right = { ...right, text: back! };
        }
      }
      if (left.kind !== "other" && right.kind !== "other" && !alike(left.kind, right.kind)) return refuse(`a comparison of a ${left.kind} with a ${right.kind}`);
      if (rule.operator !== "==" && rule.operator !== "!=" && !NUMERIC.has(left.kind) && !CARRIED.has(left.kind)) {
        // `compareText` orders NFC code points, as Lean's `String` order does (a string field is held in NFC, an enum or literal declares NFC text); a rawString is kept as written, so its order is not that.
        if (left.kind !== "string") return refuse(`the order of ${left.kind} values`);
        for (const side of [rule.left, rule.right]) {
          if (isTerm(side) && termData(side).kind === "position" && place((termData(side) as { path: readonly string[] }).path, "value", scope).schema.kind === "rawString") {
            return refuse("the order of a rawString (kept as written, which Lean orders by code points and chisel's rules by NFC code points)");
          }
        }
      }
      const [a, b] = left.kind === right.kind ? [left, right] : [asRat(left), asRat(right)];
      return `(${a.text} ${OPERATORS[rule.operator]} ${b.text})`;
    }
    case "and": return rule.rules.length === 0 ? "True" : `(${rule.rules.map(item => proposition(item, scope)).join(" ∧ ")})`;
    case "or": return rule.rules.length === 0 ? "False" : `(${rule.rules.map(item => proposition(item, scope)).join(" ∨ ")})`;
    case "not": return `(¬ ${proposition(rule.rule, scope)})`;
    case "all": case "any": {
      const list = place(termData(rule.of).kind === "position" ? (termData(rule.of) as { path: readonly string[] }).path : refuse("a quantifier over an expression"), "value", scope);
      if (list.schema.kind !== "array") return refuse("a quantifier over something that is not an array");
      const name = fresh("e", scope);
      const body = withLocal(rule.element, { text: name, schema: list.schema.element }, scope, () => proposition(rule.each, scope));
      return rule.kind === "all" ? `(∀ ${name}, ${name} ∈ ${list.text} → ${body})` : `(∃ ${name}, ${name} ∈ ${list.text} ∧ ${body})`;
    }
    case "relation": {
      const subject = operand(rule.subject, scope, true);
      const other = operand(rule.other, scope, true);
      switch (rule.relation) {
        case "startsWith": case "endsWith": case "contains":
          if (subject.kind !== "string" || other.kind !== "string") return refuse(`${rule.relation} of something that is not text`);
          if (rule.relation === "contains") { scope.helpers.add("strContains"); return `(strContains ${other.text} ${subject.text} = true)`; }
          return rule.relation === "startsWith" ? `(String.isPrefixOf ${other.text} ${subject.text} = true)` : `(String.endsWith ${subject.text} ${other.text} = true)`;
        case "includes": {
          const list = place(termData(rule.subject).kind === "position" ? (termData(rule.subject) as { path: readonly string[] }).path : refuse("includes on an expression"), "value", scope);
          if (list.schema.kind !== "array") return refuse("includes on something that is not an array");
          if (kindOf(list.schema.element) !== other.kind) return refuse(`includes of a ${other.kind} in a list of ${list.schema.element.kind} values, which JavaScript does not find alike`);
          return `(${other.text} ∈ ${list.text})`;
        }
        case "hasKey": {
          const keys = place(termData(rule.subject).kind === "position" ? (termData(rule.subject) as { path: readonly string[] }).path : refuse("hasKey on an expression"), "value", scope);
          if (keys.schema.kind === "object" && typeof rule.other === "string") {
            const fields = fieldsOf(keys.schema)!, index = fields.findIndex(field => field.name === rule.other);
            if (index < 0) return "False";
            return fields[index]!.schema.kind === "optional" ? `(${project(keys.text, index, fields.length)}.isSome = true)` : "True";
          }
          if (keys.schema.kind !== "record") return refuse("hasKey on something that is not a record");
          if (other.kind !== "string") return refuse("hasKey of a key that is not text");
          return `(${other.text} ∈ List.map Prod.fst ${keys.text})`;
        }
        default: return refuse(`the relation ${rule.relation}`);
      }
    }
    // What is no rule (a function of values) is not read as one.
    default: return refuse("a condition that is worked out by an expression");
  }
}

type FoldNode = Extract<NonNullable<ReturnType<typeof nodeOf>>, { kind: "fold" }>;

function carriesRecord(schema: AnySchema): boolean {
  switch (schema.kind) {
    case "record": return true;
    case "array": return carriesRecord(schema.element);
    case "optional": return carriesRecord(schema.schema);
    case "object": case "variants": return (fieldsOf(schema) ?? []).some(field => carriesRecord(field.schema));
    default: return false;
  }
}

function containsText(schema: AnySchema): boolean {
  switch (schema.kind) {
    case "string": case "rawString": return true;
    case "array": return containsText(schema.element);
    case "record": return containsText(schema.value);
    case "optional": return containsText(schema.schema);
    case "object": case "variants": return (fieldsOf(schema) ?? []).some(field => containsText(field.schema));
    default: return false;
  }
}

// What `parse` makes of a value a model binds, maps, folds or constructs: text is normalised to NFC, so a bound text is `nfc` of what is computed.
function parsed(schema: AnySchema, value: string, scope: Scope): string {
  tyText(schema);
  if (schema.kind === "string") { scope.nfc = true; return `(nfc ${value})`; }
  if (schema.kind === "rawString") return value;
  if (containsText(schema)) return refuse("text inside a bound or mapped value, which chisel parses to NFC");
  return value;
}

// The list a walk goes through, each element parsed by the walk's element schema.
function walked(node: { readonly values: unknown; readonly element: unknown }, scope: Scope): string {
  return constructed({ kind: "array", element: node.element as AnySchema, invariants: [] }, node.values, scope);
}

// What a value already held to `source` is once `target` parses it. Text inside an object or a list is normalised by the parse, which changes
// nothing where the source holds NFC text, and is not written where it may.
function reparsed(source: AnySchema, target: AnySchema, value: string, scope: Scope): string {
  if (!sameConstructionShape(source, target, kindOf(target) === "other")) return fieldwise(source, target, value, scope) ?? refuse("a copied value whose schema shape differs from its destination");
  tyText(target);
  if (target.kind === "string") { scope.nfc = true; return `(nfc ${value})`; }
  return value;
}

// An object taken where a field it always has may be left out, or where a field it lacks may be: written again, field by field, as is each one of a list.
function fieldwise(source: AnySchema, target: AnySchema, value: string, scope: Scope): string | undefined {
  if (sameConstructionShape(source, target, true)) return value;
  if (target.kind === "optional" && source.kind !== "optional") { const held = fieldwise(source, target.schema, value, scope); return held === undefined ? undefined : `(some ${held})`; }
  if (source.kind === "array" && target.kind === "array") {
    const element = fresh("l", scope), held = fieldwise(source.element, target.element, element, scope);
    return held === undefined ? undefined : `(List.map (fun ${element} => ${held}) ${value})`;
  }
  if (source.kind !== "object" || target.kind !== "object") return undefined;
  const from = fieldsOf(source)!, to = fieldsOf(target)!;
  if (to.length === 0 || from.some(field => !to.some(item => item.name === field.name))) return undefined;
  const parts = to.map(field => {
    const index = from.findIndex(item => item.name === field.name);
    if (index < 0) return field.schema.kind === "optional" ? `(none : ${tyText(field.schema)})` : undefined;
    return fieldwise(from[index]!.schema, field.schema, project(value, index, from.length), scope);
  });
  return parts.includes(undefined) ? undefined : parts.length === 1 ? parts[0] : `(${parts.join(", ")})`;
}

// Whether a text reads no name bound around it: every one of the translation's own names in it is bound in it.
function closed(written: string): boolean {
  const own = new Set([...written.matchAll(/(?:fun ((?:l\d+ ?)+)=>|let (l\d+) :|[∀∃] ([ew]\d+),)/g)].flatMap(([, walked, held, some]) => (walked ?? held ?? some)!.trim().split(" ")));
  return [...written.matchAll(/(?<![\w»])[lew]\d+(?!\w)/g)].every(([name]) => own.has(name));
}

// The step of a fold as a Lean function (its accumulator and element named by the binders inside it), its first value and its list.
function foldParts(node: FoldNode, scope: Scope): { step: string; initial: string; list: string } {
  const list = walked(node, scope);
  const initial = constructed(node.output as AnySchema, node.initial, scope);
  const accumulator = fresh("l", scope);
  const element = fresh("l", scope);
  tyText(node.element as AnySchema);
  const body = withLocal(node.accumulator, { text: accumulator, schema: node.output as AnySchema }, scope, () =>
    withLocal(node.name, { text: element, schema: node.element as AnySchema }, scope, () => constructed(node.output as AnySchema, node.body, scope)));
  return { step: `(fun ${accumulator} ${element} => ${body})`, initial, list };
}

// Product encodings are positional. A term copied into a different record
// shape is not a valid construction merely because Lean sees the same type.
function sameConstructionShape(source: AnySchema, target: AnySchema, copied = false): boolean {
  if (source.kind === "object" && target.kind === "object") {
    const a = fieldsOf(source)!, b = fieldsOf(target)!;
    return a.length === b.length && a.every((field, index) => field.name === b[index]!.name && sameConstructionShape(field.schema, b[index]!.schema, copied));
  }
  if (source.kind === "variants" && target.kind === "variants") {
    return source.discriminant === target.discriminant && source.variantTags.length === target.variantTags.length &&
      source.variantTags.every((tag: string, i: number) => tag === target.variantTags[i] && sameConstructionShape(source.variants[tag], target.variants[tag], copied));
  }
  if (source.kind === "array" && target.kind === "array") return sameConstructionShape(source.element, target.element, copied);
  if (source.kind === "record" && target.kind === "record") return sameConstructionShape(source.value, target.value, copied);
  if (source.kind === "optional" && target.kind === "optional") return sameConstructionShape(source.schema, target.schema, copied);
  // Optional and nested copies bypass parsing; a raw source is not NFC.
  if (copied && source.kind === "rawString" && target.kind !== "rawString") return false;
  if (source.kind === "int64" || target.kind === "int64") return source.kind === target.kind;
  return kindOf(source) !== "other" && kindOf(source) === kindOf(target);
}

// A field that may be left out, taken where a value is: what it holds, where a choice around it found it there.
function there(at: Binding, target: AnySchema, scope: Scope): Binding {
  return at.schema.kind === "optional" && target.kind !== "optional" && scope.present.has(at.text) ? { text: `(${at.text}.getD default)`, schema: at.schema.schema as AnySchema } : at;
}

// Under which cases of the sums on its way a place is there at all.
function casesHaving(path: readonly string[], scope: Scope): string[] {
  const outer = scope.through, through: NonNullable<Scope["through"]> = scope.through = [];
  try { bindingAt(path, scope); } finally { scope.through = outer; }
  return through.flatMap(item => "among" in item ? [item.among] : []);
}

// Whether a place is there whatever the case of a sum on its way, and the fields on it that may be left out are known to be there.
function unguarded(path: readonly string[], scope: Scope): boolean {
  try { bindingAt(path, scope); return casesHaving(path, scope).length === 0; } catch (error) { if (error instanceof Refusal) return false; throw error; }
}

// What is written where a condition holds, or fails: a choice on the tag of a sum leaves it the cases that answer so, whose fields are there, and
// one on whether a field is there says that it is.
function under<T>(condition: Rule, outcome: boolean, scope: Scope, run: () => T): T {
  const undo: (() => void)[] = [];
  const at = (path: readonly string[]): Binding | undefined => {
    if (path.length === 0 || (path.length === 1 && !scope.locals.has(path[0]!) && scope.self === undefined && scope.input.shape[path[0]!] === undefined)) return undefined;
    // What stands behind a field that may be left out says nothing here until that field is found there.
    try { return bindingAt(path, scope); } catch (error) { if (error instanceof Refusal) return undefined; throw error; }
  };
  const learn = (rule: Rule, holds: boolean): void => {
    if (rule.kind === "not") return learn(rule.rule, !holds);
    if (rule.kind === (holds ? "and" : "or")) { for (const part of (rule as { rules: readonly Rule[] }).rules) learn(part, holds); return; }
    if (rule.kind === "relation" && rule.relation === "hasKey" && holds && typeof rule.other === "string") {
      const data = termData(rule.subject);
      if (data.kind !== "position" || data.measure !== "value" || !unguarded([...data.path, rule.other], scope)) return;
      const found = at([...data.path, rule.other]);
      if (found?.schema.kind !== "optional" || scope.present.has(found.text)) return;
      scope.present.add(found.text);
      scope.asked.add(found.text);
      undo.push(() => scope.present.delete(found.text));
      return;
    }
    if (rule.kind !== "compare" || (rule.operator !== "==" && rule.operator !== "!=")) return;
    const [tag, compared] = isTerm(rule.left) ? [rule.left, rule.right] : [rule.right, rule.left];
    if (!isTerm(tag) || typeof compared !== "string") return;
    const data = termData(tag);
    // A comparison with a tag that is not there holds, whichever it names.
    if (data.kind !== "position" || data.measure !== "value" || !unguarded(data.path, scope)) return;
    const sum = at(data.path.slice(0, -1));
    if (sum === undefined || sum.schema.kind !== "variants" || sum.schema.discriminant !== data.path.at(-1)) return;
    const text = project(sum.text, 0, fieldsOf(sum.schema)!.length), before = scope.left.get(text);
    const same = holds === (rule.operator === "==");
    scope.left.set(text, (before ?? sum.schema.variantTags as readonly string[]).filter(item => (item === compared) === same));
    undo.push(() => { if (before === undefined) scope.left.delete(text); else scope.left.set(text, before); });
  };
  learn(condition, outcome);
  try { return run(); } finally { for (const back of undo.reverse()) back(); }
}
// Each side of a choice under what it says, or undefined for a side that leaves a sum no case, which no value its schema takes comes to.
function sides<T>(node: { readonly condition: Rule; readonly yes: unknown; readonly no: unknown }, scope: Scope, write: (value: unknown) => T): readonly [T | undefined, T | undefined] {
  const side = (value: unknown, outcome: boolean) => under(node.condition, outcome, scope, () => [...scope.left.values()].some(cases => cases.length === 0) ? undefined : write(value));
  return [side(node.yes, true), side(node.no, false)];
}
function chosen(node: { readonly condition: Rule; readonly yes: unknown; readonly no: unknown }, scope: Scope, write: (value: unknown) => string): string {
  const condition = proposition(node.condition, scope), [yes, no] = sides(node, scope, write);
  return yes === undefined || no === undefined ? yes ?? no ?? refuse("a choice no side of which can be taken") : `(if ${condition} then ${yes} else ${no})`;
}

function constructed(schema: AnySchema, value: unknown, scope: Scope): string {
  if (schema.kind === "optional" && isTerm(value)) {
    const data = termData(value);
    const having = data.kind === "position" && data.measure === "value" ? casesHaving(data.path, scope) : [];
    // A field of another case is left out of what it is copied to, which takes that.
    if (having.length > 0) return `(if ${having.join(" ∧ ")} then ${copied(schema, value, scope, true)} else (none : ${tyText(schema)}))`;
  }
  return copied(schema, value, scope);
}
// `asked`: what is written stands where the cases that have the field were asked for.
function copied(schema: AnySchema, value: unknown, scope: Scope, asked = false): string {
  const node = nodeOf(value);
  // A choice and a binding hand the schema down to what they answer, which may be a record written out.
  if (node?.kind === "choose") return chosen(node, scope, value => constructed(schema, value, scope));
  if (node?.kind === "bind") return bound(node, scope, () => constructed(schema, node.body, scope));
  if (schema.kind === "optional") {
    if (isTerm(value)) {
      const data = termData(value);
      if (data.kind === "position" && data.measure === "value") {
        const source = bindingAt(data.path, scope).schema;
        if (source.kind === "optional") return sameConstructionShape(source, schema, true) ? expression(value, scope) : refuse("an optional copy whose schema shape differs from its destination");
      }
    }
    return value === undefined ? `(none : ${tyText(schema)})` : `(some ${asked ? copied(schema.schema, value, scope, true) : constructed(schema.schema, value, scope)})`;
  }
  if (isTerm(value)) {
    const data = termData(value);
    if (data.kind === "position" && data.measure === "value" && !asked && casesHaving(data.path, scope).length > 0) return refuse(`the field ${data.path.at(-1)}, which only some cases of a sum have, taken where a value is required`);
    if (data.kind === "position" && data.measure === "value") { const at = there(bindingAt(data.path, scope), schema, scope); return reparsed(at.schema, schema, at.text, scope); }
    return parsed(schema, expression(value, scope), scope);
  }
  if (node?.kind === "fold") return reparsed(node.output as AnySchema, schema, expression(value, scope), scope);
  if (node?.kind === "construct") return reparsed(node.schema as AnySchema, schema, expression(value, scope), scope);
  if (node?.kind === "map") return reparsed({ kind: "array", element: node.output as AnySchema, invariants: [] }, schema, expression(value, scope), scope);
  if (node?.kind === "operation" && node.operator === "append") {
    if (schema.kind !== "array") return refuse(`append where a ${schema.kind} is taken`);
    return `(${constructed(schema, node.left, scope)} ++ [${constructed(schema.element, node.right, scope)}])`;
  }
  if (node !== undefined) return parsed(schema, expression(value, scope), scope);
  switch (schema.kind) {
    case "object": case "variants": {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return refuse("a constructed value that is not a record");
      const fields = fieldsOf(schema)!;
      const record = value as Record<string, unknown>;
      const tag = schema.kind === "variants" ? record[schema.discriminant] : undefined;
      const among = schema.kind === "variants" ? schema.variants[tag as string]?.shape : schema.shape;
      if (schema.kind === "variants" && (typeof tag !== "string" || among === undefined)) return refuse("a constructed sum whose case is not written out");
      // A product must not silently discard keys the runtime rejects. This
      // includes fields of another case of a sum, and an empty object.
      for (const key of Object.keys(record)) {
        if (schema.kind === "variants" && key === schema.discriminant) continue;
        if (!Object.hasOwn(among, key)) return refuse(`a constructed record with unexpected key ${key}`);
      }
      if (fields.length === 0) return "()";
      const parts = fields.map(field => {
        if (schema.kind === "variants" && field.name === schema.discriminant) return text(tag as string);
        if (schema.kind === "variants" && !Object.hasOwn(among, field.name)) return `(default : ${tyText(field.schema)})`;
        return constructed(among?.[field.name] ?? field.schema, record[field.name], scope);
      });
      return parts.length === 1 ? parts[0]! : `(${parts.join(", ")})`;
    }
    case "array":
      if (!Array.isArray(value)) return refuse("a constructed array that is not a list");
      return `([${value.map(item => constructed(schema.element, item, scope)).join(", ")}] : ${tyText(schema)})`;
    case "record": {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return refuse("a constructed record that is not a record");
      const entries = Object.entries(value as Record<string, unknown>).map(([key, entry]) => entry === undefined ? refuse("a record entry written as undefined") : `(${text(key)}, ${constructed(schema.value, entry, scope)})`);
      return `([${entries.join(", ")}] : ${tyText(schema)})`;
    }
    case "string": return typeof value === "string" ? text(value.normalize("NFC")) : refuse("a constructed text that is not a string");
    case "rawString": return typeof value === "string" ? text(value) : refuse("a constructed text that is not a string");
    case "enum": return typeof value === "string" ? text(value) : refuse("a constructed enum that is not a string");
    case "integer": return typeof value === "number" ? integer(value) : refuse("a constructed integer that is not a number");
    case "int64": return typeof value === "bigint" ? integer(value) : refuse("a constructed int64 that is not a bigint");
    case "boolean": return typeof value === "boolean" ? String(value) : refuse("a constructed boolean that is not a boolean");
    case "instant": case "time": case "jsDate": { const units = carriedUnits(value); return units?.kind === schema.kind ? integer(units.units) : refuse(`a constructed ${schema.kind} that is not one`); }
    case "date": case "datetime": return refuse(refusedCalendar(schema.kind));
    case "decimal": return isDecimal(value) || (typeof value === "number" && Number.isFinite(value)) ? fraction(value, scope) : refuse("a constructed decimal that is not a decimal");
    case "rational": return isRational(value) ? fraction(value, scope) : refuse("a constructed rational that is not a rational");
    case "literal": {
      const actual = typeof value === "string" ? value.normalize("NFC") : value;
      if (!Object.is(actual, schema.value) || Object.is(actual, -0)) return refuse("a constructed value that does not match its literal");
      return actual === null ? "()" : operand(actual, scope).text;
    }
    default: return refuse(`a constructed ${schema.kind}`);
  }
}

// A bound value, parsed by its schema, under the name its body reads. A value that is a place, or the answer of a walk, is read where it is,
// so that a proof meets the place itself and the walk it has a fact about; anything else is a `let`.
function bound(node: Extract<NonNullable<ReturnType<typeof nodeOf>>, { kind: "bind" }>, scope: Scope, body: () => string): string {
  const schema = node.schema as AnySchema;
  const value = constructed(schema, node.value, scope);
  const inner = nodeOf(node.value);
  if (isTerm(node.value) && termData(node.value).kind === "position" || inner?.kind === "fold" || inner?.kind === "map") return withLocal(node.name, { text: value, schema }, scope, body);
  const name = fresh("l", scope);
  return withLocal(node.name, { text: name, schema }, scope, () => `(let ${name} : ${tyText(schema)} := ${value}; ${body()})`);
}

// A law worked out by an expression that answers a boolean, as the condition under which it answers true. A run on which such a law throws has
// not kept it, and Lean's functions throw nothing, so an expression that may throw is refused rather than read as one that answers.
function lawOf(value: unknown, scope: Scope): string {
  if (typeof value === "boolean") return value ? "True" : "False";
  if (isTerm(value)) {
    const data = termData(value);
    if (data.kind === "position" && casesHaving(data.path, scope).length > 0) return refuse("a law that answers a field only some cases of a sum have");
    const at = operand(value, scope);
    return at.kind === "bool" ? `(${at.text} = true)` : refuse(`a law that answers a ${at.kind}`);
  }
  const node = nodeOf(value);
  switch (node?.kind) {
    case "choose": {
      const condition = proposition(node.condition, scope), [yes, no] = sides(node, scope, value => lawOf(value, scope));
      if (yes === undefined || no === undefined) return yes ?? no ?? "True";
      return yes === "True" && no === "False" ? condition : yes === "False" && no === "True" ? `(¬ ${condition})` : yes === "True" ? `(${condition} ∨ ${no})` : no === "True" ? `(${condition} → ${yes})` : `((${condition} → ${yes}) ∧ (¬ ${condition} → ${no}))`;
    }
    case "bind": {
      const may = mayThrow(node.value, node.schema as AnySchema, scope);
      if (may !== undefined) return refuse(`a law that may throw: ${may}`);
      return bound(node, scope, () => lawOf(node.body, scope));
    }
    case "fold": {
      const may = mayThrow(value, boolean(), scope);
      if (may !== undefined) return refuse(`a law that may throw: ${may}`);
      return `(${expression(value, scope)} = true)`;
    }
    default: return refuse("a condition that is worked out by an expression");
  }
}

// The sums of a fold's step that only count: a whole number of the accumulator that every step writes as a constant, as another such number, or as
// one of them and a constant. A list holds fewer than 2^32 elements, so what such a number comes to is known without reading the list.
const LONGEST = 2 ** 32;
function countsIn(node: { readonly accumulator: string; readonly output: AnySchema; readonly initial: unknown; readonly body: unknown }): readonly unknown[] {
  const whole = node.output.kind === "integer";
  const fields = whole ? [""] : node.output.kind === "object" ? Object.keys(node.output.shape).filter(key => node.output.shape[key].kind === "integer") : [];
  const at = (value: unknown, key: string): unknown => whole ? value : typeof value === "object" && value !== null && !isTerm(value) && nodeOf(value) === undefined ? (value as Record<string, unknown>)[key] : undefined;
  const readOf = (value: unknown): string | undefined => {
    if (!isTerm(value)) return undefined;
    const data = termData(value);
    return data.kind === "position" && data.measure === "value" && data.path[0] === node.accumulator && data.path.length === (whole ? 1 : 2) ? data.path[1] ?? "" : undefined;
  };
  interface Write { readonly from?: string; readonly by: number; readonly sum?: unknown }
  // What the step writes into one field on each way through it, or undefined where one of them is anything else.
  const writes = (value: unknown, key: string, inField = false): readonly Write[] | undefined => {
    const choice = nodeOf(value);
    if (choice?.kind === "choose") {
      const yes = writes(choice.yes, key, inField), no = writes(choice.no, key, inField);
      return yes === undefined || no === undefined ? undefined : [...yes, ...no];
    }
    if (!inField && !whole) return isTerm(value) && termData(value).kind === "position" && (termData(value) as { path: readonly string[] }).path.join("\0") === node.accumulator ? [{ from: key, by: 0 }] : writes(at(value, key), key, true);
    if (typeof value === "number") return Number.isSafeInteger(value) ? [{ by: Math.abs(value) }] : undefined;
    const from = readOf(value);
    if (from !== undefined) return [{ from, by: 0 }];
    if (choice?.kind !== "operation" || (choice.operator !== "add" && choice.operator !== "subtract")) return undefined;
    const [left, right] = typeof choice.left === "number" && choice.operator === "add" ? [choice.right, choice.left] : [choice.left, choice.right];
    const counter = readOf(left);
    return counter !== undefined && typeof right === "number" && Number.isSafeInteger(right) ? [{ from: counter, by: Math.abs(right), sum: choice }] : undefined;
  };
  let counters = new Map(fields.flatMap(key => { const all = writes(node.body, key); return all !== undefined && Number.isSafeInteger(at(node.initial, key)) ? [[key, all] as const] : []; }));
  for (;;) {
    const left = new Map([...counters].filter(([, all]) => all.every(item => item.from === undefined || counters.has(item.from))));
    if (left.size === counters.size) break;
    counters = left;
  }
  const all = [...counters.values()].flat();
  const start = Math.max(0, ...[...counters.keys()].map(key => Math.abs(at(node.initial, key) as number)), ...all.filter(item => item.from === undefined).map(item => item.by));
  const step = Math.max(0, ...all.filter(item => item.from !== undefined).map(item => item.by));
  return start + step * LONGEST <= Number.MAX_SAFE_INTEGER ? all.flatMap(item => item.sum === undefined ? [] : [item.sum]) : [];
}

// Why a value may be one that `schema` refuses, or may not be worked out at all, or undefined where neither can be.
function mayThrow(value: unknown, schema: AnySchema, scope: Scope, counted: readonly unknown[] = []): string | undefined {
  const held = ownInvariants(schema) ? "it binds a value under a schema with an invariant of its own" : undefined;
  const taken = (source: AnySchema): string | undefined => takes(schema, source) ? undefined : "it binds a value whose schema is wider than the one it is bound under";
  if (isTerm(value)) {
    const data = termData(value);
    if (data.kind === "position" && data.measure === "value") {
      if (casesHaving(data.path, scope).length > 0) return "it binds a field that only some cases of a sum have";
      return taken(there(bindingAt(data.path, scope), schema, scope).schema);
    }
    return data.kind === "position" && data.measure === "length" && schema.kind === "integer" ? held : "it works out a number";
  }
  const node = nodeOf(value);
  const inside = (name: string, held: AnySchema, run: () => string | undefined) => withLocal(name, { text: fresh("m", scope), schema: held }, scope, run);
  if (node !== undefined) switch (node.kind) {
    case "choose": { const [yes, no] = sides(node, scope, value => mayThrow(value, schema, scope, counted)); return yes ?? no; }
    case "bind": return mayThrow(node.value, node.schema as AnySchema, scope, counted) ?? inside(node.name, node.schema as AnySchema, () => mayThrow(node.body, schema, scope, counted));
    case "construct": return mayThrow(node.value, node.schema as AnySchema, scope, counted) ?? taken(node.schema as AnySchema);
    case "fold": case "map": {
      const element = node.element as AnySchema, output = node.output as AnySchema;
      const list = mayThrow(node.values, { kind: "array", element, invariants: [] }, scope, counted);
      if (list !== undefined) return list;
      if (node.kind === "map") return inside(node.name, element, () => mayThrow(node.body, output, scope, counted)) ?? taken({ kind: "array", element: output, invariants: [] });
      return mayThrow(node.initial, output, scope, counted) ?? inside(node.accumulator, output, () => inside(node.name, element, () => mayThrow(node.body, output, scope, [...counted, ...countsIn(node as never)]))) ?? taken(output);
    }
    case "operation":
      if (node.operator === "builtin") return held ?? builtinMayThrow(value, schema, scope, counted);
      if (node.operator === "append" && schema.kind === "array") return held ?? mayThrow(node.left, schema, scope, counted) ?? mayThrow(node.right, schema.element, scope, counted);
      if (schema.kind === "integer" && counted.includes(node)) return held;
      return `it works out ${node.operator}`;
    default: return `it reads a ${node.kind}`;
  }
  // A value written out, whose places stand under the schema's own.
  if (schema.kind === "optional") return value === undefined ? undefined : mayThrow(value, schema.schema, scope, counted);
  if (held !== undefined && typeof value === "object" && value !== null && !isDecimal(value) && !isRational(value)) return held;
  if (schema.kind === "array" && Array.isArray(value)) { for (const item of value) { const may = mayThrow(item, schema.element, scope, counted); if (may !== undefined) return may; } return undefined; }
  if ((schema.kind === "object" || schema.kind === "variants") && typeof value === "object" && value !== null && !Array.isArray(value)) {
    const record = value as Record<string, unknown>;
    const shape = (schema.kind === "object" ? schema.shape : schema.variants[record[schema.discriminant] as string]?.shape) as Record<string, AnySchema> | undefined;
    if (shape === undefined) return "it writes a case the sum does not have";
    if (schema.kind === "variants" && ownInvariants(schema.variants[record[schema.discriminant] as string])) return "it writes a case with an invariant of its own";
    if (Object.keys(record).some(key => !Object.hasOwn(shape, key) && !(schema.kind === "variants" && key === schema.discriminant))) return "it writes a field the schema does not have";
    for (const [key, field] of Object.entries(shape)) { const may = mayThrow(record[key], field, scope, counted); if (may !== undefined) return may; }
    return undefined;
  }
  return (schema as unknown as { parse(value: unknown): { success: boolean } }).parse(value).success ? undefined : "it writes a value the schema refuses";
}

const ownInvariants = (schema: AnySchema): boolean => ((schema as { invariants?: readonly unknown[] }).invariants ?? []).length > 0;

// Whether `target` takes every value of `source`. An invariant is told from another by the schema that holds it alone.
function takes(target: AnySchema, source: AnySchema): boolean {
  if (target === source) return true;
  if (source.kind === "literal") return (target as unknown as { parse(value: unknown): { success: boolean } }).parse(source.value).success;
  if (ownInvariants(target)) return false;
  if (target.kind === "optional") return takes(target.schema, source.kind === "optional" ? source.schema : source);
  const fields = (a: Record<string, AnySchema>, b: Record<string, AnySchema>) => Object.keys(b).every(key => Object.hasOwn(a, key)) && Object.entries(a).every(([key, field]) => Object.hasOwn(b, key) ? takes(field, b[key]!) : field.kind === "optional");
  if (target.kind === "string") return source.kind === "string" || source.kind === "enum";
  if (target.kind !== source.kind) return false;
  switch (target.kind) {
    case "array": return takes(target.element, source.element);
    case "record": return takes(target.value, source.value);
    case "object": return fields(target.shape, source.shape);
    case "variants": return target.discriminant === source.discriminant && (source.variantTags as readonly string[]).every(tag => Object.hasOwn(target.variants, tag) && (target.variants[tag] === source.variants[tag] || (!ownInvariants(target.variants[tag]) && fields(target.variants[tag].shape, source.variants[tag].shape))));
    case "enum": return (source.values as readonly string[]).every(item => (target.values as readonly string[]).includes(item));
    case "literal": return Object.is(target.value, source.value);
    case "decimal": return target.scale === undefined || (source.scale !== undefined && source.scale <= target.scale);
    default: return true;
  }
}

// What the source of a plain machine asked JavaScript itself, which `builtin.ts` calls.
const builtinKind = (node: unknown): Kind => dividedOf(node) !== undefined ? "int" : ({ text: "string", number: "int", truth: "bool" } as const)[answersOf(builtinOf(node)!.name)!] ?? "other";
const LEAN_TYPES: Partial<Record<Kind, string>> = { int: "Int", decimal: "Rat", rational: "Rat", bool: "Bool", string: "String" };
// The least a number of these is: none is past the longest text, which is well within the safe range.
const SAID: Readonly<Record<string, number>> = { "text length": 0, "text indexOf": -1, "text lastIndexOf": -1, "text search": -1 };
// What of a text is again one Lean has: half of a surrogate pair, which the others may leave, is no character of a String there.
const WHOLE = new Set(["text trim", "text trimStart", "text trimEnd", "text toLowerCase", "text toUpperCase", "String", "toFixed"]);

function builtinText(node: unknown, scope: Scope): string {
  const two = dividedOf(node), { name, args } = builtinOf(node)!;
  if (two !== undefined) return dividedText(two, scope);
  const halved = name === "isInteger" ? builtinOf(args[0]) : undefined;
  if (halved?.name === "/") return `(decide (${dividedText({ way: "%", left: halved.args[0], right: halved.args[1], other: halved.other === undefined ? undefined : 1 }, scope)} = 0))`;
  const answer = answersOf(name);
  if (answer === undefined || (answer === "text" && name !== "text +" && !WHOLE.has(name))) return refuse(`${name.replace(/^text /, "")} of ${name.startsWith("text ") ? "a text" : "a value"}, which JavaScript alone works out`);
  const kinds = args.map(arg => typeof arg === "string" ? "String" : typeof arg === "boolean" ? "Bool" : LEAN_TYPES[exprKind(arg, scope)]), given = args.map(arg => typeof arg !== "string" ? expression(arg, scope) : arg.isWellFormed() ? text(arg) : refuse("a text with half of a surrogate pair"));
  if (kinds.includes(undefined)) return refuse(`${name.replace(/^text /, "")} of a value that is no number, text or truth`);
  if (name === "text +") return `(${given.join(" ++ ")})`;
  if (name === "text ===") return `(decide (${given.join(" = ")}))`;
  const spelled = `js_${name.replace(/[^A-Za-z]+/g, word => word === " " ? "_" : [...word].map(one => `_${one.codePointAt(0)!.toString(16)}_`).join(""))}_${kinds.join("_")}`;
  const known = scope.unseen.get(spelled) ?? { args: args.length, type: [...kinds, { text: "String", number: "Int", truth: "Bool" }[answer]].join(" → "), from: SAID[name], name, calls: new Map() };
  scope.unseen.set(spelled, known);
  // An open place is asked of each text written in the machine where its start is claimed (`functionsOf`), so only a call whose other places are constants is kept.
  const written = args.map(arg => typeof arg === "string" || typeof arg === "number" || typeof arg === "boolean" ? arg : undefined);
  if (written.filter(arg => arg === undefined).length <= 1 && written.every((arg, index) => arg !== undefined || kinds[index] === "String")) known.calls.set(JSON.stringify(written.map(arg => arg ?? null)), written);
  return `(${[spelled, ...given].join(" ")})`;
}
// A function that throws of a text written in the machine is no function of every text.
const answered = (name: string, given: readonly unknown[]): unknown => { try { return runBuiltin(name, given); } catch (error) { return refuse(`${name.replace(/^text /, "")}, which throws of what it is asked: ${(error as Error).message}`); } };
// The functions a theorem is claimed for every one of: what is known of each is written beside it, its range and, of the texts given, what JavaScript answers.
function functionsOf(scope: Scope, texts: readonly string[] = []): string[] {
  const written = (value: unknown) => typeof value === "string" ? value.isWellFormed() ? text(value) : undefined : typeof value === "boolean" ? String(value) : Number.isSafeInteger(value) ? integer(value as number) : undefined;
  return [...scope.nfc ? ["(nfc : String → String)"] : [], ...[...scope.unseen].flatMap(([spelled, { args, type, from, name, calls }]) => {
    const each = Array.from({ length: args }, (_, index) => `a${index}`).join(" ");
    const facts = new Set([...calls.values()].flatMap(call => (call.includes(undefined) ? texts : [""]).map(one => call.map(arg => arg ?? one)).flatMap(given => {
      const answer = written(answered(name, given)), asked = given.map(written);
      return answer === undefined || asked.includes(undefined) ? [] : [`${spelled} ${asked.join(" ")} = ${answer}`];
    })));
    return [`(${spelled} : ${type})`, ...from === undefined ? [] : [`(${spelled}_range : ∀ ${each}, ${from} ≤ ${spelled} ${each} ∧ ${spelled} ${each} ≤ ${SAFE})`], ...[...facts].map((fact, index) => `(${spelled}_${index} : ${fact})`)];
  })];
}
// `/` and `%` of Lean leave nothing below nought, so they floor by a divisor above nought; `grind` and `omega` read them of a divisor written as a number.
function dividedText({ way, left, right, other }: Divided, scope: Scope): string {
  if (way === "round") return refuse("Math.round of a quotient, which JavaScript rounds to a double first");
  if (exprKind(left, scope) !== "int" || exprKind(right, scope) !== "int") return refuse("a division of what are not both whole numbers");
  const a = expression(left, scope), b = expression(right, scope);
  if (typeof right === "number" && right !== 0) {
    const by = Math.abs(right), turned = right < 0 && way !== "%" ? `(-${a})` : a, back = `(-((-${turned}) / ${by}))`;
    return way === "%" ? `(if 0 ≤ ${a} then ${a} % ${by} else -((-${a}) % ${by}))` : way === "floor" ? `(${turned} / ${by})` : way === "ceil" ? back : `(if 0 ≤ ${turned} then ${turned} / ${by} else ${back})`;
  }
  const answer = way === "%" ? `(Int.tmod ${a} ${b})` : way === "floor" ? `(Int.fdiv ${a} ${b})` : way === "ceil" ? `(-(Int.fdiv (-${a}) ${b}))` : `(Int.tdiv ${a} ${b})`;
  // A division by nought that nothing stands for throws, which is outside the claim.
  return other === undefined ? answer : `(if ${b} = 0 then ${expression(other, scope)} else ${answer})`;
}
function builtinMayThrow(node: unknown, schema: AnySchema, scope: Scope, counted: readonly unknown[]): string | undefined {
  const { name, args } = builtinOf(node)!, two = dividedOf(node), halved = name === "isInteger" ? builtinOf(args[0]) : undefined;
  if (kindOf(schema) !== builtinKind(node) || schema.kind === "enum" || schema.kind === "literal") return "it binds what JavaScript answers under another schema";
  const divided = two ?? (halved?.name === "/" ? { left: halved.args[0], right: halved.args[1], other: halved.other } : undefined);
  if (divided !== undefined && divided.other === undefined && (typeof divided.right !== "number" || divided.right === 0)) return "it may divide by nought";
  for (const arg of divided === undefined ? args : [divided.left, divided.right]) {
    if (typeof arg !== "object" && typeof arg !== "function") continue;
    const kind = exprKind(arg, scope);
    const may = mayThrow(arg, { kind: kind === "int" ? "integer" : kind === "bool" ? "boolean" : kind, invariants: [] }, scope, counted);
    if (may !== undefined) return may;
  }
  // What is written beside what it is asked of may be refused whatever that is, as the places of toFixed are.
  if (divided === undefined && args.some(arg => typeof arg === "object" || typeof arg === "function")) {
    const kinds = { string: "a", int: 1, bool: true } as Record<string, unknown>, sample = args.map(arg => typeof arg === "object" || typeof arg === "function" ? kinds[exprKind(arg, scope)] : arg);
    if (!sample.includes(undefined)) try { runBuiltin(name, sample); } catch { return "JavaScript throws of what it is asked"; }
  }
  return undefined;
}

// The kind of what an expression answers, where the translation can say without writing it: the kind of its first part for arithmetic, a quotient a rational, a round a decimal.
function exprKind(value: unknown, scope: Scope): Kind {
  if (typeof value === "number" || typeof value === "bigint") return "int";
  if (isDecimal(value)) return "decimal";
  if (isRational(value)) return "rational";
  const carried = carriedUnits(value);
  if (carried !== undefined) return carried.kind;
  if (isTerm(value)) return operand(value, scope).kind;
  const node = nodeOf(value);
  if (node?.kind === "choose") { const yes = exprKind(node.yes, scope); return yes === exprKind(node.no, scope) ? yes : "other"; }
  if (node?.kind === "bind") return withLocal(node.name, { text: "_", schema: node.schema as AnySchema }, scope, () => exprKind(node.body, scope));
  if (node?.kind === "fold") return kindOf(node.output as AnySchema);
  if (node?.kind === "construct") return kindOf(node.schema as AnySchema);
  if (node?.kind === "temporal") return node.operator === "between" ? "other" : exprKind(node.left, scope);
  if (node?.kind === "operation") return node.operator === "quotient" ? "rational" : node.operator === "round" ? "decimal" : node.operator === "concat" ? "string" : node.operator === "builtin" ? builtinKind(value) : exprKind(node.left, scope);
  return "other";
}

function expression(value: unknown, scope: Scope): string {
  if (typeof value === "number" || typeof value === "bigint" || typeof value === "boolean" || typeof value === "string" || isDecimal(value) || isRational(value) || isTerm(value) || carriedUnits(value) !== undefined) return operand(value, scope).text;
  if (Array.isArray(value)) return `[${value.map(item => expression(item, scope)).join(", ")}]`;
  const node = nodeOf(value);
  if (node === undefined) return refuse("a value that is not a number, a place or a model node");
  switch (node.kind) {
    case "choose": return chosen(node, scope, value => expression(value, scope));
    case "operation": {
      if (node.operator === "builtin") return builtinText(value, scope);
      if (node.operator === "concat") { scope.nfc = true; return `(nfc (${expression(node.left, scope)} ++ ${expression(node.right, scope)}))`; }
      // A quotient answers an exact fraction, and chisel reads a whole number, a decimal or a rational into it; Lean's division by zero is 0 where chisel throws, which is outside the claim.
      if (node.operator === "quotient") return `(((${expression(node.left, scope)}) : Rat) / ((${expression(node.right, scope)}) : Rat))`;
      if (node.operator === "divide") {
        const kind = exprKind(node.left, scope);
        if ((kind !== "decimal" && kind !== "rational") || exprKind(node.right, scope) !== kind) return refuse("divide of values that are not both decimals or both rationals (a number divides as a float)");
        return `(${expression(node.left, scope)} / ${expression(node.right, scope)})`;
      }
      const symbol = ({ add: "+", subtract: "-", multiply: "*" } as Record<string, string | undefined>)[node.operator];
      if (symbol === undefined) return refuse(`the operation ${node.operator}`);
      return `(${expression(node.left, scope)} ${symbol} ${expression(node.right, scope)})`;
    }
    case "temporal": {
      // Only an instant moves by an exact whole number of nanoseconds: a time of day wraps at midnight and a date or date-time is not carried.
      // `between` counts whole units toward zero, which is not what a carried number's division says without a proof of each sign.
      if (node.operator === "between") return refuse("between of temporal values (it counts whole units toward zero)");
      const left = expression(node.left, scope);
      if (exprKind(node.left, scope) !== "instant") return refuse(`${node.operator} of a ${exprKind(node.left, scope)}, which is not carried as an exact count of units`);
      const length = instantUnit(node.unit);
      if (length === undefined) return refuse(`${node.operator} of an instant by ${node.unit}, which has no fixed length in nanoseconds`);
      return `(${left} ${node.operator === "plus" ? "+" : "-"} ${expression(node.right, scope)} * ${integer(length)})`;
    }
    case "bind": return bound(node, scope, () => expression(node.body, scope));
    case "map": {
      const list = walked(node, scope);
      const name = fresh("l", scope);
      tyText(node.element as AnySchema);
      return withLocal(node.name, { text: name, schema: node.element as AnySchema }, scope, () =>
        `(List.map (fun ${name} => ${constructed(node.output as AnySchema, node.body, scope)}) ${list})`);
    }
    case "fold": {
      const { step, initial, list } = foldParts(node, scope);
      const written = `(List.foldl ${step} ${initial} ${list})`;
      if (closed(written)) scope.walks.set(written, { step, initial, list, element: node.element as AnySchema, output: node.output as AnySchema });
      return written;
    }
    case "construct": return constructed(node.schema as AnySchema, node.value, scope);
    default: return refuse(`the node ${node.kind}`);
  }
}

// `over`: the list whose every element the fact speaks of; `guards`: how many case conditions it is conditional on (it is then an implication to apply to proofs of them).
interface Hypothesis { readonly prop: string; readonly label: string; readonly nfc?: true; readonly over?: string; readonly guards?: number }

function rangeOf(value: string, low: string, high: string): string { return `(${low} ≤ ${value} ∧ ${value} ≤ ${high})`; }

// What the schema promises of a value, written for the Lean term `value`. An invariant the translation cannot read is left out, which
// only makes the theorem stronger.
function promises(schema: AnySchema, value: string, label: string, scope: Scope): Hypothesis[] {
  const out: Hypothesis[] = [];
  const add = (prop: string, extra: Partial<Hypothesis> = {}, as = label) => out.push({ prop, label: as, ...extra });
  const before = scope.self;
  scope.self = { text: value, schema };
  try {
    for (const rule of (schema as { invariants?: readonly Rule[] }).invariants ?? []) {
      try { add(proposition(rule, scope), {}, `${label}: invariant`); } catch (error) {
        // A record's rule is refused, not left out: what a state must meet after a step is these promises, and a record has no weaker reading.
        if (!(error instanceof Refusal) || schema.kind === "record" || scope.strict === true) throw error;
      }
    }
  } finally { scope.self = before; }
  switch (schema.kind) {
    case "integer": add(rangeOf(value, `(-${SAFE})`, `${SAFE}`), {}, `${label}: safe integer`); break;
    case "int64": add(rangeOf(value, `(${INT64[0]})`, INT64[1]), {}, `${label}: int64`); break;
    case "instant": case "time": case "jsDate": add(rangeOf(value, integer(carriedRange[schema.kind][0]), integer(carriedRange[schema.kind][1])), {}, `${label}: ${schema.kind}`); break;
    case "decimal":
      if (schema.scale !== undefined) add(`(∃ k : Int, ${value} = (k : Rat) / ${10n ** BigInt(schema.scale)})`, {}, `${label}: at most ${schema.scale} decimal places`);
      break;
    case "string": add(`(nfc ${value} = ${value})`, { nfc: true }, `${label}: NFC text`); break;
    case "enum": add(`(${(schema.values as readonly string[]).map(item => `${value} = ${text(item)}`).join(" ∨ ")})`, {}, `${label}: enum`); break;
    case "literal": add(`(${value} = ${schema.value === null ? "()" : operand(schema.value, scope).text})`, {}, `${label}: literal`); break;
    case "array": {
      const name = fresh("e", scope);
      for (const inner of promises(schema.element, name, `${label}[]`, scope)) out.push({ ...inner, prop: `(∀ ${name}, ${name} ∈ ${value} → ${inner.prop})`, over: value });
      break;
    }
    case "record": {
      const name = fresh("e", scope);
      for (const inner of promises(schema.value, `${name}.2`, `${label}{}`, scope)) out.push({ ...inner, prop: `(∀ ${name}, ${name} ∈ ${value} → ${inner.prop})` });
      break;
    }
    case "optional": {
      const name = fresh("e", scope);
      for (const inner of promises(schema.schema, name, label, scope)) out.push({ ...inner, prop: `(∀ ${name}, ${value} = some ${name} → ${inner.prop})` });
      break;
    }
    case "object": {
      const fields = fieldsOf(schema)!;
      fields.forEach((field, index) => out.push(...promises(field.schema, project(value, index, fields.length), `${label}.${field.name}`, scope)));
      break;
    }
    case "variants": {
      const fields = fieldsOf(schema)!;
      const tag = project(value, 0, fields.length);
      add(`(${(schema.variantTags as readonly string[]).map(item => `${tag} = ${text(item)}`).join(" ∨ ")})`, {}, `${label}: case`);
      for (const item of schema.variantTags as readonly string[]) {
        const guard = `${tag} = ${text(item)}`;
        const among = schema.variants[item]!;
        const viewed = scope.self;
        scope.self = { text: value, schema };
        try {
          for (const rule of (among as { invariants?: readonly Rule[] }).invariants ?? []) {
            try { add(`(${guard} → ${proposition(rule, scope)})`, {}, `${label}@${item}: invariant`); } catch (error) { if (!(error instanceof Refusal) || scope.strict === true) throw error; }
          }
        } finally { scope.self = viewed; }
        for (const [name, field] of Object.entries(among.shape as Record<string, AnySchema>)) {
          const index = fields.findIndex(entry => entry.name === name);
          if (index < 0 || name === schema.discriminant) continue;
          for (const inner of promises(field, project(value, index, fields.length), `${label}@${item}.${name}`, scope)) add(`(${guard} → ${inner.prop})`, { ...(inner.nfc === undefined ? {} : { nfc: inner.nfc }), ...(inner.over === undefined ? {} : { over: inner.over, guards: (inner.guards ?? 0) + 1 }) }, inner.label);
        }
      }
      break;
    }
    default: break;
  }
  return out;
}

// The top-level fields a value reads: the first step of every place that is not a name the value itself binds.
function ruleRoots(rule: Rule, into: Set<string>, locals: ReadonlySet<string>): void {
  switch (rule.kind) {
    case "compare": rootsRead(rule.left, into, locals); rootsRead(rule.right, into, locals); break;
    case "and": case "or": for (const item of rule.rules) ruleRoots(item, into, locals); break;
    case "not": ruleRoots(rule.rule, into, locals); break;
    case "all": case "any": rootsRead(rule.of, into, locals); ruleRoots(rule.each, into, new Set([...locals, rule.element])); break;
    case "relation": rootsRead(rule.subject, into, locals); rootsRead(rule.other, into, locals); break;
  }
}

function rootsRead(value: unknown, into: Set<string>, locals: ReadonlySet<string> = new Set()): void {
  if (isTerm(value)) {
    const data = termData(value);
    for (const path of pathsOf(data)) if (path.length > 0 && !locals.has(path[0]!)) into.add(path[0]!);
    return;
  }
  const node = nodeOf(value);
  if (node === undefined) {
    if (Array.isArray(value)) for (const item of value) rootsRead(item, into, locals);
    else if (typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype) for (const item of Object.values(value)) rootsRead(item, into, locals);
    return;
  }
  switch (node.kind) {
    case "choose": ruleRoots(node.condition, into, locals); rootsRead(node.yes, into, locals); rootsRead(node.no, into, locals); break;
    case "operation": case "temporal": rootsRead(node.left, into, locals); rootsRead(node.right, into, locals); break;
    case "bind": rootsRead(node.value, into, locals); rootsRead(node.body, into, new Set([...locals, node.name])); break;
    case "map": rootsRead(node.values, into, locals); rootsRead(node.body, into, new Set([...locals, node.name])); break;
    case "fold": rootsRead(node.values, into, locals); rootsRead(node.initial, into, locals); rootsRead(node.body, into, new Set([...locals, node.name, node.accumulator])); break;
    case "construct": rootsRead(node.value, into, locals); break;
    default: break;
  }
}

// Whether two records of several fields are equal is worked out field by field, which takes Lean more steps than it allows by default.
const SYNTHESIS = "set_option synthInstance.maxHeartbeats 200000\nset_option synthInstance.maxSize 1000\n";
const TACTIC = "first | ((repeat' split) <;> omega) | (simp; done) | grind | ((repeat' split) <;> simp_all)";

// What a proof claims. The models are held to run: where one throws (an integer past the safe range, a value a bound schema or a construct refuses) the input is not covered.
const SCOPE = "equal wherever both models answer, with integers exact; an input on which a model throws is outside the claim";

const FOLD_CONGRUENCE = `theorem foldl_congr_on {α β : Type} (F G : β → α → β) (xs : List α) (hf : ∀ a x, x ∈ xs → F a x = G a x) (init : β) :
    List.foldl F init xs = List.foldl G init xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [hf init x (List.mem_cons_self ..)]
    exact ih (fun a y hy => hf a y (List.mem_cons_of_mem _ hy)) _
`;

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

function newScope(schema: ObjectSchema<ObjectShape>): Scope {
  return { input: schema, used: new Set(), locals: new Map(), counter: 0, nfc: false, unseen: new Map(), helpers: new Set(), constants: new Set(), walks: new Map(), left: new Map(), present: new Set(), asked: new Set() };
}

interface Assembled { readonly binders: string; readonly named: readonly (Hypothesis & { readonly name: string })[]; readonly preamble: string; readonly unpack: string; readonly assumptions: string[] }

// The fields the models read become the variables of the theorem, and what the schema promises of them its hypotheses. An invariant of the
// input that reads a field the models do not is left out, which only makes the theorem stronger.
function assemble(schema: ObjectSchema<ObjectShape>, scope: Scope, extra: readonly Hypothesis[] = []): Assembled {
  const declarations: string[] = [];
  const hypotheses: Hypothesis[] = [];
  for (const field of [...scope.used]) {
    const fieldSchema = schema.shape[field] as AnySchema;
    declarations.push(`(${variable(field)} : ${tyText(fieldSchema)})`);
    hypotheses.push(...promises(fieldSchema, variable(field), field, scope));
  }
  for (const rule of schema.invariants ?? []) {
    const read = new Set<string>();
    ruleRoots(rule, read, new Set());
    if ([...read].every(field => scope.used.has(field))) {
      try { hypotheses.push({ prop: proposition(rule, scope), label: "the invariants of the input" }); } catch (error) { if (!(error instanceof Refusal)) throw error; }
    }
  }
  hypotheses.push(...extra);
  const named = hypotheses.filter(item => item.nfc === undefined || scope.nfc).map((item, index) => ({ ...item, name: `h${index}` }));
  declarations.push(...functionsOf(scope));
  const binders = [...declarations, ...named.map(item => `(${item.name} : ${item.prop})`)].join(" ");
  // A decimal of a scale is a whole number of steps: the proof names that number, and cuts it at each written constant (a bound on the
  // number of steps is a bound on it), on each pair's sum and difference, since the arithmetic over Rat cannot see that nothing lies between two steps.
  const grids = named.filter(item => item.prop.startsWith("(∃ k : Int,")).map(item => ({ name: item.name, scale: BigInt(/ \/ (\d+)\)$/.exec(item.prop)![1]!) }));
  const lines = grids.map(item => `obtain ⟨g_${item.name}, _⟩ := ${item.name}`);
  const cut = (form: string, scale: bigint) => [...scope.constants].flatMap(constant => {
    const [n, d] = constant.split("/").map(BigInt) as [bigint, bigint];
    const scaled = n * scale;
    const floor = scaled >= 0n ? scaled / d : -((-scaled + d - 1n) / d);
    return [floor, floor - 1n].map(step => `have _ := int_cut ${form} ${step < 0n ? `(${step})` : step}`);
  });
  for (const group of new Set(grids.map(item => item.scale))) {
    const same = grids.filter(item => item.scale === group).map(item => `g_${item.name}`);
    for (const [index, one] of same.entries()) {
      lines.push(...cut(one, group));
      for (const other of same.slice(index + 1)) lines.push(...cut(`(${one} + ${other})`, group), ...cut(`(${one} - ${other})`, group));
    }
  }
  if (grids.length > 0) scope.helpers.add("intCut");
  const unpack = lines.slice(0, 400).map(line => `${line}\n  `).join("");
  return { binders, named, preamble: [...scope.helpers].map(name => HELPERS[name]).join(""), unpack, assumptions: named.map(item => item.label) };
}

// What the hypotheses about the elements of `list` say of one element `x` of it, for the step of an induction.
function factsOver(named: readonly (Hypothesis & { readonly name: string })[], list: string): string {
  return named.filter(item => item.over === list).map(item => {
    const guards = Array.from({ length: item.guards ?? 0 }, (_, index) => `hg${index}`);
    return guards.length === 0 ? `have _ := ${item.name} x hx;` : `have _ := fun ${guards.join(" ")} => ${item.name} ${guards.join(" ")} x hx;`;
  }).join(" ");
}

const FOLD_LENGTH = `theorem foldl_length {α β : Type} (m : β → Nat) (F : β → α → β) (xs : List α) (hs : ∀ a x, m (F a x) ≤ m a + 1) (init : β) :
    m (List.foldl F init xs) ≤ m init + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (F init x)
    have h2 := hs init x
    omega
`;

// The lists a value holds outside any other list, an optional or a sum, each as its place in the value.
function listsIn(schema: AnySchema, value: string): readonly { readonly text: string; readonly element: AnySchema }[] {
  if (schema.kind === "array") return [{ text: value, element: schema.element }];
  if (schema.kind !== "object") return [];
  const fields = fieldsOf(schema)!;
  return fields.flatMap((field, index) => listsIn(field.schema, project(value, index, fields.length)));
}

// What an induction on its list can say of the answer of each fold a statement holds: what its schema promises, and, of each list in it, that it is no
// longer than what the fold was handed and holds only elements it was handed. Each is proved before the statement, by Lean like anything else,
// and left out where it does not close.
function walkFacts(scope: Scope, named: readonly (Hypothesis & { readonly name: string })[]): { readonly lemmas: string; readonly facts: string; readonly names: readonly string[] } {
  const lines: string[] = [];
  const have = () => `have f${lines.length} :=`;
  // A step is about one element, and what is known of everything else only slows the search.
  const forget = named.length === 0 ? "" : `clear ${named.map(item => item.name).join(" ")}; `;
  for (const [written, walk] of [...scope.walks]) {
    const fact = (at: (value: string) => string) => lines.push(`first | (${have()} foldl_invariant (fun a => ${at("a")}) ${walk.step} ${walk.list} (by intro a x hx ha; ${factsOver(named, walk.list)} ${forget}(try dsimp only at ha ⊢); ${WALK_TACTIC}) ${walk.initial} (by ${forget}${WALK_TACTIC})) | skip`);
    const all = (value: string) => promises(walk.output, value, "", scope).filter(item => item.nfc === undefined || scope.nfc).map(item => item.prop);
    if (all("a").length > 0) fact(value => all(value).join(" ∧ "));
    const element = tyText(walk.element);
    for (const [index, list] of listsIn(walk.output, "a").entries()) {
      const at = (value: string) => listsIn(walk.output, value)[index]!.text;
      lines.push(`first | (${have()} foldl_length (fun a => ${at("a")}.length) ${walk.step} ${walk.list} (by ${forget}intro a x; (try dsimp only); ${WALK_TACTIC}) ${walk.initial}) | skip`);
      if (tyText(list.element) === element) fact(value => `∀ e, e ∈ ${at(value)} → e ∈ ${walk.list}`);
    }
  }
  return lines.length === 0 ? { lemmas: "", facts: "", names: [] } : { names: lines.map((_, index) => `f${index}`), lemmas: `${FOLD_INVARIANT}${FOLD_LENGTH}`, facts: lines.map(line => `${line}\n  `).join("") };
}
const WALK_TACTIC = "first | ((repeat' split) <;> grind) | grind";

interface Goal { readonly statement: string; readonly proof: (facts: (list: string) => string) => string; readonly folded: boolean }

// One equality of two answers and how to prove it: two folds over one list from one start by what their steps do to each element, anything else by cases.
function goalOf(left: unknown, right: unknown, scope: Scope): Goal {
  const l = nodeOf(left);
  const r = nodeOf(right);
  if (l?.kind === "fold" && r?.kind === "fold") {
    const a = foldParts(l, scope);
    const b = foldParts(r, scope);
    if (a.initial === b.initial && a.list === b.list) {
      return {
        statement: `(List.foldl ${a.step} ${a.initial} ${a.list}) =\n    (List.foldl ${b.step} ${b.initial} ${b.list})`,
        proof: facts => `exact foldl_congr_on _ _ ${a.list} (by intro a x hx; ${facts(a.list)} (try dsimp only); ${TACTIC}) ${a.initial}`,
        folded: true,
      };
    }
  }
  return { statement: `${expression(left, scope)} =\n    ${expression(right, scope)}`, proof: () => TACTIC, folded: false };
}

// The statement that two models answer alike for every input the schema allows, in Lean.
export function equivalenceSource(left: unknown, right: unknown, schema: ObjectSchema<ObjectShape>): { source: string; assumptions: readonly string[]; hypotheses: readonly string[] } {
  const scope = newScope(schema);
  const goals = leafPairs(left, right).map(([x, y]) => goalOf(x, y, scope));
  const { binders, named, preamble, unpack, assumptions } = assemble(schema, scope);
  const facts = (list: string) => factsOver(named, list);
  const statement = goals.length === 0 ? "True" : goals.map(goal => goals.length === 1 ? goal.statement : `(${goal.statement})`).join(" ∧\n    ");
  const proof = goals.length === 0 ? "trivial"
    : goals.length === 1 ? goals[0]!.proof(facts)
    : `refine ⟨${goals.map(() => "?_").join(", ")}⟩\n${goals.map(goal => `  · ${goal.proof(facts)}`).join("\n")}`;
  const lemmas = goals.some(goal => goal.folded) ? FOLD_CONGRUENCE : "";
  return { source: `${SYNTHESIS}${lemmas}${preamble}theorem equivalent ${binders} :\n    ${statement} := by\n  ${unpack}${proof}\n#print axioms equivalent\n`, assumptions, hypotheses: named.map(item => item.prop) };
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
async function checkSource(source: string, assumptions: readonly string[], options: LeanOptions, hypotheses: readonly string[] = []): Promise<Checked> {
  const result = await run(options.lean ?? process.env.CHISEL_LEAN ?? "lean", source, options.timeoutMs ?? 60000);
  if (result.missing) return { status: "undetermined", reason: "no lean executable was found (set options.lean or CHISEL_LEAN)", source };
  if (result.code === null) return { status: "undetermined", reason: `lean did not finish: ${result.output.trim().slice(0, 300)}`, source };
  if (result.code !== 0) {
    // A standalone proof can emit many library warnings before the first failing obligation.
    const error = result.output.search(/^.*?: error(?:\(|:)/m);
    const message = result.output.slice(Math.max(0, error)).trim().slice(0, 600);
    return { status: "undetermined", reason: `lean did not prove it: ${message}`, source };
  }
  const axioms = /depends on axioms: \[([^\]]*)\]/.exec(result.output)?.[1]?.split(",").map(name => name.trim()).filter(Boolean)
    ?? (/does not depend on any axioms/.test(result.output) ? [] : undefined);
  if (axioms === undefined || axioms.includes("sorryAx")) return { status: "undetermined", reason: `lean accepted it with ${axioms === undefined ? "an unreadable axiom list" : "sorry"}`, source };
  return { status: "proved", engine: "lean", axioms, assumptions, hypotheses, signedZero: "not told apart", scope: SCOPE, source };
}

// The inputs of the schema chisel tries before asking Lean, each also with its zeros as -0.
// The constants the models write are among the values tried, with their neighbours: a bound written as 0.5 is told from 0.52 only by 0.51.
function constantsIn(value: unknown, seen = new WeakSet<object>()): unknown[] {
  if (typeof value === "number" || typeof value === "bigint" || typeof value === "string" || isDecimal(value) || isRational(value)) return [value];
  if (isTerm(value)) { const data = termData(value); return data.kind === "linear" ? [data.constant] : []; }
  if (typeof value !== "object" || value === null || seen.has(value)) return [];
  seen.add(value);
  return Object.values(nodeOf(value) ?? value).flatMap(item => constantsIn(item, seen));
}

const sampledInputs = (schema: ObjectSchema<ObjectShape>, limit: number | undefined, models: readonly unknown[] = []): unknown[] =>
  domainOf(schema, limit ?? 256, constantsIn(models)).values.flatMap(value => [value, negativeZeros(value)]);

const attempt = (model: unknown, input: unknown): { readonly value: unknown } | undefined => { try { return { value: interpret(model, input) }; } catch { return undefined; } };

// Whether two models answer alike for every input of `schema`. Chisel runs the models on the inputs it enumerates first (a difference
// is `refuted`, with the input); otherwise Lean is asked, and anything it does not settle is `undetermined`.
export async function proveEquivalent(left: unknown, right: unknown, schema: ObjectSchema<ObjectShape>, options: LeanOptions = {}): Promise<LeanProofResult> {
  for (const input of sampledInputs(schema, options.candidates, [left, right])) {
    const a = attempt(left, input);
    const b = attempt(right, input);
    if (a !== undefined && b !== undefined && !deepEqual(a.value, b.value)) return { status: "refuted", engine: "chisel", input, left: a.value, right: b.value };
  }
  let translated: ReturnType<typeof equivalenceSource>;
  try { translated = equivalenceSource(left, right, schema); } catch (error) {
    if (error instanceof Refusal) return { status: "undetermined", reason: `Lean has no translation of ${error.message}` };
    throw error;
  }
  return checkSource(translated.source, translated.assumptions, options, translated.hypotheses);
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

const FOLD_INVARIANT = `theorem foldl_invariant {α β : Type} (P : β → Prop) (F : β → α → β) (xs : List α) (hs : ∀ a x, x ∈ xs → P a → P (F a x)) (init : β) (h0 : P init) :
    P (List.foldl F init xs) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons x t ih =>
    simp only [List.foldl_cons]
    exact ih (fun a y hy => hs a y (List.mem_cons_of_mem _ hy)) _ (hs init x (List.mem_cons_self ..) h0)
`;

// Numbers are compared as integers, as Lean's `Int` has one zero: `multiply(x, 0) == 0` holds at a negative `x` though chisel's `deepEqual` tells -0 from 0.
const exact = (value: unknown): value is number | bigint => typeof value === "bigint" || (typeof value === "number" && Number.isFinite(value));
const ordered = (operator: string, a: unknown, b: unknown): boolean => {
  // A decimal and a rational are the exact fraction they hold in Lean, so they are told apart or alike by that value (`1.0` and `1.00` are one), not by their digits.
  const fractional = (value: unknown) => isDecimal(value) || isRational(value);
  if ((fractional(a) || fractional(b)) && (fractional(a) || exact(a)) && (fractional(b) || exact(b)) && (!isRational(a) || isRational(b)) && (!isRational(b) || isRational(a))) {
    const order = fractionOf(a as never).comparedTo(fractionOf(b as never));
    return operator === "==" ? order === 0 : operator === "!=" ? order !== 0 : operator === "<" ? order < 0 : operator === "<=" ? order <= 0 : operator === ">" ? order > 0 : order >= 0;
  }
  if (typeof a === "number" && typeof b === "number" && (operator === "==" || operator === "!=")) return (a === b) === (operator === "==");
  if (operator === "==") return deepEqual(a, b);
  if (operator === "!=") return !deepEqual(a, b);
  if (typeof a !== "number" || typeof b !== "number") return true;
  return operator === "<" ? a < b : operator === "<=" ? a <= b : operator === ">" ? a > b : a >= b;
};

function withSelf<T>(binding: Binding, scope: Scope, run: () => T): T {
  const before = scope.self;
  scope.self = binding;
  try { return run(); } finally { scope.self = before; }
}

export function propertySource(property: Property, schema: ObjectSchema<ObjectShape>): { source: string; assumptions: readonly string[]; hypotheses: readonly string[] } {
  const scope = newScope(schema);
  const element = (property.kind === "map" ? nodeOf(property.map) : property.kind === "fold" ? nodeOf(property.fold) : undefined);
  const extra: Hypothesis[] = [];
  let statement: string;
  let proof: (facts: (list: string) => string) => string;
  let lemmas = "";
  if (property.kind === "relation") {
    if (property.given !== undefined) extra.push({ prop: proposition(property.given, scope), label: "the given condition" });
    const ordering = property.operator !== "==" && property.operator !== "!=";
    const kinds = [exprKind(property.left, scope), exprKind(property.right, scope)] as const;
    if (ordering && kinds.includes("string")) return refuse("the order of string values in a relation property");
    // JavaScript compares a rational with a rational only, so a mixed pair is no claim Lean may settle.
    if (kinds.includes("rational") && kinds[0] !== kinds[1]) return refuse(`a relation between a ${kinds[0]} and a ${kinds[1]}, of which a rational is compared with a rational only`);
    const rat = kinds.some(kind => kind === "decimal" || kind === "rational");
    // A plain number a decimal is compared with is the exact decimal it is written as, which may be no integer.
    const text = (value: unknown, other: Kind) => other === "decimal" && typeof value === "number" && Number.isFinite(value) ? fraction(value, scope) : expression(value, scope);
    const side = (value: unknown, other: Kind) => ordering ? `(${text(value, other)} : ${rat ? "Rat" : "Int"})` : text(value, other);
    statement = `${side(property.left, kinds[1])} ${OPERATORS[property.operator]}\n    ${side(property.right, kinds[0])}`;
    proof = () => TACTIC;
  } else if (property.kind === "fold") {
    if (element?.kind !== "fold") return refuse("a fold property of something that is not a plain fold (a fold whose step is chosen with step() is a choice among folds, which has no induction here)");
    const { step, initial, list } = foldParts(element, scope);
    const output = element.output as AnySchema;
    const invariant = (value: string) => withSelf({ text: value, schema: output }, scope, () => proposition(property.invariant, scope));
    statement = invariant(`(List.foldl ${step} ${initial} ${list})`);
    proof = facts => `exact foldl_invariant (fun a => ${invariant("a")}) ${step} ${list} (by intro a x hx ha; ${facts(list)} (try dsimp only at ha ⊢); ${TACTIC}) ${initial} (by ${TACTIC})`;
    lemmas = FOLD_INVARIANT;
  } else {
    if (element?.kind !== "map") return refuse("a map property of something that is not a plain map (a map whose step is chosen with step() is a choice among maps)");
    const list = expression(element.values, scope);
    const mapped = expression(property.map, scope);
    const every = withSelf({ text: "y", schema: element.output as AnySchema }, scope, () => proposition(property.every, scope));
    statement = `∀ y, y ∈ ${mapped} → ${every}`;
    proof = facts => `intro y hy; simp only [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; ${facts(list)} (try dsimp only); ${TACTIC}`;
  }
  const { binders, named, preamble, unpack, assumptions } = assemble(schema, scope, extra);
  const facts = (list: string) => factsOver(named, list);
  return { source: `${SYNTHESIS}${lemmas}${preamble}theorem property ${binders} :\n    ${statement} := by\n  ${unpack}${proof(facts)}\n#print axioms property\n`, assumptions, hypotheses: named.map(item => item.prop) };
}

export async function proveProperty(property: Property, schema: ObjectSchema<ObjectShape>, options: LeanOptions = {}): Promise<PropertyResult> {
  for (const input of sampledInputs(schema, options.candidates, [property])) {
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
  return checkSource(translated.source, translated.assumptions, options, translated.hypotheses);
}

// What `lean-machine.ts` builds machine obligations from: the same translation, never a second one.
export const leanInternals = { text, newScope, assemble, expression, proposition, constructed, bound, chosen, promises, functionsOf, withLocal, withSelf, walkFacts, closed, checkSource, tyText, fieldsOf, project, Refusal, mayThrow, TACTIC, SYNTHESIS };
export type LeanScope = Scope;
export type LeanHypothesis = Hypothesis;
