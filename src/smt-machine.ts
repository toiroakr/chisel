// A deliberately small, typed SMT fragment. Only supported trees are lowered;
// a refusal or a solver failure never establishes a theorem. SMT Int is
// mathematical (not a bitvector), so int64's bounds are explicit obligations.
import { nodeOf, type Node } from "./model.js";
import { isTerm, termData } from "./rule.js";
import type { Rule, LinearTermData, PositionTermData } from "./rule.js";
import { isEffectRecord } from "./machine.js";
import type { Transition } from "./world.js";
import type { MachineSpecification } from "./machine-check.js";
import { INT64_MIN, INT64_MAX } from "./exact.js";
import { execFile } from "node:child_process";
import { isMainThread, parentPort, workerData } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { localZ3, prepareZ3 } from "./z3-download.js";

type Schema = { readonly kind: string; readonly [key: string]: any };
type Kind = "integer" | "int64" | "boolean" | "text" | "null";
type Presence = { readonly present?: string };
type Scalar = Presence & { readonly kind: Kind; readonly text: string };
type ObjectValue = Presence & {
  readonly kind: "object";
  readonly fields: ReadonlyMap<string, Value>;
  // A raw object may have a key whose value is undefined. An unexpected
  // key still fails object parsing, even when its value would be dropped.
  readonly keys?: ReadonlyMap<string, string>;
};
type Value = Scalar
  | { readonly kind: "absent"; readonly present: "false" }
  | ObjectValue
  | (Presence & { readonly kind: "array"; readonly length: string; readonly elements: readonly Value[] });
const supplied = (value: ObjectValue, key: string) => value.keys?.get(key) ?? String(value.fields.has(key));
const absent = { kind: "absent", present: "false" } as const;
const present = (value: Value) => value.present ?? "true";
const when = (guard: string, value: Value): Value => value.kind === "absent" || guard === "true" ? value
  : { ...value, present: value.present === undefined ? guard : and([guard, value.present]) };
type Ending = { readonly next: Value; readonly stopped: boolean };
type Row = { readonly item: ObjectValue; readonly key: Scalar; readonly live: string };
type Plan = { readonly name: string; readonly query: string };
type Result = { readonly status: "proved" | "undetermined"; readonly reason?: string };
class Refusal extends Error {}
const refuse = (): never => { throw new Refusal("outside the typed SMT fragment"); };
const call = (op: string, ...args: string[]) => `(${op} ${args.join(" ")})`;
const and = (args: readonly string[]) => args.length === 0 ? "true" : args.length === 1 ? args[0]! : call("and", ...args);
const or = (args: readonly string[]) => args.length === 0 ? "false" : args.length === 1 ? args[0]! : call("or", ...args);
const implies = (a: string, b: string) => call("=>", a, b);
const not = (a: string) => call("not", a);
const integer = (value: number | bigint): string => {
  if (typeof value === "number" && !Number.isSafeInteger(value)) return refuse();
  return value < 0 ? call("-", String(value).slice(1)) : String(value);
};
const range = (text: string, low: number | bigint, high: number | bigint) => and([call("<=", integer(low), text), call("<=", text, integer(high))]);
const safe = (text: string) => range(text, Number.MIN_SAFE_INTEGER, Number.MAX_SAFE_INTEGER);
const scalar = (kind: Kind, text: string): Scalar => ({ kind, text });
const asScalar = (value: Value): Scalar => value.kind === "object" || value.kind === "array" || value.kind === "absent" ? refuse() : value;
const numeric = (value: Scalar) => value.kind === "integer" || value.kind === "int64";
const shape = (schema: Schema): Readonly<Record<string, Schema>> => {
  // A missing field named for an inherited member would be parsed from the prototype.
  if (Object.hasOwn(schema.shape, "__proto__") ||
      Object.keys(schema.shape).some(key => key in Object.prototype && schema.shape[key].kind === "optional")) return refuse();
  return schema.shape;
};
function arrayBound(schema: Schema): number {
  const bounds: number[] = [];
  for (const rule of schema.invariants as readonly Rule[] ?? []) {
    if (rule.kind !== "compare" || (rule.operator !== "<=" && rule.operator !== "==") ||
        !isTerm(rule.left) || typeof rule.right !== "number" || !Number.isSafeInteger(rule.right) || rule.right < 0) continue;
    const term = termData(rule.left);
    if (term.kind === "position" && term.path.length === 0 && term.measure === "length") bounds.push(rule.right);
  }
  const bound = Math.min(...bounds);
  // Keep expansion bounded; unbounded arrays require a different encoding.
  return bound <= 16 ? bound : refuse();
}
function variantsOf(schema: Schema): readonly [string, Schema][] {
  const variants = Object.entries(schema.variants as Record<string, Schema>);
  if (["#input", "__proto__"].includes(schema.discriminant) || variants.length === 0 ||
      variants.some(([tag, payload]) => tag !== tag.normalize("NFC") || payload.kind !== "object" || Object.hasOwn(shape(payload), schema.discriminant))) return refuse();
  // A shared layout must represent every alternative, not merely the first.
  // Variable-capacity fields and nested variants have different layouts.
  const scalarLayout = (schema: Schema): boolean => schema.kind === "object"
    ? Object.values(shape(schema)).every(scalarLayout)
    : ["integer", "int64", "boolean", "enum", "literal"].includes(schema.kind);
  if (variants.some(([, payload]) => !scalarLayout(payload))) return refuse();
  return variants;
}

class Lowering {
  readonly declarations: string[] = [];
  readonly strings = new Map<string, number>();
  private next = 0;
  // These are runtime arithmetic safety conditions, not assumptions about the
  // output. A guarded branch contributes its own conditions to the theorem.
  safety: string[] = [];

  // Conditions produced while reading a partial value only apply when it is read.
  guarded<T>(guard: string, read: () => T): T {
    const outer = this.safety;
    this.safety = [];
    const result = read();
    if (this.safety.length) outer.push(implies(guard, and(this.safety)));
    this.safety = outer;
    return result;
  }

  literal(value: unknown): Scalar {
    if (typeof value === "boolean") return scalar("boolean", String(value));
    if (typeof value === "number") return scalar("integer", integer(value));
    if (typeof value === "bigint") return scalar("int64", integer(value));
    if (typeof value === "string") {
      // Text is used only for enum/literal equality, never ordering or raw
      // strings. NFC equality of the known constants is exact.
      const key = value.normalize("NFC");
      if (key !== value) return refuse(); // A local variant parse may use exact tag equality.
      if (!this.strings.has(key)) this.strings.set(key, this.strings.size);
      return scalar("text", String(this.strings.get(key)));
    }
    if (value === null) return scalar("null", "0");
    return refuse();
  }

  fresh(schema: Schema, field = false): Value {
    if (field && schema.kind === "optional") {
      const flag = asScalar(this.fresh({ kind: "boolean" }));
      return when(flag.text, this.fresh(schema.schema));
    }
    if (schema.kind === "array") {
      const bound = arrayBound(schema);
      const len = asScalar(this.fresh({ kind: "integer" })).text;
      return { kind: "array", length: len, elements: Array.from({ length: bound }, () => this.fresh(schema.element)) };
    }
    if (schema.kind === "variants") {
      const variants = variantsOf(schema);
      const tag = asScalar(this.fresh({ kind: "enum" }));
      let payload = this.fresh(variants[0]![1]);
      // Each alternative has its own full domain. The tag contract excludes
      // undeclared tags, so the first alternative may serve as the default.
      for (const [name, variant] of variants.slice(1)) {
        payload = this.choose(call("=", tag.text, this.literal(name).text), this.fresh(variant), payload);
      }
      if (payload.kind !== "object") return refuse();
      return { ...payload, fields: new Map([[schema.discriminant, tag], ...payload.fields]) };
    }
    if (schema.kind === "object") return { kind: "object", fields: new Map(Object.entries(shape(schema)).map(([key, child]) => [key, this.fresh(child, true)])) };
    const kind: Kind = schema.kind === "literal" ? this.literal(schema.value).kind
      : schema.kind === "enum" ? "text"
      : schema.kind === "integer" || schema.kind === "int64" || schema.kind === "boolean" ? schema.kind : refuse();
    if (this.next >= 2048) return refuse();
    const text = `v${this.next++}`;
    this.declarations.push(`(declare-const ${text} ${kind === "boolean" ? "Bool" : "Int"})`);
    return scalar(kind, text);
  }

  place(scope: Value, path: readonly string[], measure: string): Value {
    for (const key of path) {
      if (scope.kind === "absent") return absent;
      if (scope.kind === "array" && /^(0|[1-9][0-9]*)$/.test(key)) {
        const index = Number(key);
        if (index >= scope.elements.length) return absent;
        scope = when(and([present(scope), call("<", key, scope.length)]), scope.elements[index]!);
      } else if (scope.kind === "object") {
        scope = when(present(scope), scope.fields.get(key) ?? absent);
      } else return refuse();
    }
    if (scope.kind === "absent") return absent;
    if (measure === "length" && scope.kind === "array") return when(present(scope), scalar("integer", scope.length));
    return measure === "value" ? scope : refuse();
  }

  term(data: PositionTermData | LinearTermData, scope: Value): Value {
    if (data.kind === "position") return this.place(scope, data.path, data.measure);
    if (typeof data.constant !== "number") return refuse();
    const terms: string[] = [], required: string[] = [];
    for (const part of data.parts) {
      const operand = this.place(scope, part.path, part.measure);
      if (operand.kind === "absent") return absent;
      if (operand.kind !== "integer") return refuse();
      if (operand.present) required.push(operand.present);
      terms.push(call("*", integer(part.coefficient), operand.text));
    }
    const text = terms.length === 0 ? integer(data.constant) : call("+", ...terms, integer(data.constant));
    this.safety.push(implies(and(required), safe(text)));
    return when(and(required), scalar("integer", text));
  }

  bind(node: Extract<Node, { kind: "bind" }>, scope: Value): Value {
    if (scope.kind !== "object") return refuse();
    const value = this.expression(node.value, scope);
    // Parsing the local is an obligation, including when its body ignores it.
    this.safety.push(this.promise(node.schema as unknown as Schema, value));
    return { kind: "object", fields: new Map([...scope.fields, [node.name, value]]) };
  }

  expression(value: unknown, scope: Value): Value {
    if (value === undefined) return absent;
    if (isTerm(value)) {
      const data = termData(value);
      if (data.kind !== "at") return this.term(data, scope);
      const list = this.place(scope, data.list, "value");
      const index = this.term(data.index, scope);
      if (list.kind === "absent" || index.kind === "absent") return absent;
      if (list.kind !== "array" || index.kind !== "integer") return refuse();
      let selected: Value = absent;
      for (const [i, element] of list.elements.entries()) {
        selected = this.choose(call("=", index.text, integer(i)), this.place(element, data.rest, data.measure), selected);
      }
      return when(and([present(list), present(index), call("<", index.text, list.length)]), selected);
    }
    const node = nodeOf(value);
    if (node?.kind === "bind") return this.expression(node.body, this.bind(node, scope));
    if (node?.kind === "map") {
      const list = this.expression(node.values, scope);
      if (list.kind !== "array" || scope.kind !== "object") return refuse();
      this.safety.push(present(list));
      const elements = list.elements.map((item, i) => this.guarded(call("<", integer(i), list.length), () => {
        this.safety.push(this.promise(node.element as unknown as Schema, item));
        const inner: ObjectValue = { kind: "object", fields: new Map([...scope.fields, [node.name, item]]) };
        const output = this.expression(node.body, inner);
        this.safety.push(this.promise(node.output as unknown as Schema, output));
        return output;
      }));
      return { kind: "array", length: list.length, elements };
    }
    if (node?.kind === "construct") {
      const local = this.expression(node.value, scope);
      this.safety.push(this.promise(node.schema as unknown as Schema, local));
      return local;
    }
    if (node?.kind === "operation") {
      const op = node.operator === "add" ? "+" : node.operator === "subtract" ? "-" : node.operator === "multiply" ? "*" : node.operator === "divide" ? "div" : refuse();
      const a = asScalar(this.expression(node.left, scope)), b = asScalar(this.expression(node.right, scope));
      if (!numeric(a) || a.kind !== b.kind) return refuse();
      this.safety.push(present(a), present(b));
      if (op === "div") {
        if (a.kind !== "int64") return refuse();
        this.safety.push(not(call("=", b.text, "0")), call("=", call("mod", a.text, b.text), "0"));
      }
      const text = call(op, a.text, b.text);
      if (a.kind === "integer") this.safety.push(safe(text));
      return scalar(a.kind, text);
    }
    if (node?.kind === "choose") {
      const guard = this.rule(node.condition, scope);
      const yes = this.guarded(guard, () => this.expression(node.yes, scope));
      const no = this.guarded(not(guard), () => this.expression(node.no, scope));
      return this.choose(guard, yes, no);
    }
    if (node !== undefined) return refuse();
    if (Array.isArray(value)) {
      if (value.length > 16) return refuse();
      return { kind: "array", length: integer(value.length), elements: Array.from(value, entry => this.expression(entry, scope)) };
    }
    if (typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype) {
      return { kind: "object", fields: new Map(Object.entries(value).map(([key, entry]) => [key, this.expression(entry, scope)])) };
    }
    return this.literal(value);
  }

  choose(guard: string, yes: Value, no: Value): Value {
    if (yes.kind === "absent") return when(not(guard), no);
    if (no.kind === "absent") return when(guard, yes);
    const presence = yes.present || no.present ? call("ite", guard, present(yes), present(no)) : "true";
    return when(presence, this.choosePresent(guard, yes, no));
  }

  private choosePresent(guard: string, yes: Value, no: Value): Value {
    if (yes.kind === "absent") return refuse();
    if (yes.kind === "array") {
      if (no.kind !== "array") return refuse();
      return { kind: "array", length: call("ite", guard, yes.length, no.length),
        elements: Array.from({ length: Math.max(yes.elements.length, no.elements.length) }, (_, i) =>
          yes.elements[i] === undefined ? no.elements[i]! : no.elements[i] === undefined ? yes.elements[i]! : this.choose(guard, yes.elements[i]!, no.elements[i]!)) };
    }
    if (yes.kind === "object") {
      if (no.kind !== "object") return refuse();
      const keys = new Set([...yes.fields.keys(), ...no.fields.keys()]);
      const fields = new Map<string, Value>(), suppliedKeys = new Map<string, string>();
      for (const key of keys) {
        const a = supplied(yes, key), b = supplied(no, key);
        if (a !== "true" || b !== "true") suppliedKeys.set(key, call("ite", guard, a, b));
        fields.set(key, this.choose(guard, yes.fields.get(key) ?? absent, no.fields.get(key) ?? absent));
      }
      return { kind: "object", fields, keys: suppliedKeys };
    }
    if (no.kind !== yes.kind) return refuse();
    return scalar(yes.kind, call("ite", guard, yes.text, no.text));
  }

  // Structural equality gates transition predicates and both directions of
  // requires. Number equality cannot distinguish +0 and -0 as Object.is does.
  same(a: Value, b: Value): string {
    if (a.kind === "absent") return not(present(b));
    if (b.kind === "absent") return not(present(a));
    if (a.kind !== b.kind || a.kind === "integer") return refuse();
    const tests: string[] = [];
    if (a.kind === "object" && b.kind === "object") {
      for (const key of new Set([...a.fields.keys(), ...b.fields.keys()])) {
        tests.push(this.same(a.fields.get(key) ?? absent, b.fields.get(key) ?? absent));
      }
    } else if (a.kind === "array" && b.kind === "array") {
      tests.push(call("=", a.length, b.length));
      for (let i = 0; i < Math.min(a.elements.length, b.elements.length); i++) {
        tests.push(implies(call("<", integer(i), a.length), this.same(a.elements[i]!, b.elements[i]!)));
      }
    } else tests.push(call("=", asScalar(a).text, asScalar(b).text));
    return and([call("=", present(a), present(b)), implies(present(a), and(tests))]);
  }

  rows(state: Value, each: NonNullable<Transition["each"]>): Row[] {
    const by = each.by;
    if (by === undefined || by in Object.prototype || each.path.some(key => key in Object.prototype)) return refuse();
    const list = this.place(state, each.path, "value");
    if (list.kind !== "array") return refuse();
    return list.elements.map((item, i) => {
      if (item.kind !== "object") return refuse();
      const key = asScalar(item.fields.get(by) ?? refuse());
      if (key.kind === "integer") return refuse();
      return { item, key, live: and([present(list), call("<", integer(i), list.length), present(item), present(key)]) };
    });
  }

  distinct(rows: Row[]): string {
    return and(rows.flatMap((a, i) => rows.slice(0, i).map(b =>
      implies(and([a.live, b.live]), not(this.same(a.key, b.key))))));
  }

  // The caller includes safety in the same implication as the predicate.
  transition(law: Transition, before: Value, after: Value): string {
    const check = (a: Value, b: Value) => this.check(law.holds, {
      kind: "object", fields: new Map([["before", a], ["after", b]]),
    });
    if (!law.each) return check(before, after);
    const earlier = this.rows(before, law.each), later = this.rows(after, law.each);
    const pairs = earlier.flatMap(a => later.map(b => {
      const match = and([a.live, b.live, this.same(a.key, b.key), not(this.same(a.item, b.item))]);
      return implies(match, this.guarded(match, () => check(a.item, b.item)));
    }));
    return and([this.distinct(later), ...pairs]);
  }

  check(predicate: unknown, scope: Value): string {
    if (typeof predicate === "boolean") return String(predicate);
    // A model expression can reparse the entire input under a narrower local
    // schema. Using raw output keys here could exclude valid induction states
    // whose optional fields were dropped by parsing.
    if (nodeOf(predicate) !== undefined) return refuse();
    if (isTerm(predicate)) {
      const result = this.expression(predicate, scope);
      if (result.kind !== "boolean") return refuse();
      this.safety.push(present(result));
      return result.text;
    }
    return this.rule(predicate as Rule, scope);
  }

  rule(rule: Rule, scope: Value): string {
    if (typeof rule !== "object" || rule === null || nodeOf(rule) !== undefined) return refuse();
    switch (rule.kind) {
      case "and": case "or": {
        // Runtime every/some short-circuit. Safety from unevaluated branches
        // must not narrow the induction hypotheses.
        const parts: string[] = [];
        for (const item of rule.rules) {
          const path = rule.kind === "and" ? and(parts) : not(or(parts));
          parts.push(this.guarded(path, () => this.rule(item, scope)));
        }
        return rule.kind === "and" ? and(parts) : or(parts);
      }
      case "all": case "any": {
        if (!isTerm(rule.of)) return refuse();
        const array = this.expression(rule.of, scope);
        if (array.kind === "absent") return String(rule.kind === "all");
        if (array.kind !== "array") return refuse();
        const parts: string[] = [];
        for (const [i, element] of array.elements.entries()) {
          const inner = { kind: "object" as const, fields: new Map([...(scope.kind === "object" ? scope.fields : []), [rule.element, element]]) };
          const exists = and([present(array), call("<", integer(i), array.length)]);
          const path = rule.kind === "all" ? and(parts) : not(or(parts));
          const term = this.guarded(and([exists, path]), () => this.rule(rule.each, inner));
          parts.push(rule.kind === "all" ? implies(exists, term) : and([exists, term]));
        }
        return rule.kind === "all" ? and(parts) : or(parts);
      }
      case "not": return not(this.rule(rule.rule, scope));
      case "compare": {
        // Rule operands are read as terms or literal values, not interpreted model expressions.
        if ([rule.left, rule.right].some(value => typeof value === "object" && value !== null && !isTerm(value))) return refuse();
        const left = this.expression(rule.left, scope), right = this.expression(rule.right, scope);
        // holds evaluates both operands and treats a comparison with an absent side as true.
        if (left.kind === "absent" || right.kind === "absent") return "true";
        const a = asScalar(left), b = asScalar(right);
        if (a.kind !== b.kind) return refuse();
        const both = and([present(a), present(b)]);
        if (rule.operator === "==") return implies(both, call("=", a.text, b.text));
        if (rule.operator === "!=") return implies(both, not(call("=", a.text, b.text)));
        if (!numeric(a) || !["<", "<=", ">", ">="].includes(rule.operator)) return refuse();
        return implies(both, call(rule.operator, a.text, b.text));
      }
      // Whether an object holds a field that may be left out. As a comparison does, it holds of an object that is absent.
      case "relation": {
        if (rule.relation !== "hasKey" || typeof rule.other !== "string" || !isTerm(rule.subject)) return refuse();
        const subject = this.expression(rule.subject, scope);
        if (subject.kind === "absent") return "true";
        if (subject.kind !== "object") return refuse();
        return implies(present(subject), present(subject.fields.get(rule.other) ?? absent));
      }
      default: return refuse();
    }
  }

  promise(schema: Schema, value: Value): string {
    if (schema.kind === "optional") {
      if (schema.invariants?.length) return refuse();
      if (value.kind === "absent") return "true";
      const flag = present(value);
      return implies(flag, this.guarded(flag, () => this.contract(schema.schema, value)));
    }
    if (value.kind === "absent") return "false";
    return and([present(value), this.contract(schema, value)]);
  }

  private contract(schema: Schema, value: Value): string {
    const rules = (schema.invariants as readonly Rule[] | undefined ?? []).map(rule => this.rule(rule, value));
    if (schema.kind === "array") {
      if (value.kind !== "array") return refuse();
      arrayBound(schema);
      const elements = value.elements.map((element, i) => {
        const exists = call("<", integer(i), value.length);
        return implies(exists, this.guarded(exists, () => this.promise(schema.element, element)));
      });
      return and([...rules, range(value.length, 0, value.elements.length), ...elements]);
    }
    if (schema.kind === "variants") {
      if (value.kind !== "object") return refuse();
      const tag = asScalar(value.fields.get(schema.discriminant) ?? refuse());
      if (tag.kind !== "text" || tag.present !== undefined) return refuse();
      const fields = new Map(value.fields);
      fields.delete(schema.discriminant);
      const payload = { ...value, fields };
      const cases = variantsOf(schema).map(([name, variant]) => {
        const selected = call("=", tag.text, this.literal(name).text);
        return and([selected, this.guarded(selected, () => this.promise(variant, payload))]);
      });
      return and([...rules, or(cases)]);
    }
    if (schema.kind === "object") {
      if (value.kind !== "object") return refuse();
      const declared = shape(schema);
      const extra = [...value.fields.keys()].filter(key => !Object.hasOwn(declared, key));
      return and([...rules, ...extra.map(key => not(supplied(value, key))),
        ...Object.entries(declared).map(([key, child]) => this.promise(child, value.fields.get(key) ?? absent))]);
    }
    const v = asScalar(value);
    switch (schema.kind) {
      case "integer": if (v.kind !== "integer") return refuse(); return and([...rules, safe(v.text)]);
      case "int64": if (v.kind !== "int64") return refuse(); return and([...rules, range(v.text, INT64_MIN, INT64_MAX)]);
      case "boolean": if (v.kind !== "boolean") return refuse(); return and(rules);
      case "enum":
        if (v.kind !== "text") return refuse();
        return and([...rules, or((schema.values as readonly string[]).map(item => call("=", v.text, this.literal(item).text)))]);
      case "literal": {
        const literal = this.literal(schema.value);
        if (v.kind !== literal.kind) return refuse();
        return and([...rules, call("=", v.text, literal.text)]);
      }
      default: return refuse();
    }
  }
}

// Parsing happens before any effect runs. Every declared write must satisfy
// the schema, even when no command can end there. Only actual endpoints are
// checked against invariants, transitions and preconditions.
function endings(lower: Lowering, schema: Schema, before: Value, scope: Value,
  record: Record<string, unknown>, crashes: boolean): Ending[] {
  const write = (raw: unknown): Value => {
    const value = lower.expression(raw, scope);
    lower.safety.push(lower.promise(schema, value));
    return value;
  };
  if (Object.hasOwn(record, "state")) return [{ next: write(record.state), stopped: false }];
  if (!Array.isArray(record.effects)) return refuse();
  const stopped = new Set<Value>();
  let next = before;
  for (const effect of record.effects) {
    // Metadata must be static. Unknown fields could carry expressions that
    // interpret evaluates even though the runner ignores their results.
    if (!isEffectRecord(effect) || effect.kind !== "effect" || typeof effect.name !== "string" ||
        Object.keys(effect).some(key => !["kind", "name", "state", "failure", "ifUnchanged", "writes"].includes(key)) ||
        (effect.ifUnchanged !== undefined && typeof effect.ifUnchanged !== "boolean") ||
        (effect.writes !== undefined && (!Array.isArray(effect.writes) || Array.from(effect.writes).some(key => typeof key !== "string")))) return refuse();
    if (crashes) stopped.add(next);
    stopped.add(Object.hasOwn(effect, "failure") ? write(effect.failure) : next);
    next = write(effect.state);
  }
  if (crashes && record.effects.length) stopped.add(next);
  return [{ next, stopped: false }, ...Array.from(stopped, next => ({ next, stopped: true }))];
}

function plansFor<State, Command>(specification: MachineSpecification<State, Command>): Plan[] {
  const requirements = Object.entries(specification.requires).map(([tag, condition]) => ({
    tag, condition, allows: `${tag} precondition allows the change`, forces: `${tag} precondition forces the change`,
  }));
  const names = ["initial", "state contract", "emitted commands",
    ...specification.invariants.map(item => item.name), ...specification.transitions.map(item => item.name),
    ...requirements.flatMap(item => [item.allows, item.forces])];
  if (new Set(names).size !== names.length) return refuse();
  const { machine } = specification;
  if (machine.initialFrom !== undefined || machine.initial.length === 0) return refuse();
  const lower = new Lowering();
  const stateSchema = machine.state as unknown as Schema, commandSchema = machine.command as unknown as Schema;
  if (commandSchema.kind === "variants" && commandSchema.variantTags.some((tag: string) => tag in Object.prototype)) return refuse();
  const state = lower.fresh(stateSchema), command = lower.fresh(commandSchema);
  const scope: Value = { kind: "object", fields: new Map([["state", state], ["command", command]]) };
  const invariant = (item: typeof specification.invariants[number], value: Value) => lower.check(item.holds, value);
  const assumptions = [lower.promise(stateSchema, state), lower.promise(commandSchema, command), ...specification.invariants.map(item => invariant(item, state)), ...lower.safety];
  lower.safety = [];
  const goals = new Map<string, string[]>(names.map(name => [name, []]));
  for (const start of machine.initial) {
    const value = lower.expression(start, scope);
    const initial = [lower.promise(stateSchema, value), ...specification.invariants.map(item => invariant(item, value)), ...lower.safety];
    lower.safety = [];
    for (const law of specification.transitions) {
      if (law.each) initial.push(lower.distinct(lower.rows(value, law.each)));
    }
    goals.get("initial")!.push(and(initial));
  }
  const finish = ({ next, stopped }: Ending, path: string): void => {
    for (const item of specification.invariants) {
      lower.safety = [];
      const holds = invariant(item, next);
      goals.get(item.name)!.push(implies(path, and([holds, ...lower.safety])));
    }
    if (!specification.transitions.length && !requirements.length) return;
    const changed = not(lower.same(state, next));
    for (const item of specification.transitions) {
      // Key uniqueness is inductive for this law alone. It was proved at
      // every start and is preserved trivially on an unchanged endpoint.
      const distinct = item.each ? lower.distinct(lower.rows(state, item.each)) : "true";
      lower.safety = [];
      const holds = lower.transition(item, state, next);
      goals.get(item.name)!.push(implies(and([path, changed, distinct]), and([holds, ...lower.safety])));
    }
    for (const item of requirements) {
      if (commandSchema.kind !== "variants" || command.kind !== "object") return refuse();
      const tag = asScalar(command.fields.get(commandSchema.discriminant) ?? refuse());
      const selected = and([path, call("=", tag.text, lower.literal(item.tag).text)]);
      // A precondition is checked on the selected command, never assumed.
      lower.safety = [];
      const held = lower.check(item.condition, scope);
      goals.get(item.allows)!.push(implies(selected, and([...lower.safety, implies(changed, held)])));
      // Failure or process death can stop a permitted command before it writes.
      if (!stopped) goals.get(item.forces)!.push(implies(selected, implies(held, changed)));
    }
  };
  const visit = (update: unknown, path: string, current: Value): void => {
    const node = nodeOf(update);
    if (node?.kind === "bind") {
      lower.safety = [];
      const inner = lower.bind(node, current);
      goals.get("state contract")!.push(implies(path, and(lower.safety)));
      visit(node.body, path, inner);
      return;
    }
    if (node?.kind === "choose") {
      lower.safety = [];
      const guard = lower.rule(node.condition, current);
      goals.get("state contract")!.push(implies(path, and(lower.safety)));
      visit(node.yes, and([path, guard]), current);
      visit(node.no, and([path, not(guard)]), current);
      return;
    }
    if (node !== undefined || typeof update !== "object" || update === null || Array.isArray(update) ||
        Object.getPrototypeOf(update) !== Object.prototype || Object.hasOwn(update, "state") === Object.hasOwn(update, "effects")) return refuse();
    const record = update as Record<string, unknown>;
    // interpret evaluates all properties, even if the runtime ignores them.
    if (Object.keys(record).some(key => key !== "state" && key !== "effects" && key !== "commands")) return refuse();
    lower.safety = [];
    const effects = nodeOf(record.effects);
    if (effects?.kind === "choose") {
      const guard = lower.rule(effects.condition, current);
      goals.get("state contract")!.push(implies(path, and(lower.safety)));
      visit({ ...record, effects: effects.yes }, and([path, guard]), current);
      visit({ ...record, effects: effects.no }, and([path, not(guard)]), current);
      return;
    }
    const outcomes = endings(lower, stateSchema, state, current, record, specification.crashes);
    goals.get("state contract")!.push(implies(path, and(lower.safety)));
    lower.safety = [];
    const emits = record.commands === undefined ? [] : record.commands;
    if (!Array.isArray(emits)) return refuse();
    const emitted = Array.from(emits, value => lower.promise(commandSchema, lower.expression(value, current)));
    goals.get("emitted commands")!.push(implies(path, and([...emitted, ...lower.safety])));
    for (const outcome of outcomes) finish(outcome, path);
  };
  visit(machine.update, "true", scope);
  const declarations = lower.declarations.join("\n");
  return [...goals].map(([name, items]) => ({
    name,
    query: `${declarations}\n(assert ${and(name === "initial" ? [not(and(items))] : [...assumptions, not(and(items))])})`,
  }));
}

export type Z3Request = { readonly kind: "z3-native"; readonly id: number; readonly query: string; readonly binary?: string; readonly timeout: number };
type Z3Response = { readonly kind: "z3-native-result"; readonly id: number; readonly result?: string; readonly error?: string };

// Cache filesystem operations cannot all be cancelled. Stop waiting on them
// at the proof deadline; the detached operation cannot launch a solver.
async function abortable<T>(task: Promise<T>, signal: AbortSignal): Promise<T> {
  let abort!: () => void;
  const cancelled = new Promise<never>((_resolve, reject) => {
    abort = () => reject(signal.reason);
    if (signal.aborted) abort();
    else signal.addEventListener("abort", abort, { once: true });
  });
  try { return await Promise.race([task, cancelled]); }
  finally { signal.removeEventListener("abort", abort); }
}

// The timeout is enforced by both Z3 and the parent OS process. Bounded
// output and a strict response parser prevent any partial/error result
// from being mistaken for an UNSAT proof.
export async function executeZ3(request: Omit<Z3Request, "kind" | "id">, signal?: AbortSignal): Promise<string> {
  signal?.throwIfAborted();
  const deadline = performance.now() + request.timeout;
  const downloadSignal = AbortSignal.timeout(request.timeout);
  const combined = signal ? AbortSignal.any([signal, downloadSignal]) : downloadSignal;
  const binary = request.binary ?? await abortable((async () => {
    const local = await localZ3();
    combined.throwIfAborted();
    return local ?? await prepareZ3({ signal: combined });
  })(), combined);
  if (binary === undefined) throw new Error("No managed Z3 binary for this platform; set CHISEL_Z3 or install z3 on PATH");
  combined.throwIfAborted();
  const timeout = Math.max(1, Math.floor(deadline - performance.now()));
  let closed = Promise.resolve();
  const result = new Promise<string>((resolve, reject) => {
    const child = execFile(binary, ["-in", "-smt2"], {
      signal: combined, timeout, killSignal: "SIGKILL", maxBuffer: 1024 * 1024,
    }, (error, stdout, stderr) => {
      if (error) { reject(error); return; }
      const answer = stdout.trim();
      if (stderr.trim() || !["sat", "unsat", "unknown"].includes(answer)) { reject(new Error("Unexpected Z3 response")); return; }
      resolve(answer);
    });
    closed = new Promise<void>(resolve => child.once("close", () => resolve()));
    child.stdin?.on("error", () => {});
    child.stdin?.end(`(set-option :timeout ${timeout})\n${request.query}\n(check-sat)\n`);
  });
  return result.finally(() => closed);
}

let sequence = 0;
async function native(query: string, binary: string | undefined, timeout: number): Promise<string> {
  const request = { query, ...(binary === undefined ? {} : { binary }), timeout };
  if (isMainThread || workerData?.manyanNativeBroker !== true || !parentPort) return executeZ3(request);
  const port = parentPort;
  const id = sequence++;
  return new Promise((resolve, reject) => {
    const receive = (message: Z3Response) => {
      if (message.kind !== "z3-native-result" || message.id !== id) return;
      port.off("message", receive);
      if (message.result !== undefined) resolve(message.result);
      else reject(new Error(message.error ?? "Z3 execution failed"));
    };
    port.on("message", receive);
    port.postMessage({ kind: "z3-native", id, ...request } satisfies Z3Request);
  });
}

// The explicit SMT backend can provision Z3 lazily; no installation hook or npm dependency.
export async function proveMachineSmt<State, Command>(specification: MachineSpecification<State, Command>, timeoutMs = 30000, binary?: string): Promise<Result | undefined> {
  let plans: Plan[];
  try { plans = plansFor(specification); } catch (error) { if (error instanceof Refusal) return undefined; throw error; }
  const timeout = Number.isSafeInteger(timeoutMs) && timeoutMs > 0 ? Math.min(timeoutMs, 2_147_483_647) : 30000;
  const deadline = performance.now() + timeout;
  try {
    const chosen = binary ?? await abortable(localZ3(), AbortSignal.timeout(timeout));
    for (const plan of plans) {
      const remaining = Math.floor(deadline - performance.now());
      if (remaining < 1) return { status: "undetermined", reason: "Z3 proof timed out" };
      const verdict = await native(plan.query, chosen, remaining);
      if (verdict !== "unsat") return { status: "undetermined", reason: `${plan.name}: Z3 returned ${verdict === "sat" ? "sat (a possible counterexample)" : "unknown"}` };
    }
    return { status: "proved" };
  } catch (error) {
    return { status: "undetermined", reason: `Z3 could not complete the proof: ${error instanceof Error ? error.message : String(error)}` };
  }
}
