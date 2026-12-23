// A deliberately small, typed SMT fragment. Only supported trees are lowered;
// a refusal or a solver failure never establishes a theorem. SMT Int is
// mathematical (not a bitvector), so int64's bounds are explicit obligations.
import { nodeOf } from "./model.js";
import { isTerm, termData } from "./rule.js";
import type { Rule } from "./rule.js";
import type { MachineSpecification } from "./machine-check.js";
import { INT64_MIN, INT64_MAX } from "./exact.js";
import { execFile } from "node:child_process";
import { isMainThread, parentPort, workerData } from "node:worker_threads";
import { performance } from "node:perf_hooks";
import { localZ3, prepareZ3 } from "./z3-download.js";

type Schema = { readonly kind: string; readonly [key: string]: any };
type Kind = "integer" | "int64" | "boolean" | "text" | "null";
type Scalar = { readonly kind: Kind; readonly text: string };
type Value = Scalar | { readonly kind: "object"; readonly fields: ReadonlyMap<string, Value> } | { readonly kind: "array"; readonly length: string; readonly elements: readonly Value[] };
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
const asScalar = (value: Value): Scalar => value.kind === "object" || value.kind === "array" ? refuse() : value;
const numeric = (value: Scalar) => value.kind === "integer" || value.kind === "int64";
const shape = (schema: Schema): Readonly<Record<string, Schema>> => {
  if (Object.hasOwn(schema.shape, "__proto__")) return refuse();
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
  const keys = Object.keys(shape(variants[0]![1]));
  if (variants.some(([, payload]) => Object.keys(shape(payload)).length !== keys.length || keys.some(key => !Object.hasOwn(shape(payload), key)))) return refuse();
  return variants;
}

class Lowering {
  readonly declarations: string[] = [];
  readonly strings = new Map<string, number>();
  private next = 0;
  private variantTags = false;
  // These are runtime arithmetic safety conditions, not assumptions about the
  // output. A guarded branch contributes its own conditions to the theorem.
  safety: string[] = [];

  literal(value: unknown): Scalar {
    if (typeof value === "boolean") return scalar("boolean", String(value));
    if (typeof value === "number") return scalar("integer", integer(value));
    if (typeof value === "bigint") return scalar("int64", integer(value));
    if (typeof value === "string") {
      // Text is used only for enum/literal equality, never ordering or raw
      // strings. NFC equality of the known constants is exact.
      const key = value.normalize("NFC");
      if (this.variantTags && key !== value) return refuse(); // variant tags use exact equality during parsing
      if (!this.strings.has(key)) this.strings.set(key, this.strings.size);
      return scalar("text", String(this.strings.get(key)));
    }
    if (value === null) return scalar("null", "0");
    return refuse();
  }

  fresh(schema: Schema): Value {
    if (schema.kind === "array") {
      const bound = arrayBound(schema);
      const len = asScalar(this.fresh({ kind: "integer" })).text;
      return { kind: "array", length: len, elements: Array.from({ length: bound }, () => this.fresh(schema.element)) };
    }
    if (schema.kind === "variants") {
      this.variantTags = true;
      const variants = variantsOf(schema);
      const payload = this.fresh(variants[0]![1]);
      if (payload.kind !== "object") return refuse();
      return { kind: "object", fields: new Map([[schema.discriminant, this.fresh({ kind: "enum" })], ...payload.fields]) };
    }
    if (schema.kind === "object") return { kind: "object", fields: new Map(Object.entries(shape(schema)).map(([key, child]) => [key, this.fresh(child)])) };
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
      if (scope.kind !== "object") return refuse();
      scope = scope.fields.get(key) ?? refuse();
    }
    if (measure === "length" && scope.kind === "array") return scalar("integer", scope.length);
    return measure === "value" ? scope : refuse();
  }

  expression(value: unknown, scope: Value): Value {
    if (isTerm(value)) {
      const data = termData(value);
      if (data.kind === "position") return this.place(scope, data.path, data.measure);
      if (data.kind !== "linear" || typeof data.constant !== "number") return refuse();
      const terms = data.parts.map(part => {
        const operand = asScalar(this.place(scope, part.path, part.measure));
        if (operand.kind !== "integer") return refuse();
        return call("*", integer(part.coefficient), operand.text);
      });
      const text = terms.length === 0 ? integer(data.constant) : call("+", ...terms, integer(data.constant));
      this.safety.push(safe(text));
      return scalar("integer", text);
    }
    const node = nodeOf(value);
    if (node?.kind === "operation") {
      const op = node.operator === "add" ? "+" : node.operator === "subtract" ? "-" : node.operator === "multiply" ? "*" : refuse();
      const a = asScalar(this.expression(node.left, scope)), b = asScalar(this.expression(node.right, scope));
      if (!numeric(a) || a.kind !== b.kind) return refuse();
      const text = call(op, a.text, b.text);
      if (a.kind === "integer") this.safety.push(safe(text));
      return scalar(a.kind, text);
    }
    if (node?.kind === "choose") {
      const guard = this.rule(node.condition, scope);
      const before = this.safety;
      this.safety = [];
      const yes = this.expression(node.yes, scope);
      const yesSafety = this.safety;
      this.safety = [];
      const no = this.expression(node.no, scope);
      const noSafety = this.safety;
      this.safety = before;
      this.safety.push(implies(guard, and(yesSafety)), implies(not(guard), and(noSafety)));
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
    if (yes.kind === "array") {
      if (no.kind !== "array") return refuse();
      return { kind: "array", length: call("ite", guard, yes.length, no.length),
        elements: Array.from({ length: Math.max(yes.elements.length, no.elements.length) }, (_, i) =>
          yes.elements[i] === undefined ? no.elements[i]! : no.elements[i] === undefined ? yes.elements[i]! : this.choose(guard, yes.elements[i]!, no.elements[i]!)) };
    }
    if (yes.kind === "object") {
      if (no.kind !== "object" || no.fields.size !== yes.fields.size) return refuse();
      return { kind: "object", fields: new Map([...yes.fields].map(([key, item]) => [key, this.choose(guard, item, no.fields.get(key) ?? refuse())])) };
    }
    if (no.kind !== yes.kind) return refuse();
    return scalar(yes.kind, call("ite", guard, yes.text, no.text));
  }

  rule(rule: Rule, scope: Value): string {
    if (typeof rule !== "object" || rule === null || nodeOf(rule) !== undefined) return refuse();
    switch (rule.kind) {
      case "and": case "or": {
        // Runtime every/some short-circuit. Safety from unevaluated branches
        // must not narrow the induction hypotheses.
        const parts: string[] = [];
        for (const item of rule.rules) {
          const outer = this.safety;
          this.safety = [];
          const term = this.rule(item, scope);
          const guarded = this.safety;
          this.safety = outer;
          const path = rule.kind === "and" ? and(parts) : not(or(parts));
          this.safety.push(implies(path, and(guarded)));
          parts.push(term);
        }
        return rule.kind === "and" ? and(parts) : or(parts);
      }
      case "all": case "any": {
        if (!isTerm(rule.of)) return refuse();
        const array = this.expression(rule.of, scope);
        if (array.kind !== "array") return refuse();
        const parts: string[] = [];
        for (const [i, element] of array.elements.entries()) {
          const outer = this.safety;
          this.safety = [];
          const inner = { kind: "object" as const, fields: new Map([...(scope.kind === "object" ? scope.fields : []), [rule.element, element]]) };
          const term = this.rule(rule.each, inner);
          const guarded = this.safety;
          this.safety = outer;
          const present = call("<", integer(i), array.length);
          const path = rule.kind === "all" ? and(parts) : not(or(parts));
          this.safety.push(implies(and([present, path]), and(guarded)));
          parts.push(rule.kind === "all" ? implies(present, term) : and([present, term]));
        }
        return rule.kind === "all" ? and(parts) : or(parts);
      }
      case "not": return not(this.rule(rule.rule, scope));
      case "compare": {
        // Rule operands are read as terms or literal values, not interpreted model expressions.
        if (nodeOf(rule.left) !== undefined || nodeOf(rule.right) !== undefined) return refuse();
        const a = asScalar(this.expression(rule.left, scope)), b = asScalar(this.expression(rule.right, scope));
        if (a.kind !== b.kind) return refuse();
        if (rule.operator === "==") return call("=", a.text, b.text);
        if (rule.operator === "!=") return not(call("=", a.text, b.text));
        if (!numeric(a)) return refuse();
        return call(rule.operator, a.text, b.text);
      }
      default: return refuse();
    }
  }

  promise(schema: Schema, value: Value): string {
    const rules = (schema.invariants as readonly Rule[] | undefined ?? []).map(rule => this.rule(rule, value));
    if (schema.kind === "array") {
      if (value.kind !== "array") return refuse();
      arrayBound(schema);
      const elements = value.elements.map((element, i) => {
        const outer = this.safety;
        this.safety = [];
        const contract = this.promise(schema.element, element);
        const guarded = this.safety;
        this.safety = outer;
        const present = call("<", integer(i), value.length);
        this.safety.push(implies(present, and(guarded)));
        return implies(present, contract);
      });
      return and([...rules, range(value.length, 0, value.elements.length), ...elements]);
    }
    if (schema.kind === "variants") {
      if (value.kind !== "object") return refuse();
      const tag = asScalar(value.fields.get(schema.discriminant) ?? refuse());
      if (tag.kind !== "text") return refuse();
      const fields = new Map(value.fields);
      fields.delete(schema.discriminant);
      const payload = { kind: "object" as const, fields };
      const cases = variantsOf(schema).map(([name, variant]) => {
        const selected = call("=", tag.text, this.literal(name).text);
        const outer = this.safety;
        this.safety = [];
        const contract = this.promise(variant, payload);
        const guarded = this.safety;
        this.safety = outer;
        this.safety.push(implies(selected, and(guarded)));
        return and([selected, contract]);
      });
      return and([...rules, or(cases)]);
    }
    if (schema.kind === "object") {
      if (value.kind !== "object" || value.fields.size !== Object.keys(shape(schema)).length) return refuse();
      return and([...rules, ...Object.entries(shape(schema)).map(([key, child]) => this.promise(child, value.fields.get(key) ?? refuse()))]);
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

function plansFor<State, Command>(specification: MachineSpecification<State, Command>): Plan[] {
  // Transition comparisons and effect outcomes involve structural equality
  // and failure semantics; leave those to Manyan or Lean, not a weaker SMT
  // theorem. In particular JavaScript structural equality distinguishes -0.
  if (specification.transitions.length !== 0 || Object.keys(specification.requires).length !== 0 || specification.invariants.some(item => ["initial", "state contract", "emitted commands"].includes(item.name))) return refuse();
  const { machine } = specification;
  if (machine.initialFrom !== undefined || machine.initial.length === 0) return refuse();
  const lower = new Lowering();
  const stateSchema = machine.state as unknown as Schema, commandSchema = machine.command as unknown as Schema;
  const state = lower.fresh(stateSchema), command = lower.fresh(commandSchema);
  const scope: Value = { kind: "object", fields: new Map([["state", state], ["command", command]]) };
  const invariant = (item: typeof specification.invariants[number], value: Value) => lower.rule(item.holds as Rule, value);
  const assumptions = [lower.promise(stateSchema, state), lower.promise(commandSchema, command), ...specification.invariants.map(item => invariant(item, state)), ...lower.safety];
  lower.safety = [];
  const goals = new Map<string, string[]>([["initial", []], ["state contract", []], ["emitted commands", []], ...specification.invariants.map(item => [item.name, []] as [string, string[]])]);
  for (const start of machine.initial) {
    const value = lower.expression(start, scope);
    const initial = [lower.promise(stateSchema, value), ...specification.invariants.map(item => invariant(item, value)), ...lower.safety];
    lower.safety = [];
    goals.get("initial")!.push(and(initial));
  }
  const visit = (update: unknown, path: string): void => {
    const node = nodeOf(update);
    if (node?.kind === "choose") {
      lower.safety = [];
      const guard = lower.rule(node.condition, scope);
      goals.get("state contract")!.push(implies(path, and(lower.safety)));
      visit(node.yes, and([path, guard]));
      visit(node.no, and([path, not(guard)]));
      return;
    }
    if (node !== undefined || typeof update !== "object" || update === null || Array.isArray(update) ||
        Object.getPrototypeOf(update) !== Object.prototype || !Object.hasOwn(update, "state") || Object.hasOwn(update, "effects")) return refuse();
    const record = update as Record<string, unknown>;
    // interpret evaluates all properties, even if the runtime ignores them.
    if (Object.keys(record).some(key => key !== "state" && key !== "commands")) return refuse();
    lower.safety = [];
    const next = lower.expression(record.state, scope);
    const contract = lower.promise(stateSchema, next);
    goals.get("state contract")!.push(implies(path, and([contract, ...lower.safety])));
    lower.safety = [];
    const emits = record.commands === undefined ? [] : record.commands;
    if (!Array.isArray(emits)) return refuse();
    const emitted = emits.map(value => lower.promise(commandSchema, lower.expression(value, scope)));
    goals.get("emitted commands")!.push(implies(path, and([...emitted, ...lower.safety])));
    for (const item of specification.invariants) {
      lower.safety = [];
      const holds = invariant(item, next);
      goals.get(item.name)!.push(implies(path, and([holds, ...lower.safety])));
    }
  };
  visit(machine.update, "true");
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
