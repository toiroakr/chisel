// A deliberately small, typed SMT fragment. Only supported trees are lowered;
// a refusal or a solver failure never establishes a theorem. SMT Int is
// mathematical (not a bitvector), so int64's bounds are explicit obligations.
import { nodeOf } from "./model.js";
import { isTerm, termData } from "./rule.js";
import type { Rule } from "./rule.js";
import type { MachineSpecification } from "./machine-check.js";
import { INT64_MIN, INT64_MAX } from "./exact.js";

type Schema = { readonly kind: string; readonly [key: string]: any };
type Kind = "integer" | "int64" | "boolean" | "text" | "null";
type Scalar = { readonly kind: Kind; readonly text: string };
type Value = Scalar | { readonly kind: "object"; readonly fields: ReadonlyMap<string, Value> };
type Plan = { readonly name: string; readonly query: string };
type Result = { readonly status: "proved" | "undetermined"; readonly reason?: string; readonly refuted?: boolean };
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
const asScalar = (value: Value): Scalar => value.kind === "object" ? refuse() : value;
const numeric = (value: Scalar) => value.kind === "integer" || value.kind === "int64";
const shape = (schema: Schema): Readonly<Record<string, Schema>> => schema.shape;

class Lowering {
  readonly declarations: string[] = [];
  readonly strings = new Map<string, number>();
  private next = 0;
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
      if (!this.strings.has(key)) this.strings.set(key, this.strings.size);
      return scalar("text", String(this.strings.get(key)));
    }
    if (value === null) return scalar("null", "0");
    return refuse();
  }

  fresh(schema: Schema): Value {
    if (schema.kind === "object") return { kind: "object", fields: new Map(Object.entries(shape(schema)).map(([key, child]) => [key, this.fresh(child)])) };
    const kind: Kind = schema.kind === "literal" ? this.literal(schema.value).kind
      : schema.kind === "enum" ? "text"
      : schema.kind === "integer" || schema.kind === "int64" || schema.kind === "boolean" ? schema.kind : refuse();
    const text = `v${this.next++}`;
    this.declarations.push(`(declare-const ${text} ${kind === "boolean" ? "Bool" : "Int"})`);
    return scalar(kind, text);
  }

  place(scope: Value, path: readonly string[], measure: string): Value {
    if (measure !== "value") return refuse();
    for (const key of path) {
      if (scope.kind !== "object") return refuse();
      scope = scope.fields.get(key) ?? refuse();
    }
    return scope;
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
    if (typeof value === "object" && value !== null && Object.getPrototypeOf(value) === Object.prototype) {
      return { kind: "object", fields: new Map(Object.entries(value).map(([key, entry]) => [key, this.expression(entry, scope)])) };
    }
    return this.literal(value);
  }

  choose(guard: string, yes: Value, no: Value): Value {
    if (yes.kind === "object") {
      if (no.kind !== "object" || no.fields.size !== yes.fields.size) return refuse();
      return { kind: "object", fields: new Map([...yes.fields].map(([key, item]) => [key, this.choose(guard, item, no.fields.get(key) ?? refuse())])) };
    }
    if (no.kind !== yes.kind) return refuse();
    return scalar(yes.kind, call("ite", guard, yes.text, no.text));
  }

  rule(rule: Rule, scope: Value): string {
    switch (rule.kind) {
      case "and": return and(rule.rules.map(item => this.rule(item, scope)));
      case "or": return or(rule.rules.map(item => this.rule(item, scope)));
      case "not": return not(this.rule(rule.rule, scope));
      case "compare": {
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

async function native(query: string, binary: string, timeout: number): Promise<string> {
  const { spawn } = await import("node:child_process");
  return new Promise((resolve, reject) => {
    const child = spawn(binary, ["-in", "-smt2"], { stdio: ["pipe", "pipe", "pipe"] });
    let out = "", err = "";
    const timer = setTimeout(() => child.kill("SIGKILL"), timeout);
    child.stdout.on("data", chunk => { out += String(chunk); });
    child.stderr.on("data", chunk => { err += String(chunk); });
    child.on("error", error => { clearTimeout(timer); reject(error); });
    child.on("close", code => { clearTimeout(timer); resolve(code === 0 && !err.trim() ? out.trim() : "unknown"); });
    child.stdin.on("error", () => {});
    child.stdin.end(`(set-option :timeout ${timeout})\n${query}\n(check-sat)\n`);
  });
}

// The WASM package uses native Node worker threads. Isolate it in a fresh
// Node process so a worker failure cannot crash the application, and so
// flags such as --input-type=module are not inherited by those workers.
const WASM_RUNNER = `
const fs = require("node:fs");
(async () => {
  const { init, killThreads } = await import(process.argv[1]);
  const { plans, timeout } = JSON.parse(fs.readFileSync(0, "utf8"));
  const api = await init();
  try {
    const { Solver } = new api.Context("chisel");
    const verdicts = [];
    for (const query of plans) {
      const solver = new Solver();
      solver.set("timeout", timeout);
      solver.fromString(query);
      const verdict = await solver.check();
      verdicts.push(verdict);
      if (verdict !== "unsat") break;
    }
    process.stdout.write(JSON.stringify(verdicts));
  } finally {
    await killThreads(api.em);
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
`;

async function wasm(plans: Plan[], timeout: number): Promise<string[]> {
  const { spawn } = await import("node:child_process");
  // Resolve from this package, rather than the caller's current directory.
  const path = import.meta.resolve("z3-solver");
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, ["--eval", WASM_RUNNER, path], { stdio: ["pipe", "pipe", "pipe"] });
    let out = "", err = "";
    // Allow time to load WASM, but never wait indefinitely for a bad worker.
    const timer = setTimeout(() => child.kill("SIGKILL"), Math.min(2_147_483_647, 5000 + timeout * plans.length));
    child.stdout.on("data", chunk => { out += String(chunk); });
    child.stderr.on("data", chunk => { err += String(chunk); });
    child.on("error", error => { clearTimeout(timer); reject(error); });
    child.on("close", code => {
      clearTimeout(timer);
      if (code !== 0) { reject(new Error(err.slice(0, 500) || "WASM solver did not finish")); return; }
      try {
        const result: unknown = JSON.parse(out);
        if (!Array.isArray(result) || !result.every(item => ["sat", "unsat", "unknown"].includes(item))) throw new Error("Unexpected solver response");
        resolve(result as string[]);
      } catch (error) { reject(error); }
    });
    child.stdin.on("error", () => {});
    child.stdin.end(JSON.stringify({ plans: plans.map(plan => plan.query), timeout }));
  });
}

// A native Z3 executable is optional; npm users can use the bundled WASM
// solver. A missing executable, timeout, SAT or unknown is never a proof.
export async function proveMachineSmt<State, Command>(specification: MachineSpecification<State, Command>, timeoutMs = 30000): Promise<Result | undefined> {
  let plans: Plan[];
  try { plans = plansFor(specification); } catch (error) { if (error instanceof Refusal) return undefined; throw error; }
  const timeout = Number.isSafeInteger(timeoutMs) && timeoutMs > 0 ? Math.min(timeoutMs, 2_147_483_647) : 30000;
  const binary = process.env.CHISEL_Z3;
  try {
    const verdicts: string[] = [];
    if (binary === undefined) verdicts.push(...await wasm(plans, timeout));
    else for (const plan of plans) {
      const verdict = await native(plan.query, binary, timeout);
      verdicts.push(verdict);
      if (verdict !== "unsat") break;
    }
    for (const [index, plan] of plans.entries()) {
      const verdict = verdicts[index];
      if (verdict !== "unsat") return { status: "undetermined", reason: `${plan.name}: Z3 returned ${verdict === "sat" ? "sat (a possible counterexample)" : "unknown"}` };
    }
    return { status: "proved" };
  } catch (error) {
    return { status: "undetermined", reason: `Z3 could not complete the proof: ${error instanceof Error ? error.message : String(error)}` };
  }
}
