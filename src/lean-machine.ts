import { checkMachine } from "./machine-check.js";
import type { MachineSpecification, MachineTrace } from "./machine-check.js";
import { isEffectRecord } from "./machine.js";
import { nodeOf } from "./model.js";
import { leanInternals } from "./lean-prove.js";
import type { LeanHypothesis, LeanOptions, LeanScope } from "./lean-prove.js";

// `proveMachine(specification, { backend: "lean" })`: the invariants and transition properties of a machine as Lean theorems over every value of
// its state and command schemas, written with the translation `lean-prove.ts` already has. An obligation counts only when Lean closes it on its
// standard axioms; a refusal of the translation, a failed search, a missing `lean` and a `sorry` all leave it `undetermined`, with the reason.

const { newScope, assemble, expression, proposition, constructed, promises, withLocal, withSelf, checkSource, tyText, fieldsOf, project, Refusal } = leanInternals;

interface AnySchema { readonly kind: string; readonly [key: string]: any }

export const STANDARD_AXIOMS: readonly string[] = ["propext", "Classical.choice", "Quot.sound"];

export interface LeanMachineOptions extends LeanOptions {
  // How many obligations run in one `lean` each at the same time (default 4).
  readonly concurrency?: number;
  // The bounded checker is run first, and a violation it finds is `broken` with its trace (default true).
  readonly search?: boolean;
}

export interface LeanObligation {
  readonly name: string;
  readonly status: "proved" | "undetermined";
  readonly reason?: string;
  readonly axioms?: readonly string[];
  readonly ms: number;
  readonly source?: string;
}

export type LeanMachineProof =
  | { readonly status: "proved"; readonly backend: "lean"; readonly obligations: readonly LeanObligation[]; readonly axioms: readonly string[] }
  | { readonly status: "broken"; readonly backend: "lean"; readonly obligations: readonly LeanObligation[]; readonly counterexample: MachineTrace<unknown, unknown>; readonly reason: string }
  | { readonly status: "undetermined"; readonly backend: "lean"; readonly obligations: readonly LeanObligation[]; readonly reason: string };

const conjunction = (parts: readonly string[]) => parts.length === 0 ? "True" : parts.join(" ∧ ");
const CLOSED = "first | decide | (simp; done) | grind";
const STEP = "first | ((try dsimp only); (repeat' split) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind) | grind";

interface Plan {
  readonly name: string;
  readonly build: () => string;
}

// The leaves of an update: a plain `{ state, commands }`, reached through the choices and binds of a model.
function leaves(value: unknown, pick: (record: Record<string, unknown>) => string, scope: LeanScope): string {
  const node = nodeOf(value);
  if (node === undefined) {
    if (isEffectRecord(value)) return refuse("an update that is an effect, not a record with a state or effects");
    if (typeof value !== "object" || value === null || Array.isArray(value)) return refuse("an update that is not a record with a state");
    return pick(value as Record<string, unknown>);
  }
  if (node.kind === "choose") return `(if ${proposition(node.condition, scope)} then ${leaves(node.yes, pick, scope)} else ${leaves(node.no, pick, scope)})`;
  if (node.kind === "bind") {
    const name = `l${scope.counter++}`;
    const value0 = expression(node.value, scope);
    return withLocal(node.name, { text: name, schema: node.schema as AnySchema }, scope, () => `(let ${name} := ${value0}; ${leaves(node.body, pick, scope)})`);
  }
  return refuse(`the node ${node.kind} in an update`);
}

const refuse = (what: string): never => { throw new Refusal(what); };

// The effects an update writes: a list of `effect(...)` records written out, or a choice between such lists.
function effectLists(value: unknown, scope: LeanScope, build: (effects: readonly Record<string, unknown>[]) => string): string {
  if (Array.isArray(value)) {
    if (!value.every(item => isEffectRecord(item))) return refuse("an effect that is not written out as effect(...) (a choice or a bound value in the list of effects)");
    return build(value as Record<string, unknown>[]);
  }
  const node = nodeOf(value);
  if (node?.kind === "choose") return `(if ${proposition(node.condition, scope)} then ${effectLists(node.yes, scope, build)} else ${effectLists(node.no, scope, build)})`;
  return refuse("effects that are neither a list written out nor a choice between such lists");
}

export async function proveMachineWithLean<State, Command>(specification: MachineSpecification<State, Command>, options: LeanMachineOptions = {}): Promise<LeanMachineProof> {
  const machine = specification.machine;
  const stateSchema = machine.state as unknown as AnySchema;
  const commandSchema = machine.command as unknown as AnySchema;
  const input = { kind: "object", shape: { state: stateSchema, command: commandSchema }, invariants: [] } as never;
  const stateTy = (() => { try { return tyText(stateSchema); } catch { return undefined; } })();
  const commandTy = (() => { try { return tyText(commandSchema); } catch { return undefined; } })();

  const fresh = (): LeanScope => { const scope = newScope(input); scope.used.add("state"); scope.used.add("command"); return scope; };
  const S = "«v_state»", C = "«v_command»", N = "«v_next»";
  const invariantsOn = (scope: LeanScope, state: string): LeanHypothesis[] => specification.invariants.map(item => ({
    prop: withSelf({ text: state, schema: stateSchema }, scope, () => proposition(item.holds as never, scope)), label: `invariant ${item.name}` }));
  const nextOf = (scope: LeanScope) => leaves(machine.update, record => {
    if (!Object.hasOwn(record, "state")) return refuse("an update that writes no state");
    return constructed(stateSchema, record.state, scope);
  }, scope);
  const commandsOf = (scope: LeanScope) => leaves(machine.update, record => {
    const list = (emitted: unknown): string => {
      if (Array.isArray(emitted)) return `([${emitted.map(item => constructed(commandSchema, item, scope)).join(", ")}] : List ${commandTy})`;
      const node = nodeOf(emitted);
      if (node?.kind === "choose") return `(if ${proposition(node.condition, scope)} then ${list(node.yes)} else ${list(node.no)})`;
      return refuse("emitted commands that are neither a list nor a choice between lists");
    };
    return list(record.commands ?? []);
  }, scope);

  // Whether some leaf of the update writes `effects`: the state a command ends in is then one of several (each effect may fail), not one expression.
  const effectful = (() => {
    let found = false;
    try { leaves(machine.update, record => { if (Object.hasOwn(record, "effects")) found = true; return ""; }, fresh()); } catch (error) { if (!(error instanceof Refusal)) throw error; }
    return found;
  })();
  // The states a leaf's command may end in. `final`: every effect succeeded (the last effect's state, or the state itself with none); `ends`: also each
  // effect failing (its failure state, else the state before it) and, with `crashes`, the process dying after each; `declared`: every state the
  // effects write, which `follow` reads against the schema before the first effect runs.
  type Which = "final" | "ends" | "declared";
  const overEnds = (scope: LeanScope, which: Which, statement: (state: string) => string | readonly string[]): string => leaves(machine.update, record => {
    const parts = (states: readonly string[]) => conjunction([...new Set(states)].flatMap(state => { const written = statement(state); return typeof written === "string" ? [written] : written; }));
    if (!Object.hasOwn(record, "effects")) {
      if (!Object.hasOwn(record, "state")) return refuse("an update that writes no state");
      return parts([constructed(stateSchema, record.state, scope)]);
    }
    return effectLists(record.effects, scope, effects => {
      const written = effects.map(item => constructed(stateSchema, item.state, scope));
      const before = (index: number) => index === 0 ? S : written[index - 1]!;
      const failures = effects.map((item, index) => Object.hasOwn(item, "failure") ? constructed(stateSchema, item.failure, scope) : before(index));
      const declared = effects.flatMap((item, index) => Object.hasOwn(item, "failure") ? [written[index]!, failures[index]!] : [written[index]!]);
      const final = written.length === 0 ? S : written[written.length - 1]!;
      return parts(which === "final" ? [final] : which === "declared" ? declared
        : [final, ...failures, ...(specification.crashes ? written.slice(0, -1).map((_, index) => before(index)) : [])]);
    });
  }, scope);

  interface Run {
    // The state the command starts in keeps the invariants (default true).
    readonly invariants?: boolean;
    // Which states the statement speaks of: none, the one a command without effects leads to (every state with effects, as `which` says).
    readonly next?: "none" | Which;
    // Further facts about the state the command starts in.
    readonly assume?: (scope: LeanScope) => LeanHypothesis[];
  }

  // A theorem over a state and command that keep the schemas' promises and the invariants, and the state(s) the command leads to.
  const inductive = (name: string, statement: (scope: LeanScope, state: string) => string | readonly string[], run: Run = {}): string => {
    const scope = fresh();
    const extra = [...(run.invariants === false ? [] : invariantsOn(scope, S)), ...(run.assume?.(scope) ?? [])];
    const which = run.next ?? "ends";
    if (which !== "none" && effectful) {
      const goal = overEnds(scope, which, state => statement(scope, state));
      const { binders, preamble, unpack } = assemble(input, scope, extra);
      return `${preamble}theorem ${name} ${binders} :\n    ${goal} := by\n  ${unpack}${STEP}\n#print axioms ${name}\n`;
    }
    const next = which === "none" ? undefined : nextOf(scope);
    const written = statement(scope, N);
    const parts = typeof written === "string" ? [written] : written;
    const goal = conjunction(parts);
    const proof = parts.length > 1 ? `(refine ⟨${parts.map(() => "?_").join(", ")}⟩) <;> (${STEP})` : STEP;
    const { binders, preamble, unpack } = assemble(input, scope, extra);
    const nextBinders = next === undefined ? "" : ` (${N} : ${stateTy}) (hn : ${N} = ${next})`;
    return `${preamble}theorem ${name} ${binders}${nextBinders} :\n    ${goal} := by\n  ${unpack}${next === undefined ? "" : "subst hn\n  "}${proof}\n#print axioms ${name}\n`;
  };

  const plans: Plan[] = [];

  plans.push({ name: "initial", build: () => {
    const scope = fresh();
    const goals = machine.initial.flatMap(value => {
      const text = constructed(stateSchema, value, scope);
      return specification.invariants.map(item => withSelf({ text, schema: stateSchema }, scope, () => proposition(item.holds as never, scope)));
    });
    return `theorem initial ${scope.nfc ? "(nfc : String → String) " : ""}:\n    ${conjunction(goals)} := by\n  ${CLOSED}\n#print axioms initial\n`;
  } });
  plans.push({ name: "state contract", build: () => inductive("state_contract", (scope, state) => {
    const after = promises(stateSchema, state, "state", scope).filter(item => item.nfc === undefined || scope.nfc);
    return after.map(item => item.prop);
  }, { next: "declared" }) });
  plans.push({ name: "emitted commands", build: () => inductive("emitted_commands", scope => {
    const list = commandsOf(scope);
    const item = "e";
    const after = promises(commandSchema, item, "command", scope).filter(entry => entry.nfc === undefined || scope.nfc);
    return `∀ ${item}, ${item} ∈ ${list} → ${conjunction(after.map(entry => entry.prop))}`;
  }, { next: "none" }) });
  specification.invariants.forEach(item => plans.push({ name: item.name, build: () => inductive("invariant", (scope, state) =>
    withSelf({ text: state, schema: stateSchema }, scope, () => proposition(item.holds as never, scope))) }));
  specification.transitions.forEach(item => plans.push({ name: item.name, build: () => {
    if (item.each !== undefined) return refuse("a transition over the records of a field (`each`)");
    return inductive("transition", (scope, state) => withLocal("before", { text: S, schema: stateSchema }, scope, () =>
      withLocal("after", { text: state, schema: stateSchema }, scope, () => `(${S} = ${state} ∨ ${proposition(item.holds as never, scope)})`)));
  } }));
  for (const [tag, rule] of Object.entries(specification.requires)) {
    const guard = () => `(${leanTag(commandSchema, C)} = ${JSON.stringify(tag)})`;
    const pre = (scope: LeanScope) => withLocal("state", { text: S, schema: stateSchema }, scope, () => withLocal("command", { text: C, schema: commandSchema }, scope, () => proposition(rule as never, scope)));
    plans.push({ name: `${tag} precondition allows the change`, build: () => inductive("allows", (scope, state) => `(${guard()} → (${S} = ${state} ∨ ${pre(scope)}))`) });
    plans.push({ name: `${tag} precondition forces the change`, build: () => inductive("forces", (scope, state) => `(${guard()} → (¬ ${pre(scope)} ∨ ¬ (${S} = ${state})))`, { next: "final" }) });
  }

  // A violation the bounded checker finds is a real run: `broken` says so with the trace, and no Lean is asked.
  if (options.search !== false) {
    const found = checkMachine(specification);
    if (found.status === "broken" && found.counterexample !== undefined) {
      return { status: "broken", backend: "lean", obligations: [], counterexample: found.counterexample as MachineTrace<unknown, unknown>, reason: found.counterexample.reason };
    }
  }

  const results: LeanObligation[] = new Array(plans.length);
  let next = 0;
  const worker = async () => {
    while (next < plans.length) {
      const index = next++;
      const plan = plans[index]!;
      const started = Date.now();
      let source: string;
      try { source = plan.build(); } catch (error) {
        if (!(error instanceof Refusal)) throw error;
        results[index] = { name: plan.name, status: "undetermined", reason: `Lean has no translation of ${error.message}`, ms: Date.now() - started };
        continue;
      }
      const checked = await checkSource(source, [], options);
      const stray = checked.status === "proved" ? checked.axioms.filter(axiom => !STANDARD_AXIOMS.includes(axiom)) : [];
      results[index] = checked.status === "proved" && stray.length === 0
        ? { name: plan.name, status: "proved", axioms: checked.axioms, ms: Date.now() - started, source }
        : { name: plan.name, status: "undetermined", reason: checked.status === "proved" ? `the proof rests on axioms beyond Lean's standard ones: ${stray.join(", ")}` : checked.reason, ms: Date.now() - started, source };
    }
  };
  await Promise.all(Array.from({ length: Math.max(1, Math.min(Number.isInteger(options.concurrency) && options.concurrency! > 0 ? options.concurrency! : 4, plans.length)) }, worker));
  const open = results.find(item => item.status !== "proved");
  if (open !== undefined) return { status: "undetermined", backend: "lean", obligations: results, reason: `${open.name}: ${open.reason}` };
  return { status: "proved", backend: "lean", obligations: results, axioms: [...new Set(results.flatMap(item => item.axioms ?? []))] };
}

function leanTag(schema: AnySchema, command: string): string {
  if (schema.kind !== "variants") return refuse("a precondition of a command that is not a sum");
  return project(command, 0, fieldsOf(schema)!.length);
}
