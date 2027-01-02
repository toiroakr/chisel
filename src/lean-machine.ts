import { checkMachine, isPlain } from "./machine-check.js";
import { inductionCounterexample } from "./induction.js";
import type { InductionCounterexample } from "./induction.js";
export type { InductionCounterexample } from "./induction.js";
import { withStarts } from "./initial.js";
import { domainOf } from "./domain.js";
import { EvaluationLimit } from "./exact.js";
import { MachineFailure, MachineLimitError, positiveLimit, runMachineOutcomes } from "./machine.js";
import type { MachineStep } from "./machine.js";
import { checks } from "./world.js";
import type { MachineSpecification, MachineTrace } from "./machine-check.js";
import type { Invariant, Transition } from "./world.js";
import { isEffectRecord } from "./machine.js";
import { nodeOf } from "./model.js";
import { leanInternals } from "./lean-prove.js";
import type { LeanHypothesis, LeanOptions, LeanScope } from "./lean-prove.js";
import { refuseUnread } from "./machine-refine.js";

// `proveMachine(specification, { backend: "lean" })`: the invariants and transition properties of a machine as Lean theorems over every value of
// its state and command schemas, written with the translation `lean-prove.ts` already has. An obligation counts only when Lean closes it on its
// standard axioms; a refusal of the translation, a failed search, a missing `lean` and a `sorry` all leave it `undetermined`, with the reason.

const { newScope, assemble, proposition, constructed, bound, chosen, promises, functionsOf, withLocal, withSelf, walkFacts, closed, checkSource, tyText, fieldsOf, project, Refusal, SYNTHESIS } = leanInternals;

interface AnySchema { readonly kind: string; readonly [key: string]: any }

export const STANDARD_AXIOMS: readonly string[] = ["propext", "Classical.choice", "Quot.sound"];

export interface LeanMachineOptions extends LeanOptions {
  // How many obligations run in one `lean` each at the same time (default 4).
  readonly concurrency?: number;
  // The bounded checker is run first, and a violation it finds is `broken` with its trace (default true).
  readonly search?: boolean;
  // How many states, and how many commands, the search for a counterexample to induction enumerates (default 10000 each).
  readonly domainLimit?: number;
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
  | { readonly status: "undetermined"; readonly backend: "lean"; readonly obligations: readonly LeanObligation[]; readonly reason: string; readonly induction?: InductionCounterexample };

const conjunction = (parts: readonly string[]) => parts.length === 0 ? "True" : parts.join(" ∧ ");
// A search that runs past Lean's own budget fails the whole proof rather than the one attempt; `timeoutMs` is the limit a caller sets.
const HEARTBEATS = `${SYNTHESIS}set_option maxHeartbeats 2000000\nset_option linter.all false\n`;
const CLOSED = "first | decide | (simp; done) | grind";
const STEP = "first | ((try dsimp only); (repeat' split) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind) | grind";

// The choices of an update are taken apart one by one around a statement that is not written out until its one next state is known, which keeps
// each case as small as what it writes: a field the step leaves alone is the promise it was, and the rest is a search.
const ITE_IND = `theorem ite_ind {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α} (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
`;

// A fold that appends one element a step is a `map`, and one that leaves out the first element a condition holds of is `eraseP`: Lean's library
// knows how those two meet, which no search works out from the folds as they are written.
const WALK_FORMS = `theorem length_zero {α : Type} (xs : List α) : ((xs.length : Int) = 0) = (xs = []) := by simp
theorem same_option {α : Type} (a b : Option α) :
    (((a.isSome = true) ∧ (b.isSome = true) ∧ (∀ v, a = some v → ∀ w, b = some w → v = w)) ∨ ((¬ (a.isSome = true)) ∧ (¬ (b.isSome = true)))) = (a = b) := by
  cases a <;> cases b <;> simp
theorem foldl_snoc {α β : Type} (f : α → β) (xs : List α) (init : List β) :
    List.foldl (fun a x => a ++ [f x]) init xs = init ++ List.map f xs := by
  induction xs generalizing init with
  | nil => simp
  | cons x t ih => simp [ih]
theorem foldl_taken {α : Type} (p : α → Prop) [DecidablePred p] (xs k : List α) :
    List.foldl (fun (a : Bool × List α) x => if (¬ (a.1 = true)) ∧ p x then (true, a.2) else (a.1, a.2 ++ [x])) (true, k) xs = (true, k ++ xs) := by
  induction xs generalizing k with
  | nil => simp
  | cons x t ih => simp at ih; simp [ih]
theorem foldl_take {α : Type} (p : α → Prop) [DecidablePred p] (xs k : List α) :
    List.foldl (fun (a : Bool × List α) x => if (¬ (a.1 = true)) ∧ p x then (true, a.2) else (a.1, a.2 ++ [x])) (false, k) xs = (xs.any (fun x => decide (p x)), k ++ xs.eraseP (fun x => decide (p x))) := by
  induction xs generalizing k with
  | nil => simp
  | cons x t ih =>
    by_cases h : p x
    · have := foldl_taken p t k
      simp at this
      simp [h, this]
    · simp at ih
      simp [h, ih]
theorem foldl_take_false {α : Type} (p : α → Prop) [DecidablePred p] (xs k : List α) :
    List.foldl (fun (a : Bool × List α) x => if (a.1 = false) ∧ p x then (true, a.2) else (a.1, a.2 ++ [x])) (false, k) xs = (xs.any (fun x => decide (p x)), k ++ xs.eraseP (fun x => decide (p x))) := by
  have := foldl_take p xs k
  simpa using this
`;
// The element a condition first holds of, left out by its place: one walk counts to it (`findIndex`), and another keeps every element whose place
// is not that one. It is `eraseP` again. Written only where a walk counts.
const COUNTED = `theorem ite_held {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by simp [h]
theorem ite_failed {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by simp [h]
theorem index_kept {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) (i h : Int) (hh : 0 ≤ h) :
    (List.foldl (fun (a : Int × Int) x => if a.2 ≥ 0 then (a.1 + 1, a.2) else if p x then (a.1 + 1, a.1) else (a.1 + 1, a.2)) (i, h) xs).2 = h := by
  induction xs generalizing i with
  | nil => simp
  | cons x t ih => simp only [List.foldl_cons]; rw [ite_held hh]; exact ih (i + 1)
theorem index_past {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) (i : Int) (hi : 0 ≤ i) :
    ∀ (j g : Int), i < j → (g = -1 ∨ i < g) → i ≠ (List.foldl (fun (a : Int × Int) x => if a.2 ≥ 0 then (a.1 + 1, a.2) else if p x then (a.1 + 1, a.1) else (a.1 + 1, a.2)) (j, g) xs).2 := by
  induction xs with
  | nil => intro j g _ _; simp only [List.foldl_nil]; omega
  | cons y r ih =>
    intro j g h1 h2
    simp only [List.foldl_cons]
    split
    · exact ih _ _ (by omega) h2
    · split
      · exact ih _ _ (by omega) (by omega)
      · exact ih _ _ (by omega) h2
theorem kept_past {α : Type} (t : Int) (xs k : List α) (i : Int) (h : t < i) :
    (List.foldl (fun (a : Int × List α) x => if a.1 ≠ t then (a.1 + 1, a.2 ++ [x]) else (a.1 + 1, a.2)) (i, k) xs).2 = k ++ xs := by
  induction xs generalizing i k with
  | nil => simp
  | cons x s ih => simp only [List.foldl_cons]; rw [ite_held (by omega), ih _ _ (by omega)]; simp
theorem erased_from {α : Type} (p : α → Prop) [DecidablePred p] (xs k : List α) (i : Int) (hi : 0 ≤ i) :
    (List.foldl (fun (a : Int × List α) x => if a.1 ≠ (List.foldl (fun (a : Int × Int) x => if a.2 ≥ 0 then (a.1 + 1, a.2) else if p x then (a.1 + 1, a.1) else (a.1 + 1, a.2)) (i, -1) xs).2 then (a.1 + 1, a.2 ++ [x]) else (a.1 + 1, a.2)) (i, k) xs).2 = k ++ xs.eraseP (fun x => decide (p x)) := by
  induction xs generalizing i k with
  | nil => simp
  | cons x s ih =>
    simp only [List.foldl_cons]
    rw [ite_failed (show ¬ ((-1 : Int) ≥ 0) by decide)]
    by_cases h : p x
    · rw [ite_held h, index_kept p s (i + 1) i hi, ite_failed (by simp), kept_past i s k (i + 1) (by omega)]
      simp [h]
    · rw [ite_failed h, ite_held (index_past p s i hi (i + 1) (-1) (by omega) (by omega)), ih _ _ (by omega)]
      simp [h]
theorem foldl_erase {α : Type} (p : α → Prop) [DecidablePred p] (xs : List α) :
    (List.foldl (fun (a : Int × List α) x => if a.1 ≠ (List.foldl (fun (a : Int × Int) x => if a.2 ≥ 0 then (a.1 + 1, a.2) else if p x then (a.1 + 1, a.1) else (a.1 + 1, a.2)) (0, -1) xs).2 then (a.1 + 1, a.2 ++ [x]) else (a.1 + 1, a.2)) (0, []) xs).2 = xs.eraseP (fun x => decide (p x)) := by
  rw [erased_from p xs [] 0 (by omega)]; rfl
`;
const counts = (...texts: readonly string[]): boolean => texts.some(item => item.includes("List.foldl") && item.includes(".1 + 1)"));

// What a comparison of two walks is left as: lists written out, and conditions of an element with a side that is settled.
const TIDY = "ne_eq, not_true_eq_false, not_false_eq_true, true_and, and_true, false_and, and_false, true_or, false_or, or_false, or_true, false_implies, true_implies, implies_true, List.map_map, Function.comp_def, List.map_nil, List.cons_append, List.nil_append, String.reduceEq, reduceCtorEq";
const LISTS = "List.eraseP_map, List.eraseP_cons, Function.comp_def, -Prod.exists, -Prod.forall";
const WALKED = (counted: boolean): string => `(simp only [length_zero, same_option, ${counted ? "foldl_erase, " : ""}foldl_snoc, foldl_take, foldl_take_false, List.foldl_append, List.foldl_cons, List.foldl_nil, String.reduceEq, reduceCtorEq, false_or, or_false, true_or, or_true, ite_true, ite_false, List.nil_append] at *; first | grind | (simp only [${TIDY}] at *; first | (simp_all [${LISTS}]; done) | (simp_all [${LISTS}]; grind)) | (simp_all [Prod.ext_iff, List.eraseP_map, List.any_map, List.eraseP_cons, Function.comp_def]; done))`;
// What is left of a statement once a field that may be left out is known to be there, or not.
const THERE = "Option.isSome_some, Option.isSome_none, Option.getD_some, Option.some.injEq, forall_eq', reduceCtorEq, Bool.false_eq_true, false_implies, implies_true, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, true_and, and_true, false_and, and_false, ite_true, ite_false";
const byCase = (next: string, type: string, goal: string, known: string, counted: boolean): string => `(obtain ⟨P, hP⟩ : ∃ P : ${type} → Prop, P = fun ${next} => ${goal} := ⟨_, rfl⟩; (suffices P ${next} by rw [hP] at this; exact this); rw [hn]; clear hn ${next}; (try dsimp only); (repeat' (refine ite_ind ?_ ?_ <;> intro _)) <;> (rw [hP]; clear hP P; (try dsimp only)) <;> ${known}(repeat' apply And.intro) <;> first | assumption | omega | grind | ${WALKED(counted)})`;

// The statement over every state a command with effects may end in is a conjunction with a case split inside each part.
const STEP_EACH_END = "first | ((try dsimp only); (repeat' (first | split | apply And.intro)) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind) | grind";

// Two records of one list that share a key are one record, when the keys of the list are distinct.
const KEY_UNIQUE = `theorem key_unique {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hk : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, hk.symm⟩ h.1
    · exact absurd ⟨a, ha, hk⟩ h.1
    · exact ih h.2 ha hb
`;

// A statement about the records of a field, in each case the update splits into: the state is unchanged, or each record that is in both is the same
// or the condition holds. A record the update maps comes from one of the old ones, and any other list is read through the distinct keys.
const PAIRED = "have key := key_unique _ _ ‹(List.map _ _).Nodup›; (repeat' (first | split | apply And.intro)) <;> first | (exact Or.inl rfl) | (right; intro a ha b hb hk; (try dsimp only at hb); first | (simp only [List.mem_map] at hb; obtain ⟨x, hx, rfl⟩ := hb; have := key a x ha hx hk; subst this; dsimp only at *; first | omega | grind) | (have := key a b ha hb hk; simp_all) | grind) | skip";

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
  if (node.kind === "choose") return chosen(node, scope, value => leaves(value, pick, scope));
  if (node.kind === "bind") {
    return bound(node, scope, () => leaves(node.body, pick, scope));
  }
  return refuse(`the node ${node.kind} in an update`);
}

const refuse = (what: string): never => { throw new Refusal(what); };

// The promises a next state or an emitted command must meet are goals: a rule the translation cannot read has to make the obligation undetermined.
function strictly<T>(scope: LeanScope, run: () => T): T {
  scope.strict = true;
  try { return run(); } finally { scope.strict = false; }
}

// The effects an update writes: a list of `effect(...)` records written out, or a choice between such lists.
function effectLists(value: unknown, scope: LeanScope, build: (effects: readonly Record<string, unknown>[]) => string): string {
  if (Array.isArray(value)) {
    if (!value.every(item => isEffectRecord(item))) return refuse("an effect that is not written out as effect(...) (a choice or a bound value in the list of effects)");
    return build(value as Record<string, unknown>[]);
  }
  const node = nodeOf(value);
  if (node?.kind === "choose") return chosen(node, scope, value => effectLists(value, scope, build));
  return refuse("effects that are neither a list written out nor a choice between such lists");
}

export async function proveMachineWithLean<State, Command>(specification: MachineSpecification<State, Command>, options: LeanMachineOptions = {}): Promise<LeanMachineProof> {
  refuseUnread(specification, "proveMachineWithLean");
  if (isPlain(specification)) return { status: "undetermined", backend: "lean", obligations: [], reason: `Machine ${specification.name} is written as a function of values, which is run and never read, so there is nothing in it to prove` };
  const listed = withStarts(specification, positiveLimit(options.domainLimit, 10000, "domainLimit"));
  if ("reason" in listed) return { status: "undetermined", backend: "lean", obligations: [], reason: listed.reason };
  specification = listed.specification;
  const machine = specification.machine;
  const stateSchema = machine.state as unknown as AnySchema;
  const commandSchema = machine.command as unknown as AnySchema;
  const input = { kind: "object", shape: { state: stateSchema, command: commandSchema }, invariants: [] } as never;
  const stateTy = (() => { try { return tyText(stateSchema); } catch { return undefined; } })();
  const commandTy = (() => { try { return tyText(commandSchema); } catch { return undefined; } })();

  const fresh = (): LeanScope => { const scope = newScope(input); scope.used.add("state"); scope.used.add("command"); return scope; };
  const S = "«v_state»", C = "«v_command»", N = "«v_next»";
  // An invariant the translation does not read is not assumed, which only makes what is left to prove stronger; its own obligation stays open.
  const invariantsOn = (scope: LeanScope, state: string): LeanHypothesis[] => specification.invariants.flatMap(item => {
    try { return [{ prop: withSelf({ text: state, schema: stateSchema }, scope, () => proposition(item.holds as never, scope)), label: `invariant ${item.name}` }]; }
    catch (error) { if (error instanceof Refusal) return []; throw error; }
  });
  const nextOf = (scope: LeanScope) => leaves(machine.update, record => {
    if (!Object.hasOwn(record, "state")) return refuse("an update that writes no state");
    return constructed(stateSchema, record.state, scope);
  }, scope);
  const commandsOf = (scope: LeanScope) => leaves(machine.update, record => {
    const list = (emitted: unknown): string => {
      if (Array.isArray(emitted)) return `([${emitted.map(item => constructed(commandSchema, item, scope)).join(", ")}] : List ${commandTy})`;
      const node = nodeOf(emitted);
      if (node?.kind === "choose") return chosen(node, scope, list);
      return refuse("emitted commands that are neither a list nor a choice between lists");
    };
    return list(record.commands === undefined ? [] : record.commands);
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
  // Whether some leaf writes a command that may be emitted: with none, `emitted commands` is a vacuous goal and an unread rule on the command is no gap.
  const emits = (() => {
    let found = false;
    try { leaves(machine.update, record => { if (record.commands !== undefined && !(Array.isArray(record.commands) && record.commands.length === 0)) found = true; return ""; }, fresh()); } catch (error) { if (!(error instanceof Refusal)) throw error; return true; }
    return found;
  })();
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
        : [final, ...failures, ...(specification.crashes ? written.map((_, index) => before(index)) : [])]);
    });
  }, scope);

  interface Run {
    // The state the command starts in keeps the invariants (default true).
    readonly invariants?: boolean;
    // Which states the statement speaks of: none, the one a command without effects leads to (every state with effects, as `which` says).
    readonly next?: "none" | Which;
    // Further facts about the state the command starts in.
    readonly assume?: (scope: LeanScope) => LeanHypothesis[];
    // A proof of the statement in place of the general one, and the lemmas it uses.
    readonly tactic?: string;
    readonly lemmas?: string;
  }

  // A theorem over a state and command that keep the schemas' promises and the invariants, and the state(s) the command leads to.
  const inductive = (name: string, stated: (scope: LeanScope, state: string) => string | readonly string[], run: Run = {}): string => {
    const scope = fresh();
    // Only a walk of the update has facts worked out for it: what a law walks is what there is to prove.
    const aside = <T>(write: () => T): T => {
      const before = new Set(scope.walks.keys());
      try { return write(); } finally { for (const walk of [...scope.walks.keys()]) if (!before.has(walk)) scope.walks.delete(walk); }
    };
    const statement = (given: LeanScope, state: string) => aside(() => stated(given, state));
    const extra = aside(() => [...(run.invariants === false ? [] : invariantsOn(scope, S)), ...(run.assume?.(scope) ?? [])]);
    const which = run.next ?? "ends";
    if (which !== "none" && effectful) {
      const goal = overEnds(scope, which, state => statement(scope, state));
      const { binders, named, preamble, unpack } = assemble(input, scope, extra);
      const walks = walkFacts(scope, named);
      return `${HEARTBEATS}${run.lemmas ?? ""}${walks.lemmas}${preamble}theorem ${name} ${binders} :\n    ${goal} := by\n  ${unpack}${walks.facts}${run.tactic ?? STEP_EACH_END}\n#print axioms ${name}\n`;
    }
    const next = which === "none" ? undefined : nextOf(scope);
    const written = statement(scope, N);
    const parts = typeof written === "string" ? [written] : written;
    const goal = conjunction(parts);
    const proof = run.tactic ?? (parts.length > 1 ? `(refine ⟨${parts.map(() => "?_").join(", ")}⟩) <;> (${STEP})` : STEP);
    const { binders, named, preamble, unpack } = assemble(input, scope, extra);
    const walks = walkFacts(scope, named);
    // An update that asks whether a field is there is proved where it is and where it is not, each with what it holds written out.
    const asked = [...scope.asked].filter(item => !item.includes(N) && !item.includes(".getD") && closed(item)).slice(0, 3);
    const held = `simp only [${asked.map((_, index) => `o${index}`).join(", ")}, ${THERE}]`;
    const apart = asked.length === 0 || next === undefined || run.tactic !== undefined ? "" : [
      ...asked.map((item, index) => `rcases o${index} : ${item} with _ | w${index}`), `(try ${held} at ${[...named.map(item => item.name), "hn"].join(" ")})`, ...walks.names.map(item => `(try ${held} at ${item})`)].join(" <;> ");
    const counted = counts(goal, next ?? "");
    const nextBinders = next === undefined ? "" : ` (${N} : ${stateTy}) (hn : ${N} = ${next})`;
    return `${HEARTBEATS}${run.lemmas ?? ""}${next === undefined || run.tactic !== undefined ? "" : ITE_IND + WALK_FORMS + (counted ? COUNTED : "")}${walks.lemmas}${preamble}theorem ${name} ${binders}${nextBinders} :\n    ${goal} := by\n  ${unpack}${walks.facts}${next === undefined ? proof : run.tactic === undefined ? `first\n  | ${apart === "" ? "" : `(${apart} <;> `}${byCase(N, stateTy!, goal, apart === "" ? "" : `(try ${held}) <;> `, counted)}${apart === "" ? "" : ")"}\n  | (subst hn; ${proof})` : `subst hn\n  ${proof}`}\n#print axioms ${name}\n`;
  };

  const plans: Plan[] = [];

  // The texts the machine starts with, which are what its laws ask JavaScript of there.
  const texts = [...new Set(machine.initial.flatMap(function textsOf(value: unknown): string[] { return typeof value === "string" ? [value.normalize("NFC")] : typeof value === "object" && value !== null ? Object.values(value).flatMap(textsOf) : []; }))];
  plans.push({ name: "initial", build: () => {
    const scope = fresh();
    const goals = machine.initial.flatMap(value => {
      const text = constructed(stateSchema, value, scope);
      return specification.invariants.map(item => withSelf({ text, schema: stateSchema }, scope, () => proposition(item.holds as never, scope)));
    });
    return `${HEARTBEATS}theorem initial ${functionsOf(scope, texts).map(item => `${item} `).join("")}:\n    ${conjunction(goals)} := by\n  ${CLOSED}\n#print axioms initial\n`;
  } });
  plans.push({ name: "state contract", build: () => inductive("state_contract", (scope, state) => {
    const after = strictly(scope, () => promises(stateSchema, state, "state", scope)).filter(item => item.nfc === undefined || scope.nfc);
    return after.map(item => item.prop);
  }, { next: "declared" }) });
  plans.push({ name: "emitted commands", build: () => inductive("emitted_commands", scope => {
    if (!emits) return "True";
    const list = commandsOf(scope);
    const item = "e";
    const after = (emits ? strictly(scope, () => promises(commandSchema, item, "command", scope)) : promises(commandSchema, item, "command", scope)).filter(entry => entry.nfc === undefined || scope.nfc);
    return `∀ ${item}, ${item} ∈ ${list} → ${conjunction(after.map(entry => entry.prop))}`;
  }, { next: "none" }) });
  specification.invariants.forEach(item => plans.push({ name: item.name, build: () => inductive("invariant", (scope, state) =>
    withSelf({ text: state, schema: stateSchema }, scope, () => proposition(item.holds as never, scope))) }));
  // A transition over the records of a field (`each`): the records of the state before and after are paired by the key that names them (`by`, or a
  // record's own keys), and each pair that changed is held to the condition. Two records with one key cannot be paired, which breaks it, so the
  // pairing holds only while the keys stay distinct: that is proved first, by induction (the keys of the initial states, and a step keeps them).
  const pairingOf = (item: Transition) => {
    const each = item.each!;
    const at = each.path.join(".");
    let schema = stateSchema;
    let list = (state: string) => state;
    for (const key of each.path) {
      if (schema.kind !== "object") return refuse(`a transition over the records at ${at}, reached through a field of kind ${schema.kind} (only the fields of objects are walked)`);
      const fields = fieldsOf(schema)!;
      const index = fields.findIndex(field => field.name === key);
      if (index < 0) return refuse(`a transition over the records at ${at}, where the state has no field ${key}`);
      const before = list;
      list = state => project(before(state), index, fields.length);
      schema = fields[index]!.schema;
    }
    if (schema.kind === "record") {
      if (each.by !== undefined) return refuse(`a transition over the records at ${at} paired by ${each.by} (a record is paired by its keys)`);
      return { at, list, key: (record: string) => `(${record}).1`, element: (record: string) => `(${record}).2`, schema: schema.value as AnySchema };
    }
    if (schema.kind !== "array") return refuse(`a transition over ${at}, which is a ${schema.kind}, not an array or a record`);
    const element = schema.element as AnySchema;
    if (element.kind !== "object") return refuse(`a transition over the elements at ${at}, which are a ${element.kind} (only objects are paired)`);
    const fields = fieldsOf(element)!;
    const index = fields.findIndex(field => field.name === each.by);
    if (index < 0) return refuse(`a transition over the elements at ${at} paired by ${each.by}, which they do not declare`);
    const keyKind = fields[index]!.schema.kind;
    if (!["string", "enum", "integer", "int64"].includes(keyKind)) return refuse(`a transition over the elements at ${at} paired by ${each.by}, a ${keyKind} (a key is read as text or a whole number)`);
    return { at, list, key: (record: string) => project(record, index, fields.length), element: (record: string) => record, schema: element };
  };
  specification.transitions.forEach(item => {
    if (item.each === undefined) {
      plans.push({ name: item.name, build: () => inductive("transition", (scope, state) => withLocal("before", { text: S, schema: stateSchema }, scope, () =>
        withLocal("after", { text: state, schema: stateSchema }, scope, () => `(${S} = ${state} ∨ ${proposition(item.holds as never, scope)})`))) });
      return;
    }
    const distinct = (state: string) => { const found = pairingOf(item); return `(List.Nodup (List.map (fun r => ${found.key("r")}) ${found.list(state)}))`; };
    const named = (what: string) => `${item.name}: ${what}`;
    plans.push({ name: named(`keys at ${item.each.path.join(".")} distinct initially`), build: () => {
      const scope = fresh();
      const goals = machine.initial.map(value => distinct(constructed(stateSchema, value, scope)));
      return `${HEARTBEATS}theorem initial_keys ${functionsOf(scope, texts).map(item => `${item} `).join("")}:\n    ${conjunction(goals)} := by\n  ${CLOSED}\n#print axioms initial_keys\n`;
    } });
    const assume = (): ((scope: LeanScope) => LeanHypothesis[]) => () => [{ prop: distinct(S), label: `the keys at ${item.each!.path.join(".")} are distinct` }];
    plans.push({ name: named(`keys at ${item.each.path.join(".")} stay distinct`), build: () => inductive("keys_distinct", (_scope, state) => distinct(state), { assume: assume() }) });
    plans.push({ name: item.name, build: () => {
      const found = pairingOf(item);
      return inductive("transition", (scope, state) => {
        const a = `ra${scope.counter++}`, b = `rb${scope.counter++}`;
        const element = found.schema;
        const condition = withLocal("before", { text: found.element(a), schema: element }, scope, () =>
          withLocal("after", { text: found.element(b), schema: element }, scope, () => proposition(item.holds as never, scope)));
        return `(${S} = ${state} ∨ (∀ ${a}, ${a} ∈ ${found.list(S)} → ∀ ${b}, ${b} ∈ ${found.list(state)} → ${found.key(a)} = ${found.key(b)} → (${found.element(a)} = ${found.element(b)} ∨ ${condition})))`;
      }, { assume: assume(), tactic: PAIRED, lemmas: KEY_UNIQUE });
    } });
  });
  for (const [tag, rule] of Object.entries(specification.requires)) {
    const guard = () => `(${leanTag(commandSchema, C)} = ${JSON.stringify(tag)})`;
    const pre = (scope: LeanScope) => withLocal("state", { text: S, schema: stateSchema }, scope, () => withLocal("command", { text: C, schema: commandSchema }, scope, () => proposition(rule as never, scope)));
    plans.push({ name: `${tag} precondition allows the change`, build: () => inductive("allows", (scope, state) => `(${guard()} → (${S} = ${state} ∨ ${pre(scope)}))`) });
    plans.push({ name: `${tag} precondition forces the change`, build: () => inductive("forces", (scope, state) => `(${guard()} → (¬ ${pre(scope)} ∨ ¬ (${S} = ${state})))`, { next: "final" }) });
  }

  // A violation the bounded checker finds is a real run: `broken` says so with the trace, and no Lean is asked.
  let reachability: "held" | "undetermined" | "skipped" = "skipped";
  if (options.search !== false) {
    const found = checkMachine(specification);
    reachability = found.status === "held" ? "held" : "undetermined";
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
  if (open !== undefined) {
    const induction = inductionOf(specification, results, reachability, options);
    return { status: "undetermined", backend: "lean", obligations: results, reason: `${open.name}: ${open.reason}`, ...(induction === undefined ? {} : { induction }) };
  }
  return { status: "proved", backend: "lean", obligations: results, axioms: [...new Set(results.flatMap(item => item.axioms ?? []))] };
}

function leanTag(schema: AnySchema, command: string): string {
  if (schema.kind !== "variants") return refuse("a precondition of a command that is not a sum");
  return project(command, 0, fieldsOf(schema)!.length);
}

// The invariants Lean left open are searched for a state that satisfies all of them and a command that leaves one: the bounded checker's enumeration, not Lean's.
function inductionOf(specification: MachineSpecification<unknown, unknown>, results: readonly LeanObligation[], reachability: "held" | "undetermined" | "skipped", options: LeanMachineOptions): InductionCounterexample | undefined {
  return inductionCounterexample(specification, results.filter(result => result.status !== "proved").map(result => result.name), reachability, options);
}

