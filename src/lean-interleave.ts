import { readFileSync } from "node:fs";
import { domainOf } from "./domain.js";
import { deepEqual } from "./equal.js";
import { listedStarts } from "./initial.js";
import { written } from "./interleave.js";
import { STANDARD_AXIOMS } from "./lean-machine.js";
import { leanInternals } from "./lean-prove.js";
import type { LeanOptions } from "./lean-prove.js";
import { evaluateCommand, positiveLimit } from "./machine.js";
import type { Machine } from "./machine.js";
import type { AnySchema } from "./schema.js";

export interface InterleavingCompletionOptions extends Pick<LeanOptions, "lean" | "timeoutMs"> {
  readonly domainLimit?: number;
  readonly maxCommands?: number;
  /** Allow a stale guarded write to terminate a copy by refusing it. Default false. */
  readonly allowRefusal?: boolean;
}

export type InterleavingCompletionProof<Command> =
  | { readonly status: "proved"; readonly source: string; readonly axioms: readonly string[];
      readonly allowRefusal: boolean; readonly maxCommands: number;
      /** State count in the exhaustive table, including rows outside the closed set used for budgets. */
      readonly states: number;
      /** The proof uses zero-based command IDs c0, c1, … in this order. */
      readonly commands: readonly Command[] }
  | { readonly status: "undetermined"; readonly reason: string; readonly source?: string };

const { text, checkSource } = leanInternals;
const list = (xs: readonly string[]) => `[${xs.join(", ")}]`;
const command = (i: number) => `[("type", .tag "c${i}")]`;
const state = (i: number) => `s${i}`;

// Make the returned proof independently checkable with just Lean. Read only
// the transitive imports of Certificate, in dependency order, from the package.
function library(safety = false): string {
  const modules = ["Core", "Equal", "Agree", "Machine", "Sound", "Run", "Interleave",
    "Schedule", "Completion", "InterleaveClosure", "Certificate"];
  if (safety) modules.push("InterleaveReplay", "Safety", "OutcomesText", "RuntimeOutcomes", "FaultTrace", "EffectTrace");
  return modules.map(name =>
    readFileSync(new URL(`../lean/ChiselTla/${name}.lean`, import.meta.url), "utf8")
      .replace(/^import ChiselTla\.\w+$/gm, "")).join("\n");
}

function exhaustive<T>(schema: unknown, limit: number, name: "state" | "command"): T[] {
  const domain = domainOf(schema as AnySchema, limit, [], { signedZero: name === "command" });
  if (!domain.exhaustive || !domain.values.length) throw new Error(`Need a nonempty exhaustive ${name} domain within domainLimit (${limit})`);
  return domain.values as T[];
}

function scalar(value: unknown): string {
  if (value === null) return ".null";
  if (typeof value === "boolean") return `.bool ${value}`;
  if (typeof value === "string") return `.tag ${text(value)}`;
  if (typeof value === "number" && Number.isSafeInteger(value) && !Object.is(value, -0)) return `.int (${value})`;
  throw new Error("Expected a boolean, string, null or safe integer other than -0");
}

function record(value: unknown, keys: string[]): string[] {
  if (!value || typeof value !== "object" || Object.getPrototypeOf(value) !== Object.prototype ||
      Object.keys(value).length !== keys.length || !keys.every(k => Object.hasOwn(value, k))) {
    throw new Error("Every state must be a plain record with the same declared fields");
  }
  return keys.map(k => scalar(Reflect.get(value, k)));
}

function index<T>(values: T[], value: T, label: string): number {
  const i = values.findIndex(v => deepEqual(v, value));
  if (i < 0) throw new Error(`${label} is outside the enumerated domain`);
  return i;
}

interface Effect { state: number; guard: boolean; writes?: readonly string[] | undefined }
interface Row { s: number; c: number; next?: number; effects?: Effect[]; emits: number[] }

// Find an inductive set containing every start. Lean checks its closure,
// including merges of an old snapshot with another copy's current state.
function closeStates<State>(states: State[], starts: number[], table: Row[][]) {
  const domain = new Set(starts);
  const successors = states.map(() => new Set<number>());
  const patches = new Map<string, Effect>();
  let previous = 0;
  while (domain.size > previous) {
    previous = domain.size;
    for (const s of domain) for (const rows of table) {
      const { next, effects } = rows[s]!;
      if (next !== undefined) {
        domain.add(next);
        successors[s]!.add(next);
      }
      for (const e of effects ?? []) {
        domain.add(e.state);
        patches.set(JSON.stringify([e.state, e.writes]), e);
      }
    }
    for (const e of patches.values()) for (const seen of domain) for (const now of domain) {
      const patch = written(states[seen]!, states[now]!, states[e.state]!, e.writes);
      const next = index(states, patch.state, "Concurrent patch");
      domain.add(next);
      successors[now]!.add(next);
    }
  }
  return { domain, successors };
}

// Work remaining after a command starts, indexed by command and shared state.
// A direct command pays for children in the new state. Plans must afford them
// at Begin. Any other copy's update must never increase the work of a waiter.
function reserves(table: Row[][], { domain, successors }: ReturnType<typeof closeStates>,
  starts: number[], limit: number): number[][] {
  const costs = table.map(rows => rows.map(() => 0));
  // A dependency path longer than the table repeats a node. A repeated
  // zero-cost segment cannot improve the bound, and a positive cycle has
  // no finite solution. Lean independently checks every inequality.
  for (let round = 0; round <= table.length * domain.size; round++) {
    let changed = false;
    for (const rows of table) for (const s of domain) {
      const { c, next, emits } = rows[s]!;
      const cost = costs[c]!;
      let needed = emits.reduce((sum, d) => sum + 1 + costs[d]![next ?? s]!, 0);
      for (const t of successors[s]!) needed = Math.max(needed, cost[t]!);
      if (!Number.isSafeInteger(needed)) throw new Error("Emission reserve exceeds the safe integer range");
      if (needed <= cost[s]!) continue;
      cost[s] = needed;
      changed = true;
    }
    if (!changed) {
      for (const [c, cost] of costs.entries()) for (const s of starts) {
        if (cost[s]! >= limit) throw new Error(`Command ${c} needs ${cost[s]! + 1} slots, exceeding maxCommands (${limit})`);
      }
      return costs;
    }
  }
  throw new Error("Emission cycle has no finite reserve under concurrent updates");
}

function reserveTerm(costs: number[]): string {
  if (costs.every(n => n === costs[0])) return String(costs[0]);
  return costs.reduceRight((rest, n, s) => `if s = encFields ${state(s)} then ${n} else ${rest}`, "0");
}

function emitProof(keys: string[], states: string[][], starts: number[], table: Row[][],
  domain: Set<number>, costs: number[][], limit: number, allow: boolean): string {
  const fields = (values: string[]) => list(keys.map((key, i) => `(${text(key)}, ${values[i]})`));
  const cases = table.flat();
  const choose = (rows: Row[], value: (r: Row) => string) => {
    const values = rows.map(value);
    if (values.length && values.every(v => v === values[0])) return values[0]!;
    return rows.reduceRight((rest, r, i) =>
      `.choose (atRow ${state(r.s)} "c${r.c}") (${values[i]}) (${rest})`, ".term (.lit .null)");
  };
  const update = (rows: Row[], target: (r: Row) => number) => fields(keys.map((_, k) =>
    choose(rows, r => `.term (.lit (${states[target(r)]![k]}))`)));
  const emissions = (r: Row) => list(r.emits.map(i => `.obj ${command(i)}`));
  const writes = (e: Effect) => e.writes ? `some ${list(e.writes.map(text))}` : "none";
  // A copy chooses its entire plan once, when it reads the state. Distinct
  // tags preserve the difference between a direct update and an empty plan.
  const tag = (r: Row) => `"c${r.c}s${r.s}"`;
  const shapes = cases.flatMap(r => {
    if (!r.effects) return [];
    const plan = r.effects.map(e => {
      const after = fields(states[e.state]!.map(v => `.term (.lit (${v}))`));
      return `{ after := ${after}, failure := none, writes := ${writes(e)}, ifUnchanged := ${e.guard} }`;
    });
    return `(${tag(r)}, some ${list(plan)})`;
  });
  // A missing shape falls back to a direct answer. Direct-only models need no selector.
  const selector = shapes.length
    ? `some (${choose(cases, r => `.term (.lit (.tag ${tag(r)}))`)})`
    : "none";
  // Kernel reduction checks each compiled row against its original answer,
  // independently of the proof that the resulting machine completes.
  const matches = cases.map(r => {
    const answer = r.effects
      ? `.plan ${list(r.effects.map(e => `⟨${state(e.state)}, ${writes(e)}, ${e.guard}⟩`))}`
      : `.now ${state(r.next!)}`;
    return `example : model.ians ${state(r.s)} ${command(r.c)} = some (${answer} ${list(r.emits.map(command))}) := by rfl`;
  });
  return `${library()}
open ChiselTla
namespace Generated
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

${states.map((s, i) => `def ${state(i)} : Rec := ${fields(s)}`).join("\n")}

def atRow (s : Rec) (tag : String) : Rule :=
  .and (.cmp .eq (.pos ⟨.command, ["type"]⟩) (.lit (.tag tag)))
       (.cmp .eq (.pos ⟨.state, []⟩) (.lit (.obj s)))

def model : Machine where
  keys := ${list(keys.map(text))}
  states := ${list([...domain].map(state))}
  initial := ${list(starts.map(state))}
  commands := ${list(table.map((_, i) => command(i)))}
  update := ${update(cases.filter(r => !r.effects), r => r.next!)}
  shapes := ${list(shapes)}
  interleaveSelector := ${selector}
  emit := ${choose(cases, r => `.term (.lit (.arr ${emissions(r)}))`)}
  invariants := []

${matches.join("\n")}

def reserve (s c : TRec) : Nat :=
  letI := Closure.recordEq
  match lookup c "type" with
${costs.map((n, i) => `  | some (.str "c${i}") => ${reserveTerm(n)}`).join("\n")}
  | _ => 0

theorem completion : Certificate.Guarantee model ${limit} ${allow} :=
  Certificate.rankedSound (work := reserve) (by decide)

#print axioms completion
end Generated
`;
}

/** Prove weakly fair completion for any finite list of commands of the
 * enumerated machine, under the successful-effect semantics of checkInterleavings.
 * This does not check application laws, crashes or external execution. */
export async function proveInterleavingCompletion<State, Command>(machine: Machine<State, Command>,
  options: InterleavingCompletionOptions = {}): Promise<InterleavingCompletionProof<Command>> {
  try {
    const limit = positiveLimit(options.domainLimit, 32, "domainLimit");
    const maxCommands = positiveLimit(options.maxCommands, 1000, "maxCommands");
    const allow = options.allowRefusal ?? false;
    if (typeof allow !== "boolean") throw new Error("allowRefusal must be boolean");
    const shape = (machine.state as { shape?: object }).shape;
    const keys = Object.keys(shape ?? {});
    if (!keys.length || keys.includes("__proto__")) throw new Error("Expected a nonempty object state without __proto__");
    const states = exhaustive<State>(machine.state, limit, "state");
    const commands = exhaustive<Command>(machine.command, limit, "command");
    const records = states.map(s => record(s, keys));
    const initial = listedStarts(machine, "proveInterleavingCompletion", limit, { signedZero: true });
    const starts = initial.map(s => index(states, s, "Initial state"));
    if (!starts.length) throw new Error("No initial states");
    const table = commands.map((command, c) => states.map((s0, s): Row => {
      const answer = evaluateCommand(machine, s0, command);
      const emits = answer.commands.map(d => index(commands, d, "Emitted command"));
      if (!answer.effects) return { c, s, emits, next: index(states, answer.state as State, "Next state") };
      const effects = answer.effects.map(e => {
        if (e.ifUnchanged && !allow) throw new Error("Guarded effects may refuse a copy. Set allowRefusal to include explicit refusals");
        if (e.writes?.some(k => !keys.includes(k))) throw new Error(`Effect ${e.name} writes an unknown field`);
        return { state: index(states, e.state, "Effect state"), writes: e.writes, guard: e.ifUnchanged };
      });
      return { c, s, emits, effects };
    }));
    const closed = closeStates(states, starts, table);
    const costs = reserves(table, closed, starts, maxCommands);
    const source = emitProof(keys, records, starts, table, closed.domain, costs, maxCommands, allow);
    const checked = await checkSource(source, [], options);
    if (checked.status === "undetermined") return checked;
    if (checked.axioms.some(name => !STANDARD_AXIOMS.includes(name))) {
      return { status: "undetermined", reason: `Unexpected axioms: ${checked.axioms.join(", ")}`, source };
    }
    return { status: "proved", source, axioms: checked.axioms, allowRefusal: allow, maxCommands, states: states.length, commands };
  } catch (e) {
    return { status: "undetermined", reason: e instanceof Error ? e.message : String(e) };
  }
}

export const interleavingInternals = { library, list, state, scalar, record, index, exhaustive };
