import { externalWrites, type ExternalWrite } from "./external.js";
import { listedStarts } from "./initial.js";
import { effectMoves, written } from "./interleave.js";
import { interleavingInternals } from "./lean-interleave.js";
import { STANDARD_AXIOMS } from "./lean-machine.js";
import { leanInternals } from "./lean-prove.js";
import type { LeanOptions } from "./lean-prove.js";
import { evaluateCommand, MachineLimitError, positiveLimit, runMachine } from "./machine.js";
import type { Machine, EvaluatedCommand, MachineStep } from "./machine.js";
import { nodeOf } from "./model.js";
import { isTerm, termData } from "./rule.js";
import type { Rule } from "./rule.js";
import type { Schema } from "./schema.js";
import { checks } from "./world.js";
import type { Invariant } from "./world.js";

export interface InterleavingSafetyOptions<State> extends Pick<LeanOptions, "lean" | "timeoutMs"> {
  readonly domainLimit?: number;
  /** Atomic environment writes allowed between any two steps. Even an equal-value write invalidates earlier reads. */
  readonly external?: readonly ExternalWrite<State>[];
}

export type InterleavingSafetyProof<State, Command> =
  | { readonly status: "proved"; readonly source: string; readonly axioms: readonly string[];
      readonly region: readonly State[]; readonly commands: readonly Command[]; readonly invariants: readonly string[] }
  | { readonly status: "undetermined"; readonly reason: string; readonly source?: string };

const { text, checkSource } = leanInternals;
const { library, list, state, scalar, record, index, exhaustive } = interleavingInternals;
const command = (i: number) => `c${i}`;
const ops = { "==": "eq", "!=": "ne", ">": "gt", ">=": "ge", "<": "lt", "<=": "le" };

function object(value: unknown): Record<string, unknown> {
  if (!value || typeof value !== "object" || isTerm(value) || nodeOf(value) || Object.getPrototypeOf(value) !== Object.prototype) {
    throw new Error("Expected a plain record in the interleaving model");
  }
  return value as Record<string, unknown>;
}

function integer(value: unknown): string {
  if (typeof value !== "number" || !Number.isSafeInteger(value)) throw new Error("Expected an integral linear term");
  return `(${value})`;
}

// Compile the symbolic update independently of evaluateCommand. Invariants
// read the state directly, while updates read { state, command }.
function position(path: readonly string[], measure: string, invariant: boolean): string {
  const [root, ...keys] = invariant ? ["state", ...path] : path;
  if ((root !== "command" && root !== "state") || measure !== "value" || keys.length !== 1) {
    throw new Error("Safety proofs read scalar fields of state and command records");
  }
  return `⟨.${root}, ${list(keys.map(text))}⟩`;
}

function term(value: unknown, invariant: boolean): string {
  if (!isTerm(value)) return `.lit (${scalar(value)})`;
  const data = termData(value);
  if (data.kind === "position") return `.pos ${position(data.path, data.measure, invariant)}`;
  if (data.kind === "linear") {
    const parts = data.parts.map(p => `⟨${integer(p.coefficient)}, ${position(p.path, p.measure, invariant)}⟩`);
    return `.linear ${list(parts)} ${integer(data.constant)}`;
  }
  throw new Error(`Unsupported safety term: ${data.kind}`);
}

function rule(r: Rule | boolean, invariant = false): string {
  if (typeof r === "boolean") return `.cmp .eq (.lit (.bool ${r})) (.lit (.bool true))`;
  switch (r.kind) {
    case "compare": return `.cmp .${ops[r.operator]} (${term(r.left, invariant)}) (${term(r.right, invariant)})`;
    case "not": return `.not (${rule(r.rule, invariant)})`;
    case "and": case "or":
      return r.rules.map(item => rule(item, invariant)).reduce((a, b) => `.${r.kind} (${a}) (${b})`);
    default: throw new Error(`Unsupported safety rule: ${r.kind}`);
  }
}

function choose(value: unknown, leaf: (v: unknown) => string): string {
  const node = nodeOf(value);
  if (node?.kind === "choose") {
    return `.choose (${rule(node.condition)}) (${choose(node.yes, leaf)}) (${choose(node.no, leaf)})`;
  }
  return leaf(value);
}

function expr(value: unknown): string {
  return choose(value, v => {
    const op = nodeOf(v);
    if (op?.kind === "operation" && (op.operator === "add" || op.operator === "subtract" || op.operator === "multiply")) {
      const name = { add: "add", subtract: "sub", multiply: "mul" }[op.operator];
      return `.arith .${name} (${expr(op.left)}) (${expr(op.right)})`;
    }
    return `.term (${term(v, false)})`;
  });
}

function field(value: unknown, key: string): string {
  return choose(value, v => {
    if (isTerm(v)) {
      const data = termData(v);
      if (data.kind === "position" && data.measure === "value" && data.path.length === 1 && data.path[0] === "state") {
        return `.term (.pos ⟨.state, [${text(key)}]⟩)`;
      }
    }
    return expr(object(v)[key]);
  });
}

const fields = (keys: string[], value: (key: string) => string) => list(keys.map(k => `(${text(k)}, ${value(k)})`));
const literal = (v: unknown, keys = Object.keys(object(v))) => {
  const values = record(v, keys);
  return list(keys.map((k, i) => `(${text(k)}, ${values[i]})`));
};
const writes = (keys?: readonly string[]) => keys ? `some ${list(keys.map(text))}` : "none";

function compile<C>(update: unknown, keys: string[], schema: Schema<C>, domain: C[]) {
  const shapes: string[] = [];
  const effect = (item: unknown) => {
    const e = object(item);
    const after = fields(keys, k => field(e.state, k));
    const failure = Object.hasOwn(e, "failure") ? `some ${fields(keys, k => field(e.failure, k))}` : "none";
    if (e.writes !== undefined && (!Array.isArray(e.writes) || e.writes.some(k => !keys.includes(k)))) {
      throw new Error("Unknown effect write field");
    }
    if (e.ifUnchanged !== undefined && typeof e.ifUnchanged !== "boolean") throw new Error("Expected a static guard");
    return `{ after := ${after}, failure := ${failure}, writes := ${writes(e.writes as string[] | undefined)}, ifUnchanged := ${e.ifUnchanged ?? false} }`;
  };
  // A choice in an individual slot can change its write keys or guard.
  // Split at the first such slot until every leaf has a static shape.
  const shape = (plan: unknown[]): string => {
    const i = plan.findIndex(item => nodeOf(item)?.kind === "choose");
    if (i >= 0) return choose(plan[i], item => shape(plan.with(i, item)));
    if (shapes.length >= 1024) throw new Error("More than 1024 effect plan alternatives");
    const tag = `"p${shapes.length}"`;
    shapes.push(`(${tag}, some ${list(plan.map(effect))})`);
    return `.term (.lit (.tag ${tag}))`;
  };
  const selector = choose(update, answer => {
    if (!Object.hasOwn(object(answer), "effects")) return '.term (.lit (.tag "direct"))';
    return choose(object(answer).effects, plan => {
      if (!Array.isArray(plan)) throw new Error("Expected a finite list of effects");
      return shape(plan);
    });
  });
  const direct = fields(keys, k => choose(update, answer => {
    const row = object(answer);
    return Object.hasOwn(row, "effects") ? ".term (.lit .null)" : field(row.state, k);
  }));
  const emit = choose(update, answer => choose(object(answer).commands, commands => {
    if (commands === undefined) return ".term (.lit (.arr []))";
    if (!Array.isArray(commands)) throw new Error("Expected a list of literal emitted commands");
    // Lean records are ordered lists. Use the same field order as the parsed command.
    const items = commands.map(c => {
      for (const v of Object.values(object(c))) scalar(v);
      const parsed = schema.parse(c);
      if (!parsed.success) throw new Error("Invalid literal emitted command");
      return `.obj ${command(index(domain, parsed.value, "Literal emitted command"))}`;
    });
    return `.term (.lit (.arr ${list(items)}))`;
  }));
  return `  update := ${direct}
  shapes := ${list(shapes)}
  interleaveSelector := some (${selector})
  emit := ${emit}`;
}

type StateIndex<S> = (value: S, label: string) => number;

function stateIndex<S>(states: S[], keys: string[]): StateIndex<S> {
  const key = (value: S) => JSON.stringify(record(value, keys));
  const ids = new Map(states.map((value, i) => [key(value), i]));
  return (value, label) => {
    const i = ids.get(key(value));
    if (i === undefined) throw new Error(`${label} is outside the enumerated domain`);
    return i;
  };
}

// Visit each new state once as a plan origin and once as a current state.
// An unguarded write can commit against both earlier and later discoveries.
function regionOf<S, C>(states: S[], id: StateIndex<S>, starts: number[], table: EvaluatedCommand<S, C>[][],
  external: (readonly [number, number])[]) {
  const region = new Set(starts);
  const edges = states.map(() => [] as number[]);
  for (const [from, to] of external) edges[from]!.push(to);
  const visited: number[] = [];
  const pending: ((now: number) => void)[] = [];
  for (const origin of region) {
    for (const to of edges[origin]!) region.add(to);
    for (const commit of pending) commit(origin);
    visited.push(origin);
    for (const row of table[origin]!) {
      if (!row.effects) region.add(id(row.state as S, "Direct update"));
      for (const [i, e] of (row.effects ?? []).entries()) {
        // Both sequential runners commit whole states, even with explicit writes.
        region.add(id(e.state, "Effect result"));
        if (e.failure !== undefined) region.add(id(e.failure, "Effect failure"));
        const seen = i === 0 ? states[origin]! : row.effects![i - 1]!.state;
        const commit = (now: number) => {
          const result = written(seen, states[now]!, e.state, e.writes);
          region.add(id(result.state, `Concurrent write of ${e.name}`));
        };
        if (e.ifUnchanged) commit(origin);
        else {
          for (const now of visited) commit(now);
          pending.push(commit);
        }
      }
    }
  }
  return region;
}

// Exercise the actual runner at every fault point. Stopping at the next
// command boundary also works for cycles. A successful emission is the
// only case where follow reaches that boundary with work outstanding.
function observedOutcomes<S, C>(machine: Machine<S, C>, before: S, input: C, row: EvaluatedCommand<S, C>,
  emits: string, id: StateIndex<S>): string {
  const n = row.effects?.length ?? 0;
  const expected = n ? 2 * n + 2 : 1;
  // Visit one choice at a time so the generator never retains a quadratic
  // collection of choice tapes and performed-effect prefixes.
  return list(Array.from({ length: expected }, (_, i) => {
    const pending = i === 0 && row.commands.length > 0;
    let steps: readonly MachineStep<S, C>[];
    try {
      steps = runMachine(machine, before, input, {
        maxCommands: 1,
        dies: ({ completed }) => i === 2 * completed + 1,
        fails: ({ index }) => i === 2 * index + 2,
      }).steps;
      if (pending) throw new Error("Expected pending work after a successful command");
    } catch (error) {
      if (!pending || !(error instanceof MachineLimitError)) throw error;
      steps = error.steps;
    }
    if (steps.length !== 1) throw new Error("Could not observe a complete command at a fault boundary");
    const step = steps[0]!;
    const died = step.died !== undefined;
    const failed = step.performed?.at(-1)?.outcome === "failed";
    if (died !== (i % 2 === 1) || failed !== (i > 0 && i % 2 === 0) ||
        (step.performed?.length ?? 0) !== (i === 0 ? n : Math.floor(i / 2)) ||
        (died && step.died!.after !== Math.floor(i / 2))) {
      throw new Error("Fault point disagrees with the command plan");
    }
    return `⟨${state(id(step.after, "Runtime outcome"))}, ${i === 0 ? emits : "[]"}, ${failed || died}, ${died}⟩`;
  }));
}

function proofSource<S, C>(machine: Machine<S, C>, laws: readonly Invariant[], states: S[], commands: C[],
  starts: number[], external: (readonly [number, number])[], table: EvaluatedCommand<S, C>[][], region: Set<number>,
  keys: string[], id: StateIndex<S>): string {
  const definitions = states.map((s, i) => `def ${state(i)} : Rec := ${literal(s, keys)}`);
  definitions.push(...commands.map((c, i) => `def ${command(i)} : Rec := ${literal(c)}`));
  const compiled = compile(machine.update, keys, machine.command, commands);
  definitions.push(...laws.map((law, i) => `def law${i} : Rule := ${rule(law.holds as Rule, true)}`));
  const matches: string[] = [];
  for (const [s, rows] of table.entries()) {
    for (const [c, row] of rows.entries()) {
      const args = `${state(s)} ${command(c)}`;
      const emits = list(row.commands.map(v => command(index(commands, v, "Emitted command"))));
      const answer = row.effects
        ? `.plan ${list(row.effects.map(e => `⟨${state(id(e.state, "Effect state"))}, ${writes(e.writes)}, ${e.ifUnchanged}⟩`))} ${emits}`
        : `.now ${state(id(row.state as S, "Next state"))} ${emits}`;
      const outcomes = (row.effects ?? []).flatMap(e => [state(id(e.state, "Effect state")),
        ...(e.failure === undefined ? [] : [state(id(e.failure, "Failure state"))])]);
      matches.push(`example : model.ians ${args} = some (${answer}) := by rfl`,
        `example : model.translate.tians (encFields ${state(s)}) (encFields ${command(c)}) = some (IAns.enc (${answer})) := by rfl`,
        `example : Safety.outcomes model ${args} = ${list(outcomes)} := by rfl`,
        `example : FaultTrace.source model ${args} = ${observedOutcomes(machine, states[s]!, commands[c]!, row, emits, id)} := by rfl`);
      // Compare every native decision slot, including a changed version
      // with the same value (ABA). Direct and empty starts have no slots.
      const effects = row.effects;
      if (region.has(s) && effects?.length) {
        const compare = (now: number, stale: boolean) => {
          const slots = effects.map((effect, i) => {
            const seen = i === 0 ? states[s]! : effects[i - 1]!.state;
            const last = i === effects.length - 1;
            const moves = effectMoves(seen, states[now]!, effect, stale, last, true);
            return list(moves.map(({ action, state: after, wrote }) => {
              const success = action === "write";
              return `⟨.${action}, ${state(id(after, "Effect outcome"))}, ${wrote}, ${success && !last}, ${success && last ? emits : "[]"}⟩`;
            }));
          });
          const begin = stale ? "[]" : `[⟨.read, ${state(s)}, false, true, []⟩]`;
          matches.push(`example : EffectTrace.source model ${args} ${state(now)} ${stale} = some ${list([begin, ...slots])} := by rfl`);
        };
        compare(s, false);
        for (const now of region) compare(now, true);
      }
    }
    for (const [i, law] of laws.entries()) {
      const result = checks(law.holds, states[s]);
      if (!result && region.has(s)) throw new Error(`Invariant ${law.name} fails in the conservative region at state ${s}`);
      matches.push(`example : law${i}.ts { state := ${state(s)}, command := [] } = ${result} := by rfl`,
        `example : law${i}.translate.eval { state := encFields ${state(s)}, command := [] } = some ${result} := by rfl`);
    }
  }
  return `${library(true)}
open ChiselTla
namespace Generated
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

${definitions.join("\n")}

def model : Machine where
  keys := ${list(keys.map(text))}
  states := ${list(states.map((_, i) => state(i)))}
  initial := ${list(starts.map(state))}
  commands := ${list(commands.map((_, i) => command(i)))}
${compiled}
  invariants := ${list(laws.map((_, i) => `law${i}`))}

def environment : Safety.Environment := ${list(external.map(([a, b]) => `(${state(a)}, ${state(b)})`))}
def region : List Rec := ${list([...region].map(state))}

${matches.join("\n")}

theorem verified : Safety.Guarantee model environment ∧ FaultTrace.Guarantee model region ∧
    EffectTrace.Guarantee model region ∧ EffectTrace.MixedGuarantee model environment region ∧
    EffectTrace.ClockGuarantee model environment region := by
  have valid : Safety.Valid model environment region := by decide
  have rows : EffectTrace.Rows model region := by decide
  have compat : EffectTrace.Compatible environment region := by decide
  exact ⟨Safety.sound (by decide) valid (by decide), FaultTrace.sound valid (by decide),
    EffectTrace.sound valid rows, EffectTrace.mixed_sound valid rows compat,
    EffectTrace.clock_sound valid rows compat⟩

theorem safety : Safety.Guarantee model environment := verified.1
theorem faultTraces : FaultTrace.Guarantee model region := verified.2.1
theorem effectTraces : EffectTrace.Guarantee model region := verified.2.2.1
theorem mixedTraces : EffectTrace.MixedGuarantee model environment region := verified.2.2.2.1
theorem clocks : EffectTrace.ClockGuarantee model environment region := verified.2.2.2.2

#print axioms verified
end Generated
`;
}

/** Prove invariants of all finite interleaving prefixes. Includes declared
 * failure states, interruption between writes and the supplied environment.
 * Compares fault traces both at whole-command boundaries and between individual effects.
 * Does not prove termination or validate an external implementation. */
export async function proveInterleavingSafety<S, C>(machine: Machine<S, C>, laws: readonly Invariant[],
  options: InterleavingSafetyOptions<NoInfer<S>> = {}): Promise<InterleavingSafetyProof<S, C>> {
  try {
    if (!laws.length || laws.some(law => law.kind !== "invariant")) throw new Error("Expected at least one state invariant");
    const invariants = laws.map(law => law.name);
    const limit = positiveLimit(options.domainLimit, 32, "domainLimit");
    const states = exhaustive<S>(machine.state, limit, "state");
    const commands = exhaustive<C>(machine.command, limit, "command");
    const keys = Object.keys((machine.state as { shape?: object }).shape ?? {});
    if (!keys.length || keys.includes("__proto__")) throw new Error("Expected a nonempty record state without __proto__");
    const id = stateIndex(states, keys);
    for (const command of commands) for (const [key, value] of Object.entries(object(command))) {
      if (Object.is(value, -0)) throw new Error(`Command field ${key} accepts -0, which can change inferred writes`);
    }
    const initial = listedStarts(machine, "proveInterleavingSafety", limit, { signedZero: true });
    const starts = initial.map(s => id(s, "Initial state"));
    if (!starts.length) throw new Error("No initial states");
    const external = externalWrites(machine.state, options.external).map(({ before, after }) =>
      [id(before, "External source"), id(after, "External target")] as const);
    const table = states.map(s => commands.map(c => evaluateCommand(machine, s, c)));
    const region = regionOf(states, id, starts, table, external);
    const source = proofSource(machine, laws, states, commands, starts, external, table, region, keys, id);
    const checked = await checkSource(source, [], options);
    if (checked.status === "undetermined") return checked;
    if (checked.axioms.some(name => !STANDARD_AXIOMS.includes(name))) {
      return { status: "undetermined", reason: `Unexpected axioms: ${checked.axioms.join(", ")}`, source };
    }
    return { status: "proved", source, axioms: checked.axioms, region: [...region].map(i => states[i]!),
      commands, invariants };
  } catch (error) {
    return { status: "undetermined", reason: error instanceof Error ? error.message : String(error) };
  }
}
