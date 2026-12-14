import * as c from "../../src/index.js";
import { exploreInterleavings, type Joint } from "../../src/interleave.js";
import { checkInterleavingsTla, specifyMachine } from "../../src/verification.js";

// Keep the formula here independent of the Lean fixture in Conformance.lean.
// Each vector replays a path to an edge, including edges to visited states.
const state = c.object({ n: c.int().min(0).max(1), flag: c.boolean() });
const command = c.variants("type", { plan: c.object({}), empty: c.object({}), reset: c.object({}) });
type State = c.Infer<typeof state>;
type Command = c.Infer<typeof command>;
type Frame = { copy: number; action: "start" | "empty" | "now" | "write" | "refuse" };
type Config = Joint<State, Command>;

function project(joint: Config) {
  return {
    state: joint.state, previous: joint.previous, version: joint.version,
    copies: joint.copies.map(({ status, queue, active, started }) => {
      if (status !== "running") return { status };
      if (!active) return { status: "idle", queue, started };
      return {
        status, queue, started, index: active.index, seen: active.seen,
        readVersion: active.readVersion, emits: active.commands,
        plan: active.effects.map(effect => ({
          state: effect.state, guard: effect.ifUnchanged, writes: effect.writes ?? null,
        })),
      };
    }),
  };
}

export function interleavingVectors() {
  const result: { guarded: boolean; start: State; choices: Frame[]; expected: ReturnType<typeof project> }[] = [];
  type Answer = { effects: readonly c.Effect<State>[]; commands: readonly Command[] } | { state: State };
  for (const guarded of [false, true]) {
    const initial = [{ n: 0, flag: false }, { n: 1, flag: true }];
    const starts = new Set(initial.map(s => JSON.stringify(s)));
    const actions = new Set<Frame["action"]>();
    let merged = false;
    const machine = c.machine("interleaving replay", {
      state, command, initial,
      update: (s, cmd) => c.choose<Answer>(cmd.type.$eq("plan"), {
        effects: [
          c.effect<State>("set", { n: 1, flag: s.flag }, { ifUnchanged: guarded }),
          c.effect<State>("mark", { n: 1, flag: true }, { writes: ["flag"] }),
        ],
        commands: [{ type: "empty" }, { type: "reset" }],
      }, c.choose<Answer>(cmd.type.$eq("empty"), { effects: [], commands: [{ type: "reset" }] },
        { state: { n: 0, flag: false } })),
    });
    const copies = [{ type: "plan" }, { type: "plan" }] as const;
    const paths = new Map<Config, { start: State; choices: Frame[] }>();
    const remaining = new Map<string, Set<number>>();
    const report = exploreInterleavings(specifyMachine(machine), { copies, maxCommands: 4 }, (before, after) => {
      const key = JSON.stringify(after);
      if (!remaining.has(key)) {
        remaining.set(key, new Set(after.copies.flatMap((c, i) => c.status === "running" ? [i] : [])));
      } else if (before) {
        merged = true;
      }
      let path: { start: State; choices: Frame[] } = { start: after.state, choices: [] };
      if (!before) {
        if (!starts.delete(JSON.stringify(after.state))) throw new Error("unexpected or duplicate start");
      } else {
        // The native explorer replaces exactly one copy and shares the others.
        const changed = before.copies.flatMap((old, i) => old === after.copies[i] ? [] : [i]);
        const copy = changed[0];
        if (changed.length !== 1 || copy === undefined || !remaining.get(JSON.stringify(before))?.delete(copy)) {
          throw new Error("unexpected or duplicate interleaving step");
        }
        const old = before.copies[copy]!;
        const next = after.copies[copy]!;
        const action = old.active ? (next.status === "refused" ? "refuse" : "write")
          : next.active ? "start" : old.queue[0]!.type === "empty" ? "empty" : "now";
        actions.add(action);
        const parent = paths.get(before)!;
        path = { start: parent.start, choices: [...parent.choices, { copy, action }] };
      }
      paths.set(after, path);
      result.push({ guarded, ...path, expected: project(after) });
    });
    if (starts.size || !merged || actions.has("refuse") !== guarded || actions.size !== (guarded ? 5 : 4)) {
      throw new Error("incomplete interleaving coverage");
    }
    if (report.status !== "held" || remaining.size !== report.states || [...remaining.values()].some(p => p.size)) {
      throw new Error("incomplete interleaving graph");
    }
  }
  return result;
}

// Replay one path per reachable configuration and compare every enabled
// successor, including duplicate writes and edges back to known states.
// The first eight event numbers are the four effect choices for each copy.
// Higher numbers select an external edge in its declared order.
export async function mixedVectors() {
  const zero = { n: 0, flag: false };
  const one = { n: 1, flag: false };
  const external = [
    { before: zero, after: one }, { before: one, after: zero },
    { before: zero, after: zero }, { before: zero, after: one },
  ];
  type Answer = { effects: readonly c.Effect<State>[]; commands: readonly Command[] } | { state: State };
  const machine = c.machine("mixed replay", {
    state, command, initial: [zero],
    update: (s, cmd) => c.choose<Answer>(cmd.type.$eq("plan"), {
      effects: [
        c.effect<State>("set", { n: 1, flag: s.flag }, { ifUnchanged: true, failure: zero }),
        c.effect<State>("mark", { n: 1, flag: true }, { writes: ["flag"] }),
      ],
      commands: [{ type: "reset" }],
    }, { state: zero }),
  });
  // EffectTrace keeps the command at the front until its last effect.
  const snapshot = (x: Config) => ({
    state: x.state, previous: x.previous, version: x.version,
    copies: x.copies.map(({ active, queue, status }) => ({
      queue: active ? [active.command, ...queue] : queue,
      pc: active ? active.index + 1 : 0,
      version: active?.readVersion ?? 0, status,
    })),
  });
  type Edge = { event: number; action: string; next: ReturnType<typeof snapshot> };
  type Row = { path: number[]; current: Edge["next"]; edges: Edge[] };
  const rows = new Map<string, Row>();
  const actions = new Set<string>();
  const copies = [{ type: "plan" }, { type: "plan" }] as const;
  const spec = specifyMachine(machine, {
    invariants: [c.invariant<State>("n stays bounded", s => s.n.$lte(1))],
  });
  const options = { copies, faults: true, external };
  const result = exploreInterleavings(spec, options, (before, after, step) => {
    const current = snapshot(after);
    let path: number[] = [];
    if (before) {
      if (!step) throw new Error("missing event in mixed replay");
      const parent = rows.get(JSON.stringify(before))!;
      const event = step.action === "external" ? 8 + step.index : 4 * step.copy +
        (step.action === "crashed" ? 1 : step.action === "failed" ? 2 : step.action === "writeCrash" ? 3 : 0);
      actions.add(step.action);
      parent.edges.push({ event, action: step.action, next: current });
      path = [...parent.path, event];
    }
    const key = JSON.stringify(after);
    if (!rows.has(key)) rows.set(key, { path, current, edges: [] });
  });
  if (result.status !== "held" || rows.size !== result.states || actions.size !== 8) {
    throw new Error("incomplete mixed replay graph");
  }
  for (const row of rows.values()) row.edges.sort((a, b) => a.event - b.event);
  const tla = await checkInterleavingsTla(spec, options);
  const graph = tla.validation?.interleaving;
  const vectors = [...rows.values()];
  // The validation graph also counts the single Init edge.
  if (tla.status !== "held" || !graph?.complete || graph.configurations !== vectors.length ||
      graph.edges !== 1 + vectors.reduce((n, row) => n + row.edges.length, 0)) {
    throw new Error(`mixed replay differs from TLA+: ${tla.reason ?? JSON.stringify(graph)}`);
  }
  return vectors;
}
