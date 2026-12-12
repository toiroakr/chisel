import { check } from "tla-ts";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { interleavingsToTla } from "../src/tla.js";
import { written } from "../src/interleave.js";
import { render, validateTranslation } from "../src/tla-validate.js";

// The original action remains intact. The extra bit lets TLC run it exactly
// once, even if it stutters. Membership rules out extra successors and the
// number of distinct configurations rules out missing ones.
async function oneStep(source: string, start: string, expected: string, count: number, initial = "TRUE") {
  const probe = [
    source.slice(0, source.lastIndexOf("====")),
    "VARIABLE taken",
    `ProbeInit == /\\ (${start}) /\\ taken = FALSE`,
    "ProbeNext == /\\ ~taken /\\ Next /\\ taken' = TRUE",
    `ProbeOK == IF taken THEN (${expected}) ELSE (${initial})`,
    "====",
  ].join("\n");
  const result = await check({ source: probe, config: "CONSTANT Null = Null INIT ProbeInit NEXT ProbeNext INVARIANT ProbeOK CHECK_DEADLOCK FALSE" });
  return { status: result.status, complete: result.distinctStates === count + 1 };
}
const exact = { status: "success", complete: true };

describe("the actions of the emitted machine", () => {
  const command = c.enum(["issue", "audit", "notify"] as const);
  const state = c.int().min(0).max(2);
  const initial = "state = 0 /\\ previous = 0 /\\ pending = <<>> /\\ depth = 0";
  const queued = (depth: number) => `state = 0 /\\ previous = 2 /\\ pending = <<"issue", "notify">> /\\ depth = ${depth}`;
  const direct = v.specifyMachine(c.machine("queue", {
    state, command, initial: [0],
    update: (_state, cmd) => ({
      state: c.choose<number>(cmd.$eq("issue"), 1, 2),
      commands: c.choose<readonly c.Infer<typeof command>[]>(cmd.$eq("issue"), ["audit"], []),
    }),
  }));
  const source = v.toTla(direct, { maxCommands: 3 }).source;
  const issued = 'state = 1 /\\ pending = <<"audit">>';
  const first = `previous = 0 /\\ depth = 1 /\\ ((${issued}) \\/ (state = 2 /\\ pending = <<>>))`;
  const fifo = 'previous = 0 /\\ depth = 3 /\\ state = 1 /\\ pending = <<"notify", "audit">>';

  it("checks the real Init and both distinct successors, including command emission", async () => {
    expect(await oneStep(source, "Init", first, 2, initial)).toStrictEqual(exact);
    const wrong = source.replace("previous = state /\\ depth = 0", "previous = state /\\ depth = 1");
    expect((await oneStep(wrong, "Init", first, 2, initial)).status).toBe("invariant-violation");
  });

  it("dequeues just the head, appends the emitted commands, and enforces the budget", async () => {
    expect(await oneStep(source, queued(2), fifo, 1)).toStrictEqual(exact);
    expect(await oneStep(source, queued(3), "FALSE", 0)).toStrictEqual(exact);
    const wrong = source.replace("Tail(pending) \\o Step(state, Head(pending)).commands", "Step(state, Head(pending)).commands \\o Tail(pending)");
    expect((await oneStep(wrong, queued(2), fifo, 1)).status).toBe("invariant-violation");
    const missing = source.replace("depth < MaxCommands", "depth + 1 < MaxCommands");
    expect(await oneStep(missing, queued(2), fifo, 1)).toStrictEqual({ status: "success", complete: false });
  });

  it("preserves the tail on failure, discards it on death and emits only on success", async () => {
    const effects = v.specifyMachine(c.machine("queued write", {
      state, command, initial: [0],
      update: () => ({ effects: [c.effect<number>("write", 1, { failure: 2 })], commands: ["audit"] as const }),
    }), { crashes: true });
    const module = v.toTla(effects, { maxCommands: 3 });
    const probe = (text: string) => oneStep(text, queued(2) + " /\\ stopped = FALSE",
      `previous = 0 /\\ depth = 3 /\\ ((~stopped /\\ (${fifo})) \\/ (stopped /\\ state = 2 /\\ pending = <<"notify">>) \\/ (stopped /\\ state \\in {0, 1} /\\ pending = <<>>))`, 4);
    expect(await probe(module.source)).toStrictEqual(exact);
    const wrong = module.source.replace("IF r.died THEN <<>>", "IF r.died THEN Tail(pending)");
    expect((await probe(wrong)).status).toBe("invariant-violation");
  });
});

describe("a copy writes after another copy has changed the shared state", () => {
  const state = c.object({ flag: c.boolean(), note: c.boolean().optional() });
  type State = c.Infer<typeof state>;
  const seen = { flag: false, note: true };
  const current = { flag: true };
  const command = c.enum(["go"] as const);

  function moduleFor(after: State, options: { writes?: readonly string[]; ifUnchanged?: boolean }) {
    const spec = v.specifyMachine(c.machine("concurrent patch", {
      state, command, initial: [seen], update: () => ({ effects: [c.effect<State>("save", after, options)] }),
    }));
    return interleavingsToTla(spec, { copies: ["go"] }).source;
  }

  it("checks that Next offers both actions for every copy, even when their commands coincide", async () => {
    const spec = v.specifyMachine(c.machine("two copies", {
      state, command, initial: [seen], update: () => ({ effects: [c.effect<State>("save", current)] }),
    }));
    const copies = ["go", "go"] as const;
    expect(await v.checkInterleavingsTla(spec, { copies })).toMatchObject({ status: "held" });
    for (const action of [
      "Begin(p)",
      "Begin(1) \\/ Run(p)",
      "Begin(p) \\/ Run(3)",
      '(p = 1 \\/ status[1] = "finished") /\\ (Begin(p) \\/ Run(p))',
    ]) {
      const result = await v.checkInterleavingsTla(spec, { copies, validate: (declared, module) =>
        validateTranslation(declared, { ...module, source: module.source.replace("Begin(p) \\/ Run(p)", action) }) });
      expect(result.status).toBe(action.includes("status") ? "undetermined" : "mismatch");
      expect(result.reason).toContain("Next");
      expect(result.states).toBe(0);
    }
  });

  // Start Run(1) directly at its pending write. The snapshot is older
  // than the shared state. In particular the other writer removed note.
  const start = [
    `state = ${render(current)}`, "previous = state", "version = 1", 'status = All("running")',
    `snap = All(${render(seen)})`, "pc = All(0)", 'plan = All(Step(snap[1], "go").effects)',
    "readVersion = All(0)", "queue = All(<<>>)", "emits = All(<<>>)", "started = All(1)",
  ].join(" /\\ ");
  const end = (expected: State, version: number, status = "finished") =>
    `state = ${render(expected)} /\\ version = ${version} /\\ status[1] = "${status}"`;

  it("retains a concurrent removal, distinguishes empty writes, and honours an explicit overwrite", async () => {
    const unchanged = moduleFor(seen, {});
    const empty = moduleFor({ flag: true, note: false }, { writes: [] });
    const explicit = moduleFor(seen, { writes: ["note"] });
    expect(await oneStep(unchanged, start, end(current, 1), 1)).toStrictEqual(exact);
    expect(await oneStep(empty, start, end(current, 1), 1)).toStrictEqual(exact);
    expect(await oneStep(explicit, start, end({ flag: true, note: true }, 2), 1)).toStrictEqual(exact);
    const wrong = explicit.replace("ELSE state[k]", "ELSE Seen(p)[k]");
    expect((await oneStep(wrong, start, end({ flag: true, note: true }, 2), 1)).status).toBe("invariant-violation");
  });

  it("matches the native patch and version for every pair of snapshots and every permitted write set", async () => {
    const states: State[] = [false, true].flatMap(flag => [{ flag }, { flag, note: true }, { flag, note: false }]);
    const masks = [undefined, [], ["flag"], ["note"], ["flag", "note"]];
    const module = moduleFor(seen, {});
    for (const before of states) {
      const rows: string[] = [];
      for (const now of states) for (const after of states) for (const writes of masks) {
        const next = written(before, now, after, writes);
        const effect = { state: after, hasWrites: writes !== undefined, writes: writes ?? [], ifUnchanged: false };
        rows.push(render([now, effect, next.state, next.wrote ? 2 : 1]));
      }
      const source = [
        module.slice(0, module.lastIndexOf("====")),
        "VARIABLES row, taken",
        `ProbeInit == /\\ row \\in {${rows.join(", ")}} /\\ taken = FALSE`,
        "             /\\ state = row[1] /\\ previous = state /\\ version = 1 /\\ status = All(\"running\")",
        `             /\\ snap = All(${render(before)}) /\\ pc = All(0) /\\ plan = All(<<row[2]>>)`,
        "             /\\ readVersion = All(0) /\\ queue = All(<<>>) /\\ emits = All(<<>>) /\\ started = All(1)",
        "ProbeNext == /\\ ~taken /\\ Next /\\ taken' = TRUE /\\ UNCHANGED row",
        'ProbeOK == taken => state = row[3] /\\ version = row[4] /\\ status[1] = "finished" /\\ previous = row[1]',
        "====",
      ].join("\n");
      const result = await check({ source, config: "CONSTANT Null = Null INIT ProbeInit NEXT ProbeNext INVARIANT ProbeOK CHECK_DEADLOCK FALSE" });
      expect(result.status).toBe("success");
      expect(result.distinctStates).toBe(2 * rows.length);
    }
  }, 30000);

  it("refuses a stale guarded write before changing the version", async () => {
    const guarded = moduleFor({ flag: false, note: false }, { ifUnchanged: true });
    const refused = end(current, 1, "refused");
    expect(await oneStep(guarded, start, refused, 1)).toStrictEqual(exact);
    const wrong = guarded.replace("version # readVersion[p]", "version = readVersion[p]");
    expect((await oneStep(wrong, start, refused, 1)).status).toBe("invariant-violation");
  });

  it("compares a later write with the last effect and keeps another copy's change", async () => {
    const spec = v.specifyMachine(c.machine("restore note", {
      state, command, initial: [seen],
      update: () => ({ effects: [
        c.effect<State>("clear", { flag: false }),
        c.effect<State>("restore", seen),
      ] }),
    }));
    const source = interleavingsToTla(spec, { copies: ["go"] }).source;
    const second = start.replace("pc = All(0)", "pc = All(1)").replace("version = 1", "version = 2");
    const restored = end({ flag: true, note: true }, 3);
    expect(await oneStep(source, second, restored, 1)).toStrictEqual(exact);
    const wrong = source.replace("ELSE plan[p][pc[p]].state", "ELSE snap[p]");
    expect((await oneStep(wrong, second, restored, 1)).status).toBe("invariant-violation");
  });
});
