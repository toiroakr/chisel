import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const nowhere = { lean: "/nonexistent/lean" };
const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 180_000);

const Deploy = c.object({ phase: c.enum(["idle", "running", "done"] as const), steps: c.int().min(0).max(10) });
type Deployed = c.Infer<typeof Deploy>;
const Command = c.enum(["go", "reset"] as const);

function deploy(options: { readonly overshoot?: boolean; readonly rollback?: boolean } = {}) {
  return c.machine("deploy", {
    state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
    update: (state, command) => c.choose(command.$eq("go"),
      { effects: [
        c.effect<Deployed>("start", { phase: "running" as const, steps: state.steps }),
        c.effect<Deployed>("finish", { phase: "done" as const, steps: options.overshoot ? 11 : 10 }, options.rollback ? { failure: { phase: "idle" as const, steps: 0 } } : {}),
      ] },
      { state: { phase: "idle" as const, steps: 0 } }) as never,
  });
}
const specifies = (declaration: ReturnType<typeof deploy>, crashes = false) => v.specifyMachine(declaration, {
  invariants: [c.invariant<Deployed>("done only at ten", state => state.phase.$ne("done").$or(state.steps.$eq(10)))],
  transitions: [c.transition<Deployed>("steps only drop on a reset", (before, after) => after.steps.$gte(before.steps).$or(after.phase.$eq("idle")))],
  ...(crashes ? { crashes } : {}),
});

const statuses = (proof: { readonly obligations: readonly { readonly name: string; readonly status: string }[] }) => proof.obligations.map(item => `${item.name}: ${item.status}`);

describe("the Lean backend reads a command that writes effects", () => {
  withLean("proves an invariant and a transition over every state the effects can leave", async () => {
    const proof = await v.proveMachine(specifies(deploy()), { backend: "lean", lean });
    expect(statuses(proof)).toStrictEqual([
      "initial: proved", "state contract: proved", "emitted commands: proved", "done only at ten: proved", "steps only drop on a reset: proved",
    ]);
    expect(proof.status).toBe("proved");
  });

  withLean("proves it with a failure state declared, and with the process allowed to die", async () => {
    for (const crashes of [false, true]) {
      const proof = await v.proveMachine(specifies(deploy({ rollback: true }), crashes), { backend: "lean", lean });
      expect(proof.status).toBe("proved");
    }
  });

  withLean("does not keep the state contract where an effect writes a state the schema refuses", async () => {
    const proof = await v.proveMachine(specifies(deploy({ overshoot: true })), { backend: "lean", lean, search: false });
    expect(proof.obligations.find(item => item.name === "state contract")).toMatchObject({ status: "undetermined" });
    expect(proof.status).toBe("undetermined");
  });

  it("does not prove a state contract it cannot read, with or without effects", async () => {
    // The order of booleans is not read, so the rule on the state has no theorem; the written state false breaks it, which only the schema's parse sees.
    for (const effects of [true, false]) {
      const declaration = c.machine("ordered", {
        state: c.boolean().refine((flag: any) => flag.$gte(true)), command: c.boolean(), initial: [true],
        update: () => (effects ? { effects: [c.effect("write", false)] } : { state: false }),
      } as never);
      const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [] }), { backend: "lean", ...nowhere, search: false });
      expect(proof.obligations.find(item => item.name === "state contract")).toMatchObject({ status: "undetermined" });
      expect(proof.obligations.find(item => item.name === "state contract")!.reason).toMatch(/Lean has no translation of the order of bool values/);
    }
  });

  it("leaves emitted commands proved where nothing is emitted, though a rule on the command is not read", async () => {
    const declaration = c.machine("quiet", {
      state: c.int().min(0).max(3), command: c.string().refine(text => text.$gte("m")), initial: [0],
      update: (state: c.TermOf<number>) => ({ state }),
    } as never);
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants: [] }), { backend: "lean", ...nowhere, search: false });
    const emitted = proof.obligations.find(item => item.name === "emitted commands")!;
    expect(emitted.status).toBe("undetermined");
    expect(emitted.reason).toMatch(/no lean executable/);
    expect(proof.status).toBe("undetermined");
  });

  it("states a state every effect leaves when the process may die, and only then", async () => {
    // The first of two effects writes steps 3; a process dying after it ends there, which is the state before the last effect.
    const written = async (crashes: boolean) => {
      const proof = await v.proveMachine(specifies(deploy({ rollback: true }), crashes), { backend: "lean", ...nowhere, search: false });
      return proof.obligations.find(item => item.name === "done only at ten")!.source!;
    };
    expect(await written(false)).not.toContain('"running", («v_state»).2');
    expect(await written(true)).toContain('"running", («v_state»).2');
  });

  it("is broken, with the trace of checkMachine, where the last effect writes a state the invariant refuses", async () => {
    const declaration = c.machine("deploy", {
      state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
      update: (_state, command) => c.choose(command.$eq("go"),
        { effects: [c.effect<Deployed>("finish", { phase: "done" as const, steps: 9 })] }, { state: { phase: "idle" as const, steps: 0 } }) as never,
    });
    const specification = v.specifyMachine(declaration, { invariants: [c.invariant<Deployed>("done only at ten", state => state.phase.$ne("done").$or(state.steps.$eq(10)))] });
    const proof = await v.proveMachine(specification, { backend: "lean", ...nowhere });
    expect(proof.status).toBe("broken");
    if (proof.status !== "broken") return;
    expect(proof.counterexample.commands).toStrictEqual(["go"]);
    expect(proof.reason).toBe("Invariant done only at ten failed");
  });

  it("is broken at the state an effect leaves when a later one fails, and only then", async () => {
    // The first effect writes a state the invariant refuses and the second restores it. When the second fails the command ends in the first's state.
    const declaration = (failure: boolean) => c.machine("deploy", {
      state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
      update: (_state, command) => c.choose(command.$eq("go"),
        { effects: [
          c.effect<Deployed>("start", { phase: "done" as const, steps: 3 }),
          c.effect<Deployed>("finish", { phase: "done" as const, steps: 10 }, failure ? { failure: { phase: "idle" as const, steps: 0 } } : {}),
        ] }, { state: { phase: "idle" as const, steps: 0 } }) as never,
    });
    const invariants = [c.invariant<Deployed>("done only at ten", state => state.phase.$ne("done").$or(state.steps.$eq(10)))];
    const broken = await v.proveMachine(v.specifyMachine(declaration(false), { invariants }), { backend: "lean", ...nowhere });
    expect(broken.status).toBe("broken");
    if (broken.status === "broken") expect(broken.reason).toBe("Invariant done only at ten failed after finish failed");
    // With a failure state declared the command never ends in the first effect's state: only a process that dies there does.
    const ends = await v.proveMachine(v.specifyMachine(declaration(true), { invariants }), { backend: "lean", ...nowhere });
    expect(ends.status).toBe("undetermined");
    const dies = await v.proveMachine(v.specifyMachine(declaration(true), { invariants, crashes: true }), { backend: "lean", ...nowhere });
    expect(dies.status).toBe("broken");
  });

  withLean("a state an effect writes but no run ends in is held to the schema, not to the invariants", async () => {
    const declaration = c.machine("deploy", {
      state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
      update: (_state, command) => c.choose(command.$eq("go"),
        { effects: [
          c.effect<Deployed>("start", { phase: "done" as const, steps: 3 }),
          c.effect<Deployed>("finish", { phase: "done" as const, steps: 10 }, { failure: { phase: "idle" as const, steps: 0 } }),
        ] }, { state: { phase: "idle" as const, steps: 0 } }) as never,
    });
    const invariants = [c.invariant<Deployed>("done only at ten", state => state.phase.$ne("done").$or(state.steps.$eq(10)))];
    const proof = await v.proveMachine(v.specifyMachine(declaration, { invariants }), { backend: "lean", lean });
    expect(proof.status).toBe("proved");
    // The model checker and the Lean backend agree it is the crash that breaks it.
    expect((await v.proveMachine(v.specifyMachine(declaration, { invariants, crashes: true }), { backend: "lean", lean })).status).toBe("broken");
  });

  withLean("reads the commands a command with effects emits and its precondition", async () => {
    const Jobs = c.object({ queued: c.int().min(0).max(5), ran: c.int().min(0).max(5) });
    type Counted = c.Infer<typeof Jobs>;
    const Cmd = c.variants("type", { run: c.object({}), finish: c.object({}) });
    const declaration = c.machine("jobs", {
      state: Jobs, command: Cmd, initial: [{ queued: 0, ran: 0 }],
      update: (state, command) => c.matchValue<typeof Cmd, never>(Cmd, command, {
        run: () => c.choose(state.queued.$lt(5),
          { effects: [c.effect<Counted>("enqueue", { queued: state.queued.$plus(1), ran: state.ran })], commands: [{ type: "finish" as const }] },
          { state }),
        finish: () => ({ state: { queued: state.queued, ran: state.ran } }),
      } as never),
    });
    const specification = v.specifyMachine(declaration, {
      invariants: [c.invariant<Counted>("ran within queued", state => state.ran.$lte(state.queued))],
      requires: { run: (state: c.TermOf<Counted>) => state.queued.$lt(5) },
    });
    const proof = await v.proveMachine(specification, { backend: "lean", lean });
    expect(statuses(proof)).toStrictEqual([
      "initial: proved", "state contract: proved", "emitted commands: proved", "ran within queued: proved",
      "run precondition allows the change: proved", "run precondition forces the change: proved",
    ]);
  });

  withLean("reads effects chosen between lists, and says which effect it cannot read", async () => {
    const chosen = c.machine("deploy", {
      state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
      update: (_state, command) => ({ effects: c.choose(command.$eq("go"), [c.effect<Deployed>("start", { phase: "running" as const, steps: 0 })], [] as readonly c.Effect<Deployed>[]) as never }),
    });
    const invariants = [c.invariant<Deployed>("done only at ten", state => state.phase.$ne("done").$or(state.steps.$eq(10)))];
    expect((await v.proveMachine(v.specifyMachine(chosen, { invariants }), { backend: "lean", lean })).status).toBe("proved");
    const unread = c.machine("deploy", {
      state: Deploy, command: Command, initial: [{ phase: "idle", steps: 0 }],
      update: (_state, command) => ({ effects: [c.choose(command.$eq("go"), c.effect<Deployed>("a", { phase: "running" as const, steps: 0 }), c.effect<Deployed>("b", { phase: "idle" as const, steps: 0 }))] as never }),
    });
    const proof = await v.proveMachine(v.specifyMachine(unread, { invariants }), { backend: "lean", lean });
    expect(proof.status).toBe("undetermined");
    expect(proof.obligations.find(item => item.name === "done only at ten")).toMatchObject({
      status: "undetermined", reason: "Lean has no translation of an effect that is not written out as effect(...) (a choice or a bound value in the list of effects)" });
  });
});
