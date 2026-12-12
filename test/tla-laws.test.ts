import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { validateTranslation } from "../src/tla-validate.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

const count = c.int().min(0).max(1);
const commands = c.variants("action", { set: c.object({}), wait: c.object({}) });
const machine = c.machine("switch", {
  state: count, initial: [0], command: commands,
  update: (s, k) => ({ state: c.choose(k.action.$eq("set"), 1, s) }),
});
const spec = v.specifyMachine(machine, {
  transitions: [v.transition<number>("increases", (before, after) => after.$gt(before))],
  requires: { set: s => s.$eq(0) },
  reaches: [v.reach<number>("on", s => s.$eq(1))],
  terminal: s => s.$eq(1),
});

function replaceLaw(source: string, name: string, formula: string) {
  return source.replace(new RegExp("^" + name + " == .*", "m"), name + " == " + formula);
}

describe("the laws in the translated module", () => {
  it("checks Init in both directions, even if the walk samples and a start is repeated", async () => {
    const many = v.specifyMachine(c.machine("several starts", {
      state: count, command: commands, initial: [0, 1, 0], update: s => ({ state: s }),
    }));
    const mod = v.toTla(many);
    expect(await validateTranslation(many, mod, { limit: 1 })).toMatchObject({ kind: "agrees" });
    const missing = mod.source.replace(/^Init == .*/m, line => line.replace(/\{[^}]*\}/, "{0}"));
    expect(await validateTranslation(many, { ...mod, source: missing }, { limit: 1 })).toMatchObject({
      kind: "mismatch", mismatches: [{ what: "initial configuration" }],
    });
    const module = v.toTla(spec);
    for (const source of [
      module.source.replace(/^Init == .*/m, line => line.replace("{0}", "{1}")),
      module.source.replace("previous = state /\\ depth = 0", "previous = state /\\ depth = 1"),
      module.source.replace("last = <<>>", 'last = [action |-> "set"]'),
    ]) {
      expect(await validateTranslation(spec, { ...module, source })).toMatchObject({
        kind: "mismatch", mismatches: [{ what: "initial configuration" }],
      });
    }
  });

  it("rejects both extra and missing outcomes, even with no laws", async () => {
    const effect = c.machine("recover", {
      state: count, command: commands, initial: [0],
      update: () => ({ effects: [c.effect<number>("write", 1, { failure: 0 })] }),
    });
    for (const crashes of [false, true]) {
      const declaration = v.specifyMachine(effect, { crashes });
      const source = v.toTla(v.specifyMachine(effect, { crashes: !crashes })).source;
      const report = await v.checkMachineTla(declaration, { validate: (declared, module) =>
        validateTranslation(declared, { ...module, source }) });
      expect(report).toMatchObject({ status: "mismatch", states: 0,
        mismatches: expect.arrayContaining([expect.objectContaining({ what: "outcomes", state: 0 })]) });
      expect(report.reason).toContain("outcomes");
    }
  });

  it("agrees on a step that changes the state, one that does not, and a command of another tag", async () => {
    expect(await v.checkMachineTla(spec)).toMatchObject({
      status: "held", validation: { status: "validated", pairs: 4 }, reached: [{ status: "reached" }],
    });
  });

  it.each(["Transition0", "Req0"] as const)("detects a false %s in the order machine before exploration", async name => {
    const report = await v.checkMachineTla(orderSpecification, { validate: (declared, module) =>
      validateTranslation(declared, { ...module, source: replaceLaw(module.source, name, "FALSE") }) });
    expect(report).toMatchObject({ status: "mismatch", states: 0, generatedStates: 0 });
    expect(report.reason).toContain(name === "Transition0" ? "issued orders stay issued" : "allocate");
  });

  it("finds an actual move that the translated transition wrongly allows", async () => {
    const wrong = v.specifyMachine(machine, {
      transitions: [v.transition<number>("decreases", (before, after) => after.$lt(before))],
    });
    const module = v.toTla(wrong);
    expect(await v.checkMachineTla(wrong)).toMatchObject({ status: "broken", reason: expect.stringContaining("decreases") });
    expect(await validateTranslation(wrong, { ...module, source: replaceLaw(module.source, "Transition0", "TRUE") }))
      .toMatchObject({ kind: "mismatch", mismatches: [{ what: "transition", transition: "decreases",
        state: 0, command: { action: "set" }, after: 1, expected: "FALSE", translated: "TRUE" }] });
  });

  it("checks a precondition on a command that leaves the state alone", async () => {
    const module = v.toTla(spec);
    const source = module.source.replace(/^Req0 == .*/m, line => line.replace("previous = 0", "previous <= 1"));
    expect(await validateTranslation(spec, { ...module, source })).toMatchObject({
      kind: "mismatch", mismatches: [{ what: "precondition", precondition: "set", state: 1,
        command: { action: "set" }, after: 1, stopped: false, expected: "TRUE", translated: "FALSE" }],
    });
  });

  it("checks the precondition guard at depth zero, before any command has run", async () => {
    const module = v.toTla(spec);
    const source = module.source.replace("IF depth = 0 THEN TRUE", "IF depth = 0 THEN FALSE");
    expect(await validateTranslation(spec, { ...module, source })).toMatchObject({
      kind: "mismatch", mismatches: [{ what: "precondition", precondition: "set", state: 0, expected: "TRUE", translated: "FALSE" }],
    });
  });

  it("does not certify a precondition that skips queued commands after depth one", async () => {
    const command = c.variants("action", { start: c.object({}), issue: c.object({}), finish: c.object({}) });
    const queued = v.specifyMachine(c.machine("queued", {
      state: count, initial: [0], command,
      update: (s, k) => ({
        state: c.choose<number>(k.action.$eq("start"), 1, c.choose<number>(k.action.$eq("finish"), 0, s)),
        commands: c.choose<readonly c.Infer<typeof command>[]>(k.action.$eq("start"), [{ action: "issue" }, { action: "finish" }], []),
      }),
    }), { requires: { issue: s => s.$eq(1) } });
    expect(await v.checkMachineTla(queued)).toMatchObject({ status: "broken", reason: expect.stringContaining("issue") });
    const module = v.toTla(queued);
    const source = module.source.replace("IF depth = 0 THEN TRUE", "IF depth # 1 THEN TRUE");
    expect(await validateTranslation(queued, { ...module, source })).toMatchObject({ kind: "unvalidated" });
  });

  it("spreads a limited sample over both commands even when the old stride was exactly two", async () => {
    const limited = v.specifyMachine(c.machine("two commands", {
      state: count, command: c.enum(["idle", "go"] as const), initial: [0],
      update: (s, k) => ({ state: c.choose(k.$eq("go"), 1, s) }),
    }));
    const module = v.toTla(limited);
    const source = module.source.replace("THEN 1 ELSE s", "THEN 0 ELSE s");
    expect(await validateTranslation(limited, { ...module, source }, { limit: 2 })).toMatchObject({
      kind: "mismatch", validation: { status: "sampled", pairs: 2, of: 4 },
      mismatches: [{ what: "step", state: 1, command: "go" }],
    });
  });

  it("compares the recovery state of a failure independently of the successful result", async () => {
    const effects = c.machine("retry", {
      state: count, initial: [0], command: commands,
      update: () => ({ effects: [c.effect<number>("write", 0, { failure: 1 })] }),
    });
    const declaration = v.specifyMachine(effects, {
      transitions: [v.transition<number>("no increase", (before, after) => after.$lte(before))],
    });
    const module = v.toTla(declaration);
    const source = replaceLaw(module.source, "Transition0", "TRUE");
    expect(await validateTranslation(declaration, { ...module, source })).toMatchObject({
      kind: "mismatch", mismatches: expect.arrayContaining([expect.objectContaining({
        what: "transition", state: 0, after: 1, stopped: true, expected: "FALSE", translated: "TRUE",
      })]),
    });
  });

  it("checks the state left by a failed effect and a crash before a write", async () => {
    const effects = c.machine("attempt", {
      state: count, initial: [0], command: commands,
      update: () => ({ effects: [c.effect<number>("write", 1, { failure: 1 })] }),
    });
    const declaration = v.specifyMachine(effects, { crashes: true, requires: { set: s => s.$eq(0) } });
    const module = v.toTla(declaration);
    expect(await validateTranslation(declaration, module)).toMatchObject({ kind: "agrees" });
    const source = module.source.replace("IF stopped THEN", "IF FALSE THEN");
    expect(await validateTranslation(declaration, { ...module, source })).toMatchObject({
      kind: "mismatch", mismatches: expect.arrayContaining([expect.objectContaining({
        what: "precondition", state: 0, command: { action: "set" }, after: 0, stopped: true,
      })]),
    });
  });

  it("compares the goal itself even though the module checks its negation", async () => {
    const report = await v.checkMachineTla(spec, { validate: (declared, module) =>
      validateTranslation(declared, { ...module, source: replaceLaw(module.source, "Goal0", "TRUE") }) });
    expect(report).toMatchObject({ status: "mismatch", states: 0, reached: [{ status: "undetermined" }],
      mismatches: [{ what: "goal", goal: "on", state: 1, expected: "TRUE", translated: "FALSE" }] });
    expect(report.reason).toContain("goal on");
  });

  it("does not certify a missing goal, or a terminal predicate that was weakened", async () => {
    const module = v.toTla(spec);
    expect(await validateTranslation(spec, { ...module, source: module.source.replace(/^Goal0 == .*/m, "") }))
      .toMatchObject({ kind: "unvalidated", reason: expect.stringContaining("Goal0") });
    expect(await validateTranslation(spec, { ...module, source: replaceLaw(module.source, "Terminal", "TRUE") }))
      .toMatchObject({ kind: "mismatch", mismatches: [{ what: "terminal", state: 0, expected: "FALSE", translated: "TRUE" }] });
  });

  it("keeps the safety verdict and the other witnesses when a goal reads an absent field", async () => {
    const state = c.object({ on: c.boolean(), flag: c.boolean().optional() });
    type Switch = c.Infer<typeof state>;
    const declaration = c.machine("optional", {
      state, initial: [{ on: false }], command: commands, update: s => ({ state: s }),
    });
    const goals = [v.reach<Switch>("flag", s => s.flag.$eq(true)), v.reach<Switch>("off", s => s.on.$eq(false))];
    const report = await v.checkMachineTla(v.specifyMachine(declaration, {
      invariants: [v.invariant<Switch>("must be on", s => s.on.$eq(true))], reaches: goals,
    }));
    expect(report).toMatchObject({ status: "broken", reason: "must be on",
      reached: [{ status: "undetermined", reason: expect.stringContaining("absent") }, { status: "reached" }] });
    expect(await v.checkMachineTla(v.specifyMachine(declaration, { terminal: s => s.flag.$eq(true) })))
      .toMatchObject({ status: "undetermined", reason: expect.stringContaining("absent") });
  });
});

describe("the whole effect plan", () => {
  const state = c.object({ n: count });
  const plan = (failure: number) => v.specifyMachine(c.machine("write", {
    state, command: c.enum(["go"] as const), initial: [{ n: 0 }],
    update: () => ({ effects: [c.effect<{ n: number }>("apply", { n: 1 }, { failure: { n: failure }, writes: [] })] }),
  }));

  it("rejects a failure state outside the schema before any write, even in an interleaving", async () => {
    const invalid = plan(2);
    const copies = ["go"] as const;
    expect(v.checkMachine(invalid).status).toBe("broken");
    expect(v.checkInterleavings(invalid, { copies })).toMatchObject({
      status: "broken", counterexample: { steps: [], reason: expect.stringContaining("apply failure state") },
    });
    expect(await v.checkMachineTla(invalid)).toMatchObject({ status: "broken", validation: { status: "validated" } });
    expect(await v.checkInterleavingsTla(invalid, { copies })).toMatchObject({
      status: "broken", reason: "An effect declares a state the state schema does not allow",
    });
  });

  it("detects a translation that accepts a plan TypeScript refuses", async () => {
    const invalid = plan(2);
    expect(await validateTranslation(invalid, v.toTla(plan(0)))).toMatchObject({
      kind: "mismatch", mismatches: [{ what: "accepts what TypeScript refuses" }],
    });
  });

  it("distinguishes an explicit empty write set from inferring which fields changed", async () => {
    const valid = plan(0);
    const module = v.toTla(valid);
    const source = module.source.replace("hasWrites |-> TRUE", "hasWrites |-> FALSE");
    expect(await validateTranslation(valid, { ...module, source })).toMatchObject({ kind: "mismatch" });
  });
});

it("reads the continuation of a translated goal", async () => {
  const module = v.toTla(spec);
  const source = module.source.replace(/^Goal0 == .*/m, line => line + "\n    \\/ TRUE");
  expect(await validateTranslation(spec, { ...module, source })).toMatchObject({
    kind: "mismatch", mismatches: expect.arrayContaining([expect.objectContaining({ what: "goal" })]),
  });
});

it("refuses an arithmetic negative zero before a changed record can look unchanged", async () => {
  const state = c.object({ n: count });
  type State = c.Infer<typeof state>;
  const model = (command: ReturnType<typeof c.enum>) => v.specifyMachine(c.machine("negative zero", {
    state, command, initial: [{ n: 0 }],
    update: s => ({ effects: [c.effect<State>("write", { n: c.arithmetic("multiply", s.n, -1) })] }),
  }), { transitions: [v.transition<State>("no changes", (_before, after) => after.n.$eq(1))] });
  const zero = model(c.enum(["go"]));
  const options = { copies: ["go"] as const };
  expect(v.checkInterleavings(zero, options).status).toBe("broken");
  const large = model(c.enum(["0", ...Array.from({ length: 100 }, (_, i) => String(i + 1))]));
  for (const result of [await v.checkMachineTla(zero), await v.checkInterleavingsTla(zero, options),
    await v.checkInterleavingsTla(large, { copies: ["0"], domainLimit: 100 })]) {
    expect(result).toMatchObject({ status: "undetermined", reason: expect.stringContaining("negative zero") });
  }
});
