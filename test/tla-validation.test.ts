import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { evaluateCommand } from "../src/machine.js";
import { validateTranslation } from "../src/tla-validate.js";

const B = c.boolean();
const holdsOf = (name: string, rule: (state: any) => any) => c.invariant<any>(name, rule);
const bothAgree = async (spec: any, status: "held" | "broken") => {
  expect(c.checkMachine(spec).status).toBe(status);
  expect((await c.checkMachineTla(spec)).status).toBe(status);
};

describe("equality of objects, arrays and null reads the same in TypeScript and TLA+", () => {
  const equal = (shape: any, initial: any, label: string, invariants: any[]) =>
    c.specifyMachine(c.machine(label, { state: shape, command: B, initial: [initial], update: (state: any) => ({ state }) }), { invariants });

  it("holds of two equal objects, arrays and nulls, and of their inequality for unequal ones", async () => {
    const objects = c.object({ a: c.object({ x: B }), b: c.object({ x: B }) });
    await bothAgree(equal(objects, { a: { x: true }, b: { x: true } }, "equal objects", [holdsOf("eq", s => s.a.$eq(s.b))]), "held");
    await bothAgree(equal(objects, { a: { x: true }, b: { x: false } }, "unequal objects", [holdsOf("ne", s => s.a.$ne(s.b))]), "held");
    const arrays = c.object({ a: c.array(B).max(1), b: c.array(B).max(1) });
    await bothAgree(equal(arrays, { a: [true], b: [true] }, "equal arrays", [holdsOf("eq", s => s.a.$eq(s.b))]), "held");
    await bothAgree(equal(arrays, { a: [true], b: [] }, "unequal arrays", [holdsOf("ne", s => s.a.$ne(s.b))]), "held");
    const nulls = c.object({ a: c.literal(null), b: c.literal(null) });
    await bothAgree(equal(nulls, { a: null, b: null }, "nulls", [holdsOf("eq", s => s.a.$eq(s.b))]), "held");
  });

  it("breaks in both of an equality that does not hold", async () => {
    const objects = c.object({ a: c.object({ x: B }), b: c.object({ x: B }) });
    await bothAgree(equal(objects, { a: { x: true }, b: { x: false } }, "unequal objects", [holdsOf("eq", s => s.a.$eq(s.b))]), "broken");
  });

  it("reads == in an update the same way", async () => {
    const State = c.object({ a: c.object({ x: B }), b: c.object({ x: B }), same: B });
    const machine = c.machine("update eq", { state: State, command: B, initial: [{ a: { x: true }, b: { x: true }, same: false }],
      update: (s: any) => ({ state: { a: s.a, b: s.b, same: c.choose(s.a.$eq(s.b), true, false) } }) });
    await bothAgree(c.specifyMachine(machine, { invariants: [holdsOf("settled", s => s.same.$eq(true).$or(s.same.$eq(false)))] }), "held");
    const { state } = evaluateCommand(machine, { a: { x: true }, b: { x: true }, same: false }, true) as { state: { same: boolean } };
    expect(state.same).toBe(true);
  });
});

describe("a state holding a field kind: \"effect\" is no effect", () => {
  it("holds in both, whether or not the machine declares effects", async () => {
    const State = c.object({ kind: c.enum(["idle", "effect"] as const) });
    const plain = c.machine("effect kind", { state: State, command: B, initial: [{ kind: "idle" }],
      update: (_s: any, k: any) => ({ state: { kind: c.choose(k.$eq(true), "effect" as const, "idle" as const) } }) });
    await bothAgree(c.specifyMachine(plain, { invariants: [holdsOf("any", s => s.kind.$eq("idle").$or(s.kind.$eq("effect")))] }), "held");
    const effectful = c.machine("effect kind with effects", { state: State, command: B, initial: [{ kind: "idle" }],
      update: () => ({ effects: [c.effect("write", { kind: "effect" as const })] }) as never });
    const report = await c.checkMachineTla(c.specifyMachine(effectful, { invariants: [holdsOf("any", s => s.kind.$eq("idle").$or(s.kind.$eq("effect")))] }));
    expect(report.status).toBe("held");
    expect(report.module!.source).not.toContain("hasFailure |-> FALSE, kind");
  });
});

describe("the translation is checked against the TypeScript it came from", () => {
  const counter = () => {
    const State = c.int().min(0).max(3);
    const machine = c.machine("counter", { state: State, command: B, initial: [0],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true).$and(s.$lte(1)), s.$plus(1), s) }) });
    return c.specifyMachine(machine, { invariants: [holdsOf("bounded", s => s.$lte(3))] });
  };

  it("compares every reachable state with every command, and says how many", async () => {
    const report = await c.checkMachineTla(counter());
    expect(report.status).toBe("held");
    expect(report.validation).toStrictEqual({ status: "validated", pairs: 6, of: 6 });
  });

  it("samples a spread of the pairs past validationLimit, and says so", async () => {
    const report = await c.checkMachineTla(counter(), { validationLimit: 2 });
    expect(report.status).toBe("held");
    expect(report.validation).toStrictEqual({ status: "sampled", pairs: 2, of: expect.any(Number) });
    expect(report.validation!.of).toBeGreaterThan(2);
  });

  it("refuses a limit that is not a positive safe integer", async () => {
    await expect(c.checkMachineTla(counter(), { validationLimit: 0 })).rejects.toThrow(/validationLimit/);
  });

  it("finds a translation that swaps <= for <, naming the state and command where they differ", async () => {
    const spec = counter();
    const module = c.toTla(spec);
    expect(module.source).toContain("<=");
    const broken = { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace("<=", "<")) };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome.kind).toBe("mismatch");
    if (outcome.kind !== "mismatch") return;
    expect(outcome.mismatches[0]).toMatchObject({ what: "step", state: 1, command: true });
    expect(outcome.mismatches[0]!.expected).toBe("[state |-> 2, commands |-> <<>>]");
    expect(outcome.mismatches[0]!.translated).toBe("[state |-> 1, commands |-> <<>>]");
  });

  it("reports a mismatch as such, not as undetermined, and runs nothing else on it", async () => {
    const spec = counter();
    const report = await c.checkMachineTla(spec, { validate: async (specification, module) =>
      validateTranslation(specification, { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace("<=", "<")) }) });
    expect(report.status).toBe("mismatch");
    expect(report.reason).toMatch(/does not agree with the TypeScript evaluation: at state 1 and command true TypeScript gives \[state \|-> 2/);
    expect(report.mismatches).toHaveLength(1);
    // The checker explores at least the initial state, so none explored means it was never run.
    expect([report.states, report.generatedStates]).toStrictEqual([0, 0]);
    expect(report.trace).toBeUndefined();
  });

  it("finds a translation whose state domain is not the one TypeScript enumerates", async () => {
    const spec = counter();
    const module = c.toTla(spec);
    const broken = { ...module, source: module.source.replace(/StateDomain == .*/, "StateDomain == {0, 1, 2}") };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome).toMatchObject({ kind: "mismatch", mismatches: expect.arrayContaining([{ what: "state domain" }]) });
  });

  it("compares the effects of a machine that declares them, with their failure states", async () => {
    const State = c.enum(["idle", "paid", "failed"] as const);
    const machine = c.machine("pay", { state: State, command: B, initial: ["idle"],
      update: () => ({ effects: [c.effect("charge", "paid" as const, { failure: "failed" as const })] }) as never });
    const spec = c.specifyMachine(machine, {});
    const module = c.toTla(spec);
    expect(await validateTranslation(spec, module)).toMatchObject({ kind: "agrees" });
    const broken = { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace('"failed"', '"idle"')) };
    expect(await validateTranslation(spec, broken)).toMatchObject({ kind: "mismatch" });
  });
});

describe("what TLA+ cannot take is refused up front, with what to change", () => {
  const stateMachine = (state: any, initial: any, invariant: (s: any) => any, command: any = B) =>
    c.specifyMachine(c.machine("limit", { state, command, initial: [initial], update: (s: any) => ({ state: s }) }), { invariants: [holdsOf("rule", invariant)] });
  const reason = async (spec: any) => { const report = await c.checkMachineTla(spec); expect(report.status).toBe("undetermined"); return report.reason ?? ""; };

  it("an integer of 2^31 or more", async () => {
    expect(await reason(stateMachine(c.int().min(2147483647).max(2147483648), 2147483647, s => s.$gt(0)))).toMatch(/cannot represent the integer 2147483648: TLC reads integers from -2147483648 to 2147483647/);
  });
  it("a string with a control character TLA+ has no escape for", async () => {
    expect(await reason(stateMachine(c.enum(["a\u0001b", "c"] as const), "c", s => s.$ne("a\u0001b")))).toMatch(/control character U\+0001 has no TLA\+ escape/);
  });
  it("a sequence or a record compared with null", async () => {
    const State = c.object({ a: c.array(B).max(1), n: c.literal(null) });
    expect(await reason(stateMachine(State, { a: [], n: null }, s => s.a.$ne(s.n)))).toMatch(/cannot compare a sequence or a record with null/);
  });
  it("an ordering of an enum or a boolean", async () => {
    expect(await reason(stateMachine(c.enum(["a", "b"] as const), "a", s => s.$lt("b")))).toMatch(/cannot order an enum with <: TLA\+ orders integers only/);
    expect(await reason(stateMachine(B, false, s => s.$gt(false)))).toMatch(/cannot order a boolean with >/);
  });
  it("a command whose fields may all be left out", async () => {
    expect(await reason(stateMachine(B, false, s => s.$eq(false), c.object({ n: c.int().min(0).max(1).optional() })))).toMatch(/fields may all be left out has the empty object.*case of a sum/);
  });
});
