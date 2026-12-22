import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { evaluateCommand } from "../src/machine.js";
import { validateTranslation } from "../src/tla-validate.js";

const B = c.boolean();
const holdsOf = (name: string, rule: (state: any) => any) => c.invariant<any>(name, rule);
const bothAgree = async (spec: any, status: "held" | "broken") => {
  expect(v.checkMachine(spec).status).toBe(status);
  expect((await v.checkMachineTla(spec)).status).toBe(status);
};

describe("equality of objects, arrays and null reads the same in TypeScript and TLA+", () => {
  const equal = (shape: any, initial: any, label: string, invariants: any[]) =>
    v.specifyMachine(c.machine(label, { state: shape, command: B, initial: [initial], update: (state: any) => ({ state }) }), { invariants });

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
    await bothAgree(v.specifyMachine(machine, { invariants: [holdsOf("settled", s => s.same.$eq(true).$or(s.same.$eq(false)))] }), "held");
    const { state } = evaluateCommand(machine, { a: { x: true }, b: { x: true }, same: false }, true) as { state: { same: boolean } };
    expect(state.same).toBe(true);
  });
});

describe("a state holding a field kind: \"effect\" is no effect", () => {
  it("holds in both, whether or not the machine declares effects", async () => {
    const State = c.object({ kind: c.enum(["idle", "effect"] as const) });
    const plain = c.machine("effect kind", { state: State, command: B, initial: [{ kind: "idle" }],
      update: (_s: any, k: any) => ({ state: { kind: c.choose(k.$eq(true), "effect" as const, "idle" as const) } }) });
    await bothAgree(v.specifyMachine(plain, { invariants: [holdsOf("any", s => s.kind.$eq("idle").$or(s.kind.$eq("effect")))] }), "held");
    const effectful = c.machine("effect kind with effects", { state: State, command: B, initial: [{ kind: "idle" }],
      update: () => ({ effects: [c.effect("write", { kind: "effect" as const })] }) as never });
    const report = await v.checkMachineTla(v.specifyMachine(effectful, { invariants: [holdsOf("any", s => s.kind.$eq("idle").$or(s.kind.$eq("effect")))] }));
    expect(report.status).toBe("held");
    expect(report.module!.source).not.toContain("hasFailure |-> FALSE, kind");
  });
});

describe("the translation is checked against the TypeScript it came from", () => {
  const counter = () => {
    const State = c.int().min(0).max(3);
    const machine = c.machine("counter", { state: State, command: B, initial: [0],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true).$and(s.$lte(1)), s.$plus(1), s) }) });
    return v.specifyMachine(machine, { invariants: [holdsOf("bounded", s => s.$lte(3))] });
  };

  it("compares every reachable state with every command, and says how many", async () => {
    const report = await v.checkMachineTla(counter());
    expect(report.status).toBe("held");
    expect(report.validation).toStrictEqual({ status: "validated", pairs: 6, of: 6 });
  });

  it("samples a spread of the pairs past validationLimit, and says so", async () => {
    const report = await v.checkMachineTla(counter(), { validationLimit: 2 });
    expect(report.status).toBe("held");
    expect(report.validation).toStrictEqual({ status: "sampled", pairs: 2, of: expect.any(Number) });
    expect(report.validation!.of).toBeGreaterThan(2);
  });

  it("refuses a limit that is not a positive safe integer", async () => {
    await expect(v.checkMachineTla(counter(), { validationLimit: 0 })).rejects.toThrow(/validationLimit/);
  });

  it("finds a translation that swaps <= for <, naming the state and command where they differ", async () => {
    const spec = counter();
    const module = v.toTla(spec);
    expect(module.source).toContain("<=");
    const broken = { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace("<=", "<")) };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome.kind).toBe("mismatch");
    if (outcome.kind !== "mismatch") return;
    expect(outcome.mismatches[0]).toMatchObject({ what: "step", state: 1, command: true });
    expect(outcome.mismatches[0]!.expected).toBe("[state |-> 2, commands |-> <<>>]");
    expect(outcome.mismatches[0]!.translated).toBe("[commands |-> <<>>, state |-> 1]");
  });

  it("reports a mismatch as such, not as undetermined, and runs nothing else on it", async () => {
    const spec = counter();
    const report = await v.checkMachineTla(spec, { validate: async (specification, module) =>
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
    const module = v.toTla(spec);
    const broken = { ...module, source: module.source.replace(/StateDomain == .*/, "StateDomain == {0, 1, 2}") };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome).toMatchObject({ kind: "mismatch", mismatches: expect.arrayContaining([{ what: "state domain" }]) });
  });

  it("finds an invariant translated to break where TypeScript holds it, naming the state", async () => {
    const spec = counter();
    const module = v.toTla(spec);
    expect(module.source).toMatch(/^Inv0 == .*<= 3/m);
    const broken = { ...module, source: module.source.replace(/^Inv0 == .*/m, line => line.replace("<= 3", "<= 1")) };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome.kind).toBe("mismatch");
    if (outcome.kind !== "mismatch") return;
    expect(outcome.mismatches[0]).toMatchObject({ what: "invariant", invariant: "bounded", state: 2, expected: "TRUE", translated: "FALSE" });
  });

  it("finds an invariant translated to hold where TypeScript breaks it", async () => {
    const machine = c.machine("overflow", { state: c.int().min(0).max(3), command: B, initial: [0],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true).$and(s.$lte(2)), s.$plus(1), s) }) });
    const spec = v.specifyMachine(machine, { invariants: [holdsOf("below three", s => s.$lt(3))] });
    const module = v.toTla(spec);
    const broken = { ...module, source: module.source.replace(/^Inv0 == .*/m, "Inv0 == TRUE") };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome.kind).toBe("mismatch");
    if (outcome.kind !== "mismatch") return;
    expect(outcome.mismatches[0]).toMatchObject({ what: "invariant", invariant: "below three", state: 3, expected: "FALSE", translated: "TRUE" });
  });

  it("names the second invariant when only it is translated wrongly", async () => {
    const machine = c.machine("two laws", { state: c.int().min(0).max(3), command: B, initial: [0],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true).$and(s.$lte(2)), s.$plus(1), s) }) });
    const spec = v.specifyMachine(machine, { invariants: [holdsOf("non-negative", s => s.$gte(0)), holdsOf("at most three", s => s.$lte(3))] });
    const module = v.toTla(spec);
    expect(await validateTranslation(spec, module)).toMatchObject({ kind: "agrees" });
    const broken = { ...module, source: module.source.replace(/^Inv1 == .*/m, "Inv1 == FALSE") };
    const outcome = await validateTranslation(spec, broken);
    expect(outcome.kind).toBe("mismatch");
    if (outcome.kind !== "mismatch") return;
    expect(outcome.mismatches.map(item => item.invariant)).toStrictEqual(["at most three", "at most three", "at most three"]);
  });

  it("reports a mismatch on a state of big integers instead of throwing", async () => {
    const machine = c.machine("wide", { state: c.int64().min(0n).max(1n), command: B, initial: [0n],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true), s, s) }) });
    const spec = v.specifyMachine(machine, { invariants: [holdsOf("small", s => s.$lte(1n))] });
    const report = await v.checkMachineTla(spec, { validate: async (specification, module) =>
      validateTranslation(specification, { ...module, source: module.source.replace(/^Inv0 == .*/m, "Inv0 == FALSE") }) });
    expect(report.status).toBe("mismatch");
    expect(report.reason).toMatch(/at state 0 TypeScript reads the invariant small as TRUE and the translation as FALSE/);
  });

  it("agrees when the invariants are translated as TypeScript reads them, and reports the broken ones too", async () => {
    const machine = c.machine("overflow", { state: c.int().min(0).max(3), command: B, initial: [0],
      update: (s: any, k: any) => ({ state: c.choose(k.$eq(true).$and(s.$lte(2)), s.$plus(1), s) }) });
    const spec = v.specifyMachine(machine, { invariants: [holdsOf("below three", s => s.$lt(3))] });
    expect(await validateTranslation(spec, v.toTla(spec))).toMatchObject({ kind: "agrees", validation: { status: "validated" } });
    expect((await v.checkMachineTla(spec)).status).toBe("broken");
  });

  it("compares the effects of a machine that declares them, with their failure states", async () => {
    const State = c.enum(["idle", "paid", "failed"] as const);
    const machine = c.machine("pay", { state: State, command: B, initial: ["idle"],
      update: () => ({ effects: [c.effect("charge", "paid" as const, { failure: "failed" as const })] }) as never });
    const spec = v.specifyMachine(machine, {});
    const module = v.toTla(spec);
    expect(await validateTranslation(spec, module)).toMatchObject({ kind: "agrees" });
    const broken = { ...module, source: module.source.replace(/Step\(s, c\) == .*/, line => line.replace('"failed"', '"idle"')) };
    expect(await validateTranslation(spec, broken)).toMatchObject({ kind: "mismatch" });
  });
});

describe("what TLA+ cannot take is refused up front, with what to change", () => {
  const stateMachine = (state: any, initial: any, invariant: (s: any) => any, command: any = B) =>
    v.specifyMachine(c.machine("limit", { state, command, initial: [initial], update: (s: any) => ({ state: s }) }), { invariants: [holdsOf("rule", invariant)] });
  const reason = async (spec: any) => { const report = await v.checkMachineTla(spec); expect(report.status).toBe("undetermined"); return report.reason ?? ""; };

  it("supports integers beyond 2^31", async () => {
    expect(await v.checkMachineTla(stateMachine(c.int().min(2147483647).max(2147483648), 2147483647, s => s.$gt(0)))).toMatchObject({ status: "held" });
  });
  it("a string with a control character TLA+ has no escape for", async () => {
    expect(await reason(stateMachine(c.enum(["a\u0001b", "c"] as const), "c", s => s.$ne("a\u0001b")))).toMatch(/control character U\+0001 has no TLA\+ escape/);
  });
  it("refuses Boolean ordering against an undeclared field rather than silently returning false", async () => {
    expect(await reason(stateMachine(c.object({ flag: B }), { flag: true }, s => s.flag.$lt(s.missing)))).toContain("operand whose field kind is unknown or absent");
  });
  it("an ordering of values of two kinds, or of what has no order", async () => {
    expect(await reason(stateMachine(c.enum(["a", "b"] as const), "a", s => s.$lt(1)))).toMatch(/cannot order enum with integer by </);
    expect(await reason(stateMachine(B, false, s => s.$gt(1)))).toMatch(/cannot order boolean with integer by >/);
    expect(await reason(stateMachine(c.array(B).max(1), [], s => s.$lt(s)))).toMatch(/cannot order array with array by </);
  });
});
