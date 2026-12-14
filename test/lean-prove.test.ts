import { spawnSync } from "node:child_process";
import { runMachineOutcomes } from "../src/machine.js";
import { checkInterleavings, specifyMachine, proveInterleavingCompletion, proveInterleavingSafety } from "../src/verification.js";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import { rootTerm, selfTerm } from "../src/rule.js";
import { equivalenceSource, proveEquivalent, proveProperty, propertySource } from "../src/lean-prove.js";
import type { Property } from "../src/lean-prove.js";

const lean = process.env.CHISEL_LEAN ?? "lean";
const hasLean = spawnSync(lean, ["--version"]).status === 0;
const withLean = (name: string, body: () => Promise<void>) => (hasLean ? it : it.skip)(name, body, 120000);

const schema = c.object({ a: c.int().min(0).max(1000), b: c.int().min(0), xs: c.array(c.int().min(0)) }) as never;
const model = (id: string, build: (input: any) => any) => (c.model(id, build as never) as unknown as { expression: unknown }).expression;
const sum = (order: "acc-first" | "element-first") => model(order, input =>
  c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => order === "acc-first" ? c.arithmetic("add", acc, x) : c.arithmetic("add", x, acc)));
const maxOf = model("max", input => c.choose(input.a.$gte(input.b), input.a, input.b));
const maxSwapped = model("max swapped", input => c.choose(input.b.$lte(input.a), input.a, input.b));
const notMax = model("not max", input => c.choose(input.a.$gt(input.b), input.a, input.a));

describe("proveEquivalent: two models answering alike, proved in Lean", () => {
  it("writes the statement with the invariants of the schema as hypotheses", () => {
    const { source, assumptions } = equivalenceSource(maxOf, maxSwapped, schema);
    expect(source).toContain("theorem equivalent («v_a» : Int) («v_b» : Int) (h0 : («v_a» ≥ 0)) (h1 : («v_a» ≤ 1000))");
    expect(source).toContain("(h3 : («v_b» ≥ 0))");
    expect(source).toContain("(if («v_a» ≥ «v_b») then «v_a» else «v_b») =\n    (if («v_b» ≤ «v_a») then «v_a» else «v_b»)");
    expect(source).toContain("#print axioms equivalent");
    expect(assumptions).toStrictEqual(["a: invariant", "a: invariant", "a: safe integer", "b: invariant", "b: safe integer"]);
  });

  it("refutes models that differ with an input chisel ran them on, never by Lean", async () => {
    const result = await proveEquivalent(maxOf, notMax, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "refuted", engine: "chisel", input: { a: 0, b: 1, xs: [] }, left: 1, right: 0 });
  });

  it("refutes a difference only signed zero shows, by running chisel on -0 and negative inputs", async () => {
    const timesZero = model("times zero", input => c.arithmetic("multiply", input.a, 0));
    const zero = model("zero", () => 0 as never);
    const result = await proveEquivalent(timesZero, zero, c.object({ a: c.int().min(0) }) as never, { lean: "/nonexistent/lean" });
    expect(result.status).toBe("refuted");
    expect(result.status === "refuted" && Object.is((result.input as { a: number }).a, -0)).toBe(true);
  });

  it("is undetermined, not proved, where there is no lean to ask", async () => {
    const result = await proveEquivalent(maxOf, maxSwapped, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "undetermined", reason: expect.stringContaining("no lean executable") });
  });

  it("is undetermined, naming the construct, where the translation has none", async () => {
    const halved = model("rounded", input => c.round(input.a, 0, "half-up"));
    const result = await proveEquivalent(halved, halved, schema, { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "undetermined", reason: "Lean has no translation of the operation round" });
  });

  it("states an answer written as an object part by part", () => {
    const answered = (build: (input: any) => any) => model("answered", input => ({ result: build(input), effects: [input.b] }));
    const { source } = equivalenceSource(answered(input => c.choose(input.a.$gte(input.b), input.a, input.b)), answered(input => c.choose(input.b.$lte(input.a), input.a, input.b)), schema);
    expect(source).toContain("(«v_a» ≥ «v_b»)");
    expect(source).toContain("∧");
    expect(source).toContain("refine ⟨?_, ?_⟩");
  });

  it("matches the keys of an answer by name, not by the order they were written in", () => {
    const { source } = equivalenceSource(model("one", input => ({ result: input.a, effects: [] }) as never), model("two", input => ({ effects: [], result: input.a }) as never), schema);
    expect(source).toContain("«v_a» =\n    «v_a»");
  });

  withLean("proves a fold inside an answer that has other parts", async () => {
    const folded = (order: "acc-first" | "element-first") => model(order, input => ({
      result: c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => order === "acc-first" ? c.arithmetic("add", acc, x) : c.arithmetic("add", x, acc)),
      effects: [input.a],
    }));
    expect(await proveEquivalent(folded("acc-first"), folded("element-first"), schema, { lean })).toMatchObject({ status: "proved", engine: "lean" });
  });

  it("refuses answers of different shapes instead of calling them equal", () => {
    expect(() => equivalenceSource(model("one", () => ({ result: 1 }) as never), model("two", () => ({ result: 1, effects: [] }) as never), schema)).toThrow("answers of different shapes");
  });

  withLean("proves the two spellings of a maximum and of a sum over every input", async () => {
    expect(await proveEquivalent(maxOf, maxSwapped, schema, { lean })).toMatchObject({ status: "proved", engine: "lean", signedZero: "not told apart", axioms: expect.not.arrayContaining(["sorryAx"]) });
    const summed = await proveEquivalent(sum("acc-first"), sum("element-first"), schema, { lean });
    expect(summed).toMatchObject({ status: "proved", engine: "lean" });
    expect(summed.status === "proved" && summed.source).toContain("foldl_congr_on");
  });

  withLean("does not call a difference past the inputs chisel tried proved", async () => {
    const large = model("large", input => c.choose(input.b.$gte(5000), 0, input.b));
    const plain = model("plain", input => input.b);
    const result = await proveEquivalent(large, plain, schema, { lean, candidates: 1 });
    expect(result.status).toBe("undetermined");
    expect(result.status === "undetermined" && result.reason).toContain("lean did not prove it");
  });
});

const self = selfTerm<number>() as any;
const pair = c.object({ a: c.int().min(0).max(1000), b: c.int().min(0).max(1000), c: c.int().min(0).max(1000) }) as never;
const plus = (x: any, y: any) => c.arithmetic("add", x, y);
const sumOf = model("sum of", input => c.fold(c.int(), c.int(), input.xs, 0, (acc: any, x: any) => plus(acc, x)));
const sumOfSigned = model("sum of any", input => c.fold(c.int(), c.int(), input.ys, 0, (acc: any, x: any) => plus(acc, x)));
const signed = c.object({ ys: c.array(c.int().min(-5).max(5)) }) as never;
const clamp = model("clamp", input => c.choose(input.a.$gt(100), 100, input.a));

describe("proveProperty: laws and inductions over every input, proved in Lean", () => {
  const commutative: Property = { kind: "relation", left: model("l", i => plus(i.a, i.b)), operator: "==", right: model("r", i => plus(i.b, i.a)) };
  const associative: Property = { kind: "relation", left: model("l", i => plus(plus(i.a, i.b), i.c)), operator: "==", right: model("r", i => plus(i.a, plus(i.b, i.c))) };

  it("writes a fold property as an induction on the list with the schema invariants as hypotheses", () => {
    const { source } = propertySource({ kind: "fold", fold: sumOf, invariant: self.$gte(0) }, schema);
    expect(source).toContain("theorem foldl_invariant");
    expect(source).toContain("exact foldl_invariant (fun a => (a ≥ 0))");
    expect(source).toContain("#print axioms property");
  });

  it("refutes a law that fails with the input chisel ran, never by Lean", async () => {
    const subtraction: Property = { kind: "relation", left: model("l", i => c.arithmetic("subtract", i.a, i.b)), operator: "==", right: model("r", i => c.arithmetic("subtract", i.b, i.a)) };
    expect(await proveProperty(subtraction, pair, { lean: "/nonexistent/lean" })).toMatchObject({ status: "refuted", engine: "chisel" });
    const negative = await proveProperty({ kind: "fold", fold: sumOfSigned, invariant: self.$gte(0) }, signed, { lean: "/nonexistent/lean" });
    expect(negative).toMatchObject({ status: "refuted", engine: "chisel" });
  });

  it("is undetermined where there is no lean, and names a construct it cannot translate", async () => {
    expect(await proveProperty(commutative, pair, { lean: "/nonexistent/lean" })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("no lean executable") });
    const halved: Property = { kind: "relation", left: model("h", i => c.round(i.a, 0, "half-up")), operator: "==", right: model("h", i => c.round(i.a, 0, "half-up")) };
    expect(await proveProperty(halved, pair, { lean: "/nonexistent/lean" })).toMatchObject({ status: "undetermined", reason: "Lean has no translation of the operation round" });
  });

  withLean("proves commutativity, associativity and a conditional monotonicity of addition and clamping", async () => {
    expect(await proveProperty(commutative, pair, { lean })).toMatchObject({ status: "proved", axioms: expect.not.arrayContaining(["sorryAx"]) });
    expect(await proveProperty(associative, pair, { lean })).toMatchObject({ status: "proved" });
    const clampMonotone: Property = { kind: "relation", left: clamp, operator: "<=", right: model("r", i => c.choose(i.b.$gt(100), 100, i.b)), given: (rootTerm<any>("a") as any).$lte((rootTerm<any>("b") as any)) };
    expect(await proveProperty(clampMonotone, pair, { lean })).toMatchObject({ status: "proved", assumptions: expect.arrayContaining(["the given condition"]) });
  });

  withLean("does not prove monotonicity without the condition", async () => {
    const result = await proveProperty({ kind: "relation", left: clamp, operator: "<=", right: model("r", i => c.choose(i.b.$gt(100), 100, i.b)) }, pair, { lean, candidates: 1 });
    expect(result.status).toBe("undetermined");
    expect(result.status === "undetermined" && result.reason).toContain("lean did not prove it");
  });

  withLean("proves by induction that a sum of non-negative elements is non-negative, for a list of any length", async () => {
    const result = await proveProperty({ kind: "fold", fold: sumOf, invariant: self.$gte(0) }, schema, { lean });
    expect(result).toMatchObject({ status: "proved", engine: "lean" });
    expect(result.status === "proved" && result.source).toContain("foldl_invariant");
  });

  it("compares numbers as integers, so a law that holds up to -0 is not refuted", async () => {
    const timesZero: Property = { kind: "relation", left: model("l", i => c.arithmetic("multiply", i.a, 0)), operator: "==", right: model("r", () => 0 as never) };
    expect((await proveProperty(timesZero, c.object({ a: c.int().min(0) }) as never, { lean: "/nonexistent/lean" })).status).toBe("undetermined");
  });

  withLean("proves that every element a map answers is within the bound its body keeps", async () => {
    const capped = model("capped", input => c.map(c.int(), c.int(), input.xs, (x: any) => c.choose(x.$gt(100), 100, x)));
    expect(await proveProperty({ kind: "map", map: capped, every: self.$lte(100) }, schema, { lean })).toMatchObject({ status: "proved" });
    expect((await proveProperty({ kind: "map", map: capped, every: self.$gte(1) }, schema, { lean })).status).toBe("refuted");
  });
});

describe("proveInterleavingCompletion with the shared proveEquivalent Lean checker", () => {
  const state = c.object({ set: c.boolean() });
  const command = c.variants("type", { start: c.object({}), reset: c.object({}) });
  type Answer = { effects: readonly c.Effect<{ set: boolean }>[]; commands: readonly c.Infer<typeof command>[] }
    | { state: { set: boolean } };
  const job = (guard: boolean) => c.machine("work", {
    state, command, initial: [{ set: false }, { set: true }],
    update: (_, cmd) => c.choose<Answer>(cmd.type.$eq("start"), {
      effects: [c.effect<{ set: boolean }>("write", { set: true }, { ifUnchanged: guard, writes: ["set"] })],
      commands: [{ type: "reset" }],
    }, { state: { set: false } }),
  });

  withLean("assigns distinct command IDs to both signs of zero in nested inputs", async () => {
    const zero = c.int().min(0).max(0);
    const nested = c.machine("nested", {
      state, command: c.object({ n: zero, xs: c.array(zero).min(1).max(1) }),
      initial: [{ set: false }], update: s => ({ state: s }),
    });
    const proof = await proveInterleavingCompletion(nested, { lean });
    expect(proof.status, proof.status === "undetermined" ? proof.reason : "").toBe("proved");
    if (proof.status === "proved") {
      expect(proof.commands).toStrictEqual([
        { n: 0, xs: [0] }, { n: 0, xs: [-0] }, { n: -0, xs: [0] }, { n: -0, xs: [-0] },
      ]);
    }
  });

  it("refuses a negative-zero state from a scalar command or a derived start", async () => {
    const zero = c.int().min(0).max(0);
    const point = c.object({ n: zero });
    const copy = c.machine("copy", {
      state: point, command: zero, initial: [{ n: 0 }], update: (_, n) => ({ state: { n } }),
    });
    expect(await proveInterleavingCompletion(copy, { lean: "/nonexistent/lean" })).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("Next state is outside"),
    });
    const pair = c.object({ n: zero, other: zero });
    const derived = c.machine("derived", {
      state: pair, command: c.object({}), initialFrom: { schema: pair, derive: { other: s => s.n } },
      update: s => ({ state: s }),
    });
    expect(await proveInterleavingCompletion(derived, { lean: "/nonexistent/lean" })).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("Initial state is outside"),
    });
    const law = c.invariant<{ n: number; other: number }>("zero", s => s.n.$eq(0));
    expect(await proveInterleavingSafety(derived, [law], { lean: "/nonexistent/lean" })).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("-0"),
    });
  });

  withLean("checks the generated table and arbitrary-copy theorem in the Lean kernel", async () => {
    const result = await proveInterleavingCompletion(job(true), { maxCommands: 2, allowRefusal: true });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    if (result.status !== "proved") return;
    expect(result.commands).toStrictEqual([{ type: "start" }, { type: "reset" }]);
    expect(result.source).toContain("Certificate.Guarantee model 2 true");
    expect(result.source.match(/example : model.ians/g)).toHaveLength(4);
    expect(result.axioms).not.toContain("sorryAx");
  });

  withLean("checks strict completion with an empty plan and escaped model data", async () => {
    const value = 'a"\nend Generated\n--';
    const reset = c.machine("reset", {
      state: c.object({ name: c.literal(value) }), command: c.object({}), initial: [{ name: value }],
      update: () => ({ effects: [] }),
    });
    const result = await proveInterleavingCompletion(reset, { maxCommands: 1 });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    expect(result.source).toContain("Certificate.Guarantee model 1 false");
  });

  it("returns the source for inspection when Lean is unavailable", async () => {
    const result = await proveInterleavingCompletion(job(false), { lean: "/nonexistent/lean" });
    expect(result).toMatchObject({ status: "undetermined", reason: expect.stringContaining("no lean executable") });
    expect(result.source).toContain("theorem completion");
  });

  it("never upgrades a partial domain, a guarded refusal or an exceeded budget to completion", async () => {
    for (const [options, why] of [
      [{ domainLimit: 1 }, "exhaustive"], [{}, "allowRefusal"], [{ allowRefusal: true, maxCommands: 1 }, "maxCommands"],
    ] as const) {
      expect(await proveInterleavingCompletion(job(true), options)).toMatchObject({
        status: "undetermined", reason: expect.stringContaining(why),
      });
    }
  });

  withLean("selects direct, empty and guarded multi-write answers by state", async () => {
    type Step = { state: { n: number } } | { effects: readonly c.Effect<{ n: number }>[] };
    const variable = c.machine("variable", {
      state: c.object({ n: c.int().min(0).max(2) }), command: c.object({}), initial: [{ n: 0 }],
      update: s => c.choose<Step>(s.n.$eq(0), { state: { n: 1 } },
        c.choose<Step>(s.n.$eq(1), { effects: [
          c.effect<{ n: number }>("guard", { n: 0 }, { ifUnchanged: true }),
          c.effect<{ n: number }>("write", { n: 2 }, { writes: ["n"] }),
        ] }, { effects: [] })),
    });
    expect(await proveInterleavingCompletion(variable)).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("allowRefusal"),
    });
    const result = await proveInterleavingCompletion(variable, { allowRefusal: true, maxCommands: 1 });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    expect(result.source).toContain("some (.plan [] [])");
    expect(result.source).toContain("some (.now s1 [])");
  });

  withLean("charges recursive emissions in the post-state, including the final command", async () => {
    const drain = c.machine("drain", {
      state: c.object({ left: c.int().min(0).max(3) }), command: c.object({}), initial: [{ left: 3 }],
      update: s => c.choose<{ state: { left: number }; commands: readonly {}[] }>(s.left.$gt(0),
        { state: { left: s.left.$minus(1) }, commands: [{}] }, { state: s, commands: [] }),
    });
    expect(await proveInterleavingCompletion(drain, { maxCommands: 3 })).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("needs 4 slots"),
    });
    const result = await proveInterleavingCompletion(drain, { maxCommands: 4 });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
  });

  withLean("excludes a disjoint emission cycle only when all starts avoid it", async () => {
    const isolated = (initial: { set: boolean }[]) => c.machine("isolated", {
      state, command: c.object({}), initial,
      update: s => ({ state: s, commands: c.choose<readonly {}[]>(s.set.$eq(true), [], [{}]) }),
    });
    const result = await proveInterleavingCompletion(isolated([{ set: true }]), { maxCommands: 1 });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    expect(result.source?.match(/example : model.ians/g)).toHaveLength(2);
    expect(await proveInterleavingCompletion(isolated([{ set: true }, { set: false }]))).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("cycle"),
    });
  });

  it("retains a cycle entered only by combining writes from two copies", async () => {
    type Flags = { a: boolean; b: boolean };
    type Step = { state: Flags; commands: readonly c.Infer<typeof command>[] } | { effects: readonly c.Effect<Flags>[] };
    const merge = c.machine("merge", {
      state: c.object({ a: c.boolean(), b: c.boolean() }), command, initial: [{ a: false, b: false }],
      update: (s, cmd) => c.choose<Step>(s.a.$eq(true).$and(s.b.$eq(true)),
        { state: s, commands: [{ type: "start" }] },
        c.choose<Step>(cmd.type.$eq("start"),
          { effects: [c.effect<Flags>("a", { a: true, b: false }, { writes: ["a"] })] },
          { effects: [c.effect<Flags>("b", { a: false, b: true }, { writes: ["b"] })] })),
    });
    expect(await proveInterleavingCompletion(merge)).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("cycle"),
    });
  });

  it("accounts for another copy restoring work by direct update or patch", async () => {
    type Step = Answer | { state: { set: boolean }; commands: readonly c.Infer<typeof command>[] };
    for (const direct of [true, false]) {
      const restore = c.machine("restore", {
        state, command, initial: [{ set: true }],
        update: (s, cmd) => c.choose<Step>(cmd.type.$eq("reset"),
          direct ? { state: { set: true } } : {
            effects: [c.effect<{ set: boolean }>("write", { set: true }, { writes: ["set"] })], commands: [],
          },
          c.choose<Step>(s.set.$eq(true), { state: { set: false }, commands: [{ type: "start" }] }, { state: s })),
      });
      expect(await proveInterleavingCompletion(restore)).toMatchObject({
        status: "undetermined", reason: expect.stringContaining("cycle"),
      });
    }
  });

  it("refuses cyclic emissions and unknown write keys", async () => {
    const base = { state, command: c.object({}), initial: [{ set: false }] };
    const cycle = c.machine("cycle", { ...base, update: s => ({ state: s, commands: [{}] }) });
    const unknown = c.machine("unknown", { ...base,
      update: () => ({ effects: [c.effect<{ set: boolean }>("write", { set: true }, { writes: ["unknown"] })] }),
    });
    for (const [machine, why] of [[cycle, "cycle"], [unknown, "unknown field"]] as const) {
      expect(await proveInterleavingCompletion(machine)).toMatchObject({
        status: "undetermined", reason: expect.stringContaining(why),
      });
    }
  });
});

describe("proveInterleavingSafety with the shared proveEquivalent Lean checker", () => {
  type Stock = { stock: number; a: boolean; b: boolean };
  const initial = { stock: 1, a: false, b: false };
  const once = c.invariant<Stock>("sold once", s => s.a.$eq(false).$or(s.b.$eq(false)));
  const shop = (guard: boolean) => c.machine("shop", {
    state: c.object({ stock: c.int().min(0).max(1), a: c.boolean(), b: c.boolean() }),
    command: c.object({ buyer: c.enum(["a", "b"] as const) }),
    initial: [initial],
    update: (s, cmd) => ({
      effects: c.choose<readonly c.Effect<Stock>[]>(s.stock.$gte(1), [
        c.effect<Stock>("take", {
          stock: s.stock.$minus(1),
          a: c.choose<boolean>(cmd.buyer.$eq("a"), true, s.a),
          b: c.choose<boolean>(cmd.buyer.$eq("b"), true, s.b),
        }, { ifUnchanged: guard }),
      ], []),
    }),
  });

  withLean("proves single sale for any copy count and checks both interpreters on all rows", async () => {
    const result = await proveInterleavingSafety(shop(true), [once], { lean });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    if (result.status !== "proved") return;
    expect(result.region).toHaveLength(3);
    expect(result.axioms).not.toContain("sorryAx");
    expect(result.source).toContain("theorem safety : Safety.Guarantee model environment");
    expect(result.source).toContain("theorem faultTraces : FaultTrace.Guarantee model region");
    expect(result.source).toContain("theorem effectTraces : EffectTrace.Guarantee model region");
    expect(result.source.match(/example : FaultTrace.source model/g)).toHaveLength(16);
    expect(result.source.match(/example : model.ians/g)).toHaveLength(16);
    expect(result.source.match(/example : model.translate.tians/g)).toHaveLength(16);
    expect(result.source.match(/example : law0.translate.eval/g)).toHaveLength(8);
  });

  it("does not certify stale writes or a restock that enables a second sale", async () => {
    const external = [{ before: { stock: 0, a: true, b: false }, after: { stock: 1, a: true, b: false } }];
    for (const result of [await proveInterleavingSafety(shop(false), [once]),
      await proveInterleavingSafety(shop(true), [once], { external })]) {
      expect(result).toMatchObject({ status: "undetermined", reason: expect.stringContaining("sold once") });
    }
  });

  type Flags = { bad: boolean; done: boolean };
  const safe = c.invariant<Flags>("never bad", s => s.bad.$eq(false));
  const ready = { bad: false, done: false };
  const done = { bad: false, done: true };
  const bad = { bad: true, done: false };
  const job = (first: Flags, failure: Flags) => c.machine("job", {
    state: c.object({ bad: c.boolean(), done: c.boolean() }), command: c.object({}), initial: [ready],
    update: () => ({ effects: [
      c.effect<Flags>("prepare", first, { writes: ["done"] }),
      c.effect<Flags>("commit", done, { failure }),
    ] }),
  });

  withLean("checks intermediate writes, failure states and environment steps without a termination premise", async () => {
    const machine = job(done, ready);
    const result = await proveInterleavingSafety(machine, [safe], { lean, external: [{ before: done, after: ready }] });
    expect(result.status, result.status === "undetermined" ? result.reason : "").toBe("proved");
    expect(result.source).toContain("example : Safety.outcomes model");
    if (result.status !== "proved") return;
    for (const before of result.region) {
      const outcomes = runMachineOutcomes(machine, before, {}, { crashes: true });
      expect(outcomes).toHaveLength(6);
      for (const outcome of outcomes) expect(result.region).toContainEqual(outcome.result?.state);
    }
    const cycle = c.machine("cycle", {
      state: c.object({ bad: c.boolean(), done: c.boolean() }),
      command: c.object({ a: c.literal("é"), b: c.literal("y") }), initial: [ready],
      // Parsing normalizes the decomposed accent and reverses the field order.
      update: s => ({ state: s, commands: [{ b: "y", a: "e\u0301" as "é" }] as const }),
    });
    const proof = await proveInterleavingSafety(cycle, [safe], { lean });
    expect(proof.status, proof.status === "undetermined" ? proof.reason : "").toBe("proved");
  });

  withLean("distinguishes failure, death after commit, and success with pending siblings", async () => {
    const command = c.object({ op: c.enum(["start", "job", "sibling", "child"] as const) });
    type Cmd = c.Infer<typeof command>;
    type Answer = { state: Flags; commands: readonly Cmd[] } |
      { effects: readonly c.Effect<Flags>[]; commands: readonly Cmd[] };
    const machine = c.machine("queue", {
      state: c.object({ bad: c.boolean(), done: c.boolean() }), command, initial: [ready],
      update: (s, c0) => c.choose<Answer>(c0.op.$eq("start"), {
        state: s, commands: [{ op: "job" }, { op: "sibling" }],
      }, c.choose<Answer>(c0.op.$eq("job"), {
        effects: [c.effect<Flags>("prepare", done), c.effect<Flags>("commit", done, { failure: ready })],
        commands: [{ op: "child" }],
      }, { state: s, commands: [] })),
    });
    const runs = runMachineOutcomes(machine, ready, { op: "start" }, { crashes: true });
    const steps = runs.map(run => run.result!.steps.map(step => step.command.op));
    expect(steps[0]).toStrictEqual(["start", "job", "sibling", "child"]);
    expect(steps[4]).toStrictEqual(["start", "job", "sibling"]);
    expect(runs[4]!.result!.state).toStrictEqual(ready);
    expect(steps[5]).toStrictEqual(["start", "job"]);
    expect(runs[5]!.result!.state).toStrictEqual(done);
    const proof = await proveInterleavingSafety(machine, [safe], { lean });
    expect(proof.status, proof.status === "undetermined" ? proof.reason : "").toBe("proved");
    expect(proof.source).toContain("EffectTrace.source model s0 c1 s1 true = some [[],");
    expect(proof.source).toContain("⟨.failed, s0, true, false, []⟩, ⟨.writeCrash, s1, false, false, []⟩");
    expect(proof.source).toContain("FaultTrace.source model s0 c1 = [⟨s1, [c3], false, false⟩");
  });

  withLean("chooses individual effects and follows external edges discovered later", async () => {
    const machine = c.machine("choice", {
      state: c.object({ bad: c.boolean(), done: c.boolean() }), command: c.object({}), initial: [ready],
      update: s => ({ effects: [c.choose<c.Effect<Flags>>(s.done.$eq(true),
        c.effect<Flags>("hold", s, { ifUnchanged: true }), c.effect<Flags>("wait", ready, { writes: [] }))] }),
    });
    const proof = await proveInterleavingSafety(machine, [safe], { lean, external: [{ before: ready, after: done }] });
    expect(proof.status, proof.status === "undetermined" ? proof.reason : "").toBe("proved");
    expect(proof.source).toContain("theorem clocks : EffectTrace.ClockGuarantee model environment region");
    expect(proof.source).toContain("theorem mixedTraces : EffectTrace.MixedGuarantee model environment region");
    if (proof.status === "proved") expect(proof.region).toStrictEqual([ready, done]);
    expect(await proveInterleavingSafety(machine, [safe], {
      external: [{ before: done, after: bad }, { before: ready, after: done }],
    })).toMatchObject({ status: "undetermined", reason: expect.stringContaining("never bad") });
  });

  it("refuses a missing negative-zero command that would change the inferred write set", async () => {
    type State = { n: number; locked: boolean };
    type Answer = { state: State } | { effects: readonly c.Effect<State>[] };
    const machine = c.machine("zero", {
      state: c.object({ n: c.int().min(0).max(1), locked: c.boolean() }),
      command: c.object({ promote: c.boolean(), n: c.int().min(0).max(0) }),
      initial: [{ n: 0, locked: false }],
      update: (s, cmd) => c.choose<Answer>(cmd.promote.$eq(true), { state: { n: 1, locked: true } },
        { effects: c.choose<readonly c.Effect<State>[]>(s.locked.$eq(false),
          [c.effect<State>("write", { n: cmd.n, locked: false })], []) }),
    });
    const law = c.invariant<State>("locked", s => s.locked.$eq(false).$or(s.n.$eq(1)));
    const spec = specifyMachine(machine, { invariants: [law] });
    const run = (n: number) => checkInterleavings(spec, { copies: [{ promote: false, n }, { promote: true, n: 0 }] });
    expect(run(0).status).toBe("held");
    expect(run(-0).status).toBe("broken");
    expect(await proveInterleavingSafety(machine, [law])).toMatchObject({
      status: "undetermined", reason: expect.stringContaining("accepts -0"),
    });
  });

  it("checks unsafe prefixes even when the last write would repair them", async () => {
    for (const machine of [job(bad, ready), job(done, bad)]) {
      expect(await proveInterleavingSafety(machine, [safe])).toMatchObject({
        status: "undetermined", reason: expect.stringContaining("never bad"),
      });
    }
  });

  it("refuses incomplete domains, unsupported rules, missing laws and invalid external states", async () => {
    const machine = job(done, ready);
    expect(await proveInterleavingSafety(machine, [])).toMatchObject({ status: "undetermined" });
    for (const [opts, reason] of [[{ domainLimit: 1 }, "exhaustive"],
      [{ external: [{ before: ready, after: { ...done, bad: 0 } as never }] }, "External target"],
      [{ lean: "/nonexistent/lean" }, "no lean executable"]] as const) {
      expect(await proveInterleavingSafety(machine, [safe], opts)).toMatchObject({
        status: "undetermined", reason: expect.stringContaining(reason),
      });
    }
    const text = c.machine("text", {
      state: c.object({ word: c.literal("yes") }), command: c.object({}), initial: [{ word: "yes" }],
      update: s => ({ state: s }),
    });
    const length = c.invariant<{ word: string }>("long", s => s.word.$length().$gt(0));
    expect(await proveInterleavingSafety(text, [length])).toMatchObject({ status: "undetermined" });
  });
});
