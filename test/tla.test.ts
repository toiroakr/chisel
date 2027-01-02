import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { check } from "../src/manyan-check.js";
import { Compiler } from "../src/tla.js";
import { orderSpecification } from "../examples/order-machine.spec.js";

describe("TLA+ translation of executable machines", () => {
  it("matches a nested variant with its own schema", async () => {
    const Inner = c.variants("tag", { off: c.object({}), on: c.object({}) });
    const State = c.object({ inner: Inner, flag: c.boolean() });
    const machine = c.machine("nested match", { state: State, command: c.boolean(), initial: [{ inner: { tag: "off" }, flag: false }],
      update: state => ({ state: { inner: state.inner,
        flag: c.matchValue<typeof Inner, boolean>(Inner, state.inner, { off: () => true, on: () => false }) } }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("off", state => state.flag.$eq(false))] });
    expect(v.checkMachine(spec)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "broken" });
  });
  it("compares null with a sequence and a record: TLC finds them different, as TypeScript does", async () => {
    const State = c.object({ nothing: c.literal(null), list: c.array(c.boolean()).max(1), record: c.object({ x: c.int().min(0).max(1) }) });
    const machine = c.machine("null kinds", { state: State, command: c.boolean(), initial: [{ nothing: null, list: [], record: { x: 0 } }], update: state => ({ state }) });
    type Term = { $ne(other: unknown): never; $eq(other: unknown): never };
    const held = v.specifyMachine(machine, { invariants: [
      c.invariant<c.Infer<typeof State>>("apart from a sequence", state => (state.nothing as never as Term).$ne(state.list)),
      c.invariant<c.Infer<typeof State>>("apart from a record", state => (state.nothing as never as Term).$ne(state.record)),
    ] });
    expect(v.checkMachine(held)).toMatchObject({ status: "held" });
    expect(await v.checkMachineTla(held)).toMatchObject({ status: "held" });
    const broken = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("same", state => (state.nothing as never as Term).$eq(state.list))] });
    expect(v.checkMachine(broken)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(broken)).toMatchObject({ status: "broken" });
  });
  describe("an ordering of enums, strings and booleans", () => {
    type Term = { $lt(other: unknown): never; $lte(other: unknown): never; $gt(other: unknown): never; $gte(other: unknown): never };
    // Code point order is not UTF-16 order: U+FFFF comes before U+10000, which is the pair D800 DC00 in UTF-16.
    const Level = c.enum(["High", "low", "mid", "\uffff", "\u{10000}"] as const);
    const State = c.object({ level: Level, flag: c.boolean() });
    const machine = c.machine("ordered", { state: State, command: c.boolean(),
      initial: (Level.values as readonly string[]).flatMap(level => [false, true].map(flag => ({ level, flag }))) as never,
      update: (state, command) => ({ state: { level: c.choose((command as never as { $eq(v: boolean): never }).$eq(true), "mid" as const, "High" as const), flag: command } }) as never });
    const holding = (name: string, rule: (state: { level: Term; flag: Term }) => unknown) =>
      v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>(name, state => rule(state as never) as never)] });
    const agree = async (spec: ReturnType<typeof holding>, status: "held" | "broken") => {
      expect(v.checkMachine(spec)).toMatchObject({ status });
      expect(await v.checkMachineTla(spec)).toMatchObject({ status });
    };
    it("holds what code point order holds", async () => {
      await agree(holding("upper case before lower case", state => state.level.$gte("High")), "held");
      await agree(holding("a character past the plane 0 is above U+FFFF", state => state.level.$lte("\u{10000}")), "held");
      await agree(holding("booleans: <= holds of equals", state => state.flag.$lte(state.flag)), "held");
      await agree(holding("booleans: < never holds", state => (state.flag as unknown as { $lt(other: unknown): { $not(): never } }).$lt(true).$not()), "held");
    });
    it("finds what code point order breaks", async () => {
      await agree(holding("no level is below low", state => state.level.$lt("low")), "broken");
      await agree(holding("lower case before upper case", state => state.level.$lt("High")), "broken");
      await agree(holding("booleans: > never holds", state => state.flag.$gt(false)), "broken");
    });
  });
  it("represents null apart from an empty object", async () => {
    const State = c.object({ nothing: c.literal(null), empty: c.object({}) });
    const machine = c.machine("null", { state: State, command: c.boolean(), initial: [{ nothing: null, empty: {} }], update: state => ({ state }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("apart", state => (state.nothing as never as { $ne(other: unknown): never }).$ne(state.empty))] });
    expect(v.checkMachine(spec)).toMatchObject({ status: "held" });
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "held" });
  });
  it("maps an array nested inside the state", async () => {
    const Item = c.boolean();
    const State = c.object({ items: c.array(Item).max(1) });
    const machine = c.machine("nested map", { state: State, command: c.boolean(), initial: [{ items: [false] }],
      update: state => ({ state: { items: c.map(Item, Item, state.items, item => c.choose(item.$eq(false), true, item)) } }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("off", state => state.items.$all(item => item.$eq(false)))] });
    expect(v.checkMachine(spec)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "broken" });
  });
  it("writes a negative literal operand of a product in parentheses, which TLA+ needs", async () => {
    const State = c.object({ n: c.int().min(-3).max(3) });
    const machine = c.machine("negative factor", { state: State, command: c.boolean(), initial: [{ n: 1 }],
      update: state => ({ state: { n: c.arithmetic("multiply", state.n, -1) } }) });
    const spec = v.specifyMachine(machine);
    expect(v.toTla(spec).source).toContain("(-1)");
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "held" });
  });
  it("keeps field names that are not TLA+ identifiers", async () => {
    const State = c.object({ "foo-bar": c.boolean() });
    const machine = c.machine("field names", { state: State, command: c.boolean(), initial: [{ "foo-bar": false }],
      update: (_state, command) => ({ state: { "foo-bar": command } }) });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<c.Infer<typeof State>>("off", state => state["foo-bar"].$eq(false))] });
    expect(v.checkMachine(spec)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "broken" });
  });
  it("writes an empty object as a set holding the empty set and an empty array as a sequence", async () => {
    const State = c.object({ empty: c.object({}), none: c.array(c.boolean()).max(0) });
    const machine = c.machine("empty", { state: State, command: c.boolean(), initial: [{ empty: {}, none: [] }], update: state => ({ state }) });
    const spec = v.specifyMachine(machine);
    expect(v.toTla(spec).source).toContain("[empty |-> {{}}, none |-> <<>>]");
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "held" });
  });
  it("reads an array's length as the runtime does", async () => {
    const State = c.object({ items: c.array(c.boolean()).max(1), count: c.int().min(0).max(1) });
    const declaration = c.machine("length", { state: State, command: c.boolean(), initial: [{ items: [], count: 0 }],
      update: state => ({ state: { items: state.items, count: c.choose(state.items.$length().$eq(0), 1, 0) } }),
    });
    const spec = v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof State>>("zero", state => state.count.$eq(0))] });
    expect(v.checkMachine(spec)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "broken" });
  });
  it("checks the same business reducer and invariant with Manyan", async () => {
    const translation = v.toTla(orderSpecification);
    expect(translation.source).toContain("Step(s, c) ==");
    expect(translation.source).toContain("pending' = Tail(pending) \\o");
    expect(await v.checkMachineTla(orderSpecification)).toMatchObject({ status: "held" });
  });

  it("reports a violated invariant in TLA+", async () => {
    const state = c.int().min(0).max(2);
    const declaration = c.machine("counter", {
      state, command: c.enum(["advance"] as const), initial: [0],
      update: value => ({ state: c.choose(value.$lt(2), value.$plus(1), value) }),
    });
    expect(await v.checkMachineTla(v.specifyMachine(declaration, { invariants: [c.invariant<number>("at most one", value => value.$lte(1))] }))).toMatchObject({
      status: "broken", reason: "at most one", trace: [{ state: "0" }, { state: "1" }, { state: "2" }],
    });
  });

  it("checks a transition that pairs records by key", async () => {
    const Order = c.object({ id: c.enum(["a"] as const), phase: c.enum(["draft", "issued"] as const) });
    const State = c.object({ orders: c.array(Order).max(1) });
    const declaration = c.machine("reopen", {
      state: State, command: c.enum(["reopen"] as const),
      initial: [{ orders: [{ id: "a", phase: "issued" }] }],
      update: () => ({ state: { orders: [{ id: "a" as const, phase: "draft" as const }] } }),
    });
    const specification = v.specifyMachine(declaration, { transitions: [c.transition<c.Infer<typeof Order>>("issued stays issued", { each: "orders", by: "id" },
      (before, after) => before.phase.$ne("issued").$or(after.phase.$eq("issued")))] });
    expect(v.checkMachine(specification)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "broken" });
  });

  it("finds a violated quantified invariant after a mapped array step", async () => {
    const Item = c.int().min(0).max(1);
    const State = c.array(Item).max(1);
    const declaration = c.machine("array", {
      state: State, command: c.boolean(), initial: [[0]],
      update: state => ({ state: c.map(Item, Item, state, item => c.choose(item.$eq(0), 1, item)) }),
    });
    const specification = v.specifyMachine(declaration, { invariants: [c.invariant<readonly number[]>("all entries stay zero", values =>
      values.$all(value => value.$eq(0)))] });
    expect(v.checkMachine(specification)).toMatchObject({ status: "broken" });
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "broken", reason: "all entries stay zero" });
  });

  it("does not claim a proof for an open state space", async () => {
    const declaration = c.machine("open", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state }) });
    const counting = c.machine("counting", { state: c.int(), command: c.boolean(), initial: [0], update: state => ({ state: c.arithmetic("add", state, 1) }) });
    expect(() => v.toTla(v.specifyMachine(counting), { domainLimit: 20 })).toThrow("holds more than domainLimit (20), and so does what the machine reaches");
    expect(await v.checkMachineTla(v.specifyMachine(counting), { domainLimit: 20 })).toMatchObject({ status: "undetermined" });
    // Where the machine reaches few of them, those are the states TLC is given, and the proof over every state still is not.
    expect(await v.checkMachineTla(v.specifyMachine(declaration))).toMatchObject({ status: "held", states: 2, module: { states: 1 } });
    const wide = c.machine("wide", { state: c.boolean(), command: c.string(), initial: [true], update: state => ({ state }) });
    expect(() => v.toTla(v.specifyMachine(wide))).toThrow("finite, exhaustively enumerated command schema");
  });

  it("reports an indefinitely emitted command as undetermined", async () => {
    const declaration = c.machine("loop", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: (state, command) => ({ state, commands: [command] }),
    });
    expect(await v.checkMachineTla(v.specifyMachine(declaration), { maxCommands: 3 })).toMatchObject({
      status: "undetermined", reason: "TLA+ exploration exceeded maxCommands (3)",
    });
    const draining = c.machine("drains at limit", {
      state: c.int().min(0).max(3), command: c.boolean(), initial: [0],
      update: state => ({ state: c.choose(state.$lt(3), state.$plus(1), state),
        commands: c.choose(state.$lt(2), [true], [] as const) }),
    });
    expect(await v.checkMachineTla(v.specifyMachine(draining), { maxCommands: 3 })).toMatchObject({ status: "held" });
  });

  describe("arithmetic of whole numbers", () => {
    const Count = c.int().min(0).max(6);
    const doubling = c.machine("double", { state: Count, command: c.enum(["go"] as const), initial: [1],
      update: value => ({ state: c.choose(value.$lt(3), c.arithmetic("multiply", value, 2), value) }) });

    it("checks a product of an integer field, as TypeScript does", async () => {
      const kept = v.specifyMachine(doubling, { invariants: [c.invariant<number>("at most six", value => value.$lte(6))] });
      expect(v.checkMachine(kept)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(kept)).toMatchObject({ status: "held", validation: { status: "validated" } });
      expect(v.toTla(kept).source).toContain("(s * 2)");
    });

    it("finds the same violation and the same run", async () => {
      const broken = v.specifyMachine(doubling, { invariants: [c.invariant<number>("at most three", value => value.$lte(3))] });
      expect(v.checkMachine(broken)).toMatchObject({ status: "broken", counterexample: { start: 1, commands: ["go", "go"],
        steps: [{ command: "go", before: 1, after: 2 }, { command: "go", before: 2, after: 4 }] } });
      expect(await v.checkMachineTla(broken)).toMatchObject({ status: "broken", reason: "at most three", trace: [{ state: "1" }, { state: "2" }, { state: "4" }] });
    });

    it("takes an integer read through a bind, under the schema it was bound under", async () => {
      const bound = c.machine("bound", { state: Count, command: c.enum(["go"] as const), initial: [1],
        update: value => c.bind<number, any>(Count, value, (local: any) => ({ state: c.choose(local.$lt(3), c.arithmetic("add", local, 1), local) })) as never });
      const kept = v.specifyMachine(bound, { invariants: [c.invariant<number>("at most six", value => value.$lte(6))] });
      expect(v.toTla(kept).source).toContain("LET local");
      expect(await v.checkMachineTla(kept)).toMatchObject({ status: "held", validation: { status: "validated" } });
    });

    it("reports an unsafe number product as undetermined, even if the final result is safe", async () => {
      // a singleton schema, so that the domain is enumerable and the check reaches the arithmetic
      const Wide = c.int().min(2147483647).max(2147483647);
      const wide = c.machine("wide", { state: Wide, command: c.enum(["go"] as const), initial: [2147483647],
        update: value => ({ state: c.arithmetic("subtract", c.arithmetic("multiply", value, value), c.arithmetic("multiply", value, value)) }) as never });
      const specification = v.specifyMachine(wide, { invariants: [c.invariant<number>("zero or more", value => value.$gte(0))] });
      const report = await v.checkMachineTla(specification);
      expect(report).toMatchObject({ status: "undetermined", reason: expect.stringContaining("CHOOSE") });
    });

    it("folds -0 and text not in NFC where a rule compares them as scalars, and refuses them inside an array or a record, where deepEqual tells them apart", () => {
      const compiler = new Compiler(c.object({}) as never, c.object({}) as never);
      expect(() => compiler.value(-0, new Map())).toThrow("negative zero except as an operand of a comparison");
      expect(compiler.value("e\u0301", new Map())).toBe('"\u00e9"');
      expect(compiler.value("\u00e9", new Map())).toBe('"\u00e9"');
      expect(() => compiler.value([-0], new Map())).toThrow("negative zero except as an operand of a comparison");
      expect(() => compiler.value({ a: -0 }, new Map())).toThrow("negative zero except as an operand of a comparison");
      expect(() => compiler.value(["e\u0301"], new Map())).toThrow("in NFC");
      expect(compiler.value([0], new Map())).toBe("<<0>>");
    });

    it("refuses -0 in a map body and a non-NFC constant of includes, where TypeScript compares exactly", () => {
      const Item = c.int().min(-1).max(1);
      const mapped = v.specifyMachine(c.machine("mapped zero", { state: c.array(Item).max(1), command: c.boolean(), initial: [[0]],
        update: state => ({ state: c.map(Item, Item, state as never, () => -0 as never) }) as never }));
      expect(() => v.toTla(mapped)).toThrow("negative zero except as an operand of a comparison");
      type Term = { $includes(other: unknown): never };
      const Name = c.enum(["\u00e9"] as const);
      const including = (constant: string) => v.specifyMachine(c.machine("includes text", { state: c.array(Name).max(1), command: c.boolean(), initial: [["\u00e9"]], update: state => ({ state }) }),
        { invariants: [c.invariant<string[]>("holds it", state => (state as never as Term).$includes(constant))] });
      expect(() => v.toTla(including("e\u0301"))).toThrow("in NFC");
      expect(v.toTla(including("\u00e9")).source).toContain("\u00e9");
    });

    it("keeps the refusal where TypeScript and TLC would disagree: a list holding -0 is not the list holding 0 to TypeScript, and is one to TLC", async () => {
      const State = c.array(c.int().min(-1).max(1)).max(1);
      type Term = { $eq(other: unknown): never };
      const specify = (initial: number) => v.specifyMachine(c.machine("zero list", { state: State, command: c.boolean(), initial: [[initial]], update: state => ({ state }) }),
        { invariants: [c.invariant<number[]>("is zero list", state => (state as never as Term).$eq([0]))] });
      expect(v.checkMachine(specify(-0))).toMatchObject({ status: "broken" });
      expect(() => v.toTla(specify(-0))).toThrow("negative zero except as an operand of a comparison");
      expect(v.toTla(specify(0)).source).toContain("<<0>>");
    });

    it("writes -0 as 0 as an operand of a comparison, where TypeScript and TLC give the same verdict, and refuses it as a state", async () => {
      const Small = c.int().min(-1).max(1);
      const machine = c.machine("scalar zero", { state: Small, command: c.enum(["go"] as const), initial: [0], update: value => ({ state: value }) as never });
      for (const bound of [0, 1]) {
        const specification = v.specifyMachine(machine, { invariants: [c.invariant<number>(`is ${bound}`, value => value.$eq(bound === 0 ? -0 : 1))] });
        const native = v.checkMachine(specification);
        expect(native.status).toBe(bound === 0 ? "held" : "broken");
        expect(await v.checkMachineTla(specification)).toMatchObject({ status: native.status, validation: { status: "validated" } });
      }
      // a step from 0 to -0 is a change to checkMachine (deepEqual), and none to TLC
      const stepped = c.machine("zero state", { state: Small, command: c.enum(["go"] as const), initial: [0], update: () => ({ state: -0 }) as never });
      expect(() => v.toTla(v.specifyMachine(stepped))).toThrow("negative zero except as an operand of a comparison");
    });

    it("refuses to certify a state change from zero to arithmetic negative zero", async () => {
      const Small = c.int().min(-2).max(2);
      const declare = (name: string, step: (value: never) => unknown) => c.machine(name, { state: Small, command: c.enum(["go"] as const), initial: [0],
        update: value => ({ state: step(value as never) }) as never });
      const specify = (machine: ReturnType<typeof declare>) => v.specifyMachine(machine, { invariants: [c.invariant<number>("is zero", value => value.$eq(0)), c.invariant<number>("not below zero", value => value.$gte(0))] });
      const flipped = specify(declare("flipped", value => c.arithmetic("multiply", value, -1 as never)));
      const kept = specify(declare("kept", value => value));
      // chisel's own exploration tells the -0 that `multiply(0, -1)` computes from 0 (deepEqual compares with Object.is), TLA+ has one zero
      expect(Object.is(0 * -1, -0)).toBe(true);
      expect(v.checkMachine(kept)).toMatchObject({ status: "held", states: 1 });
      expect(v.checkMachine(flipped)).toMatchObject({ status: "held", states: 2 });
      // Scalar comparisons agree, but the state counts already differ. A
      // transition guard could observe the change that TLA+ would erase.
      expect(await v.checkMachineTla(kept)).toMatchObject({ status: "held", states: 2, validation: { status: "validated", pairs: 1, of: 1 } });
      expect(await v.checkMachineTla(flipped)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("negative zero") });
    });

    it("takes the field of a command as an operand of a difference", async () => {
      const declaration = c.machine("subtract", { state: c.int().min(0).max(4), command: c.object({ by: c.int().min(0).max(2) }), initial: [4],
        update: (value, command) => ({ state: c.choose(value.$gte(2), c.arithmetic("subtract", value, (command as never as { by: never }).by), value) }) as never });
      const specification = v.specifyMachine(declaration, { invariants: [c.invariant<number>("not negative", value => value.$gte(0))] });
      expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held", validation: { status: "validated", pairs: 15 } });
    });

    it("refuses an operator it does not translate, and says which it does", async () => {
      const declaration = c.machine("halve", { state: Count, command: c.enum(["go"] as const), initial: [4],
        update: value => ({ state: c.concat("a", "b") }) as never });
      const report = await v.proveMachine(v.specifyMachine(declaration, { invariants: [] }), { tlapm: "/nonexistent" } as never);
      expect(JSON.stringify(report)).toContain("it translates add, subtract, multiply, divide and round of whole numbers only");
    });
  });

  describe("an object whose fields may all be left out", () => {
    const State = c.object({ a: c.int().min(0).max(1).optional(), b: c.boolean().optional() });
    type StateValue = c.Infer<typeof State>;
    const adding = (invariants: ReturnType<typeof c.invariant<StateValue>>[]) => v.specifyMachine(c.machine("optional state", {
      state: State, command: c.boolean(), initial: [{}],
      update: (_state, command) => ({ state: c.choose((command as never as { $eq(v: boolean): never }).$eq(true), { a: 1 }, {}) }) as never,
    }), { invariants });

    it("writes the empty object as the empty function, which TLA+ compares with a record", async () => {
      const specification = adding([c.invariant<StateValue>("not b", state => (state as never as { $ne(v: unknown): never }).$ne({ b: true }))]);
      const { source } = v.toTla(specification);
      expect(source).toContain("StateDomain == {<<>>, [b |-> FALSE]");
      expect(source).not.toContain("{{}}");
      expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held", validation: { status: "validated", pairs: 4, of: 4 } });
    });

    it("does not claim held a write that breaks an invariant, and says it is broken", async () => {
      const specification = adding([c.invariant<StateValue>("not a", state => (state as never as { $ne(v: unknown): never }).$ne({ a: 1 }))]);
      expect(v.checkMachine(specification)).toMatchObject({ status: "broken" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "broken", validation: { status: "validated" } });
    });

    it("takes a command whose fields may all be left out", async () => {
      const Command = c.object({ n: c.int().min(0).max(1).optional() });
      const declaration = c.machine("optional command", { state: c.boolean(), command: Command, initial: [false], update: state => ({ state }) });
      const specification = v.specifyMachine(declaration);
      expect(v.toTla(specification).source).toContain("CommandDomain == {<<>>, [n |-> 0], [n |-> 1]}");
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held", validation: { status: "validated" } });
    });

    it("refuses to compare the object with no field with an array, at any depth, which TLA+ reads as the same value", async () => {
      const Box = c.object({ a: c.int().min(0).max(1).optional() });
      const Items = c.array(c.int().min(0).max(1)).max(1);
      type Terms = Record<string, any>;
      const cases: [string, c.AnySchema, unknown, (state: Terms) => unknown][] = ([
        ["an object against an array field", c.object({ box: Box, items: Items }), { box: {}, items: [] }, s => s.box.$ne(s.items)],
        ["the same with $eq", c.object({ box: Box, items: Items }), { box: {}, items: [] }, s => s.box.$eq(s.items)],
        ["an object against the literal []", c.object({ box: Box }), { box: {} }, s => s.box.$ne([])],
        ["an array that may be left out", c.object({ box: Box, items: Items.optional() }), { box: {}, items: [] }, s => s.box.$ne(s.items)],
        ["objects holding one and the other", c.object({ p: c.object({ box: Box }), q: c.object({ box: Items }) }), { p: { box: {} }, q: { box: [] } }, s => s.p.$ne(s.q)],
        ["an object against a literal holding an array", c.object({ p: c.object({ box: Box }) }), { p: { box: {} } }, s => s.p.$ne({ box: [] })],
        ["arrays of the one and of the other", c.object({ boxes: c.array(Box).max(1), lists: c.array(Items).max(1) }), { boxes: [{}], lists: [[]] }, s => s.boxes.$ne(s.lists)],
        ["an array of arrays that includes the object", c.object({ box: Box, lists: c.array(Items).max(1) }), { box: {}, lists: [[]] }, s => s.lists.$includes(s.box)],
      ] as [string, c.AnySchema, unknown, (state: Terms) => unknown][]);
      for (const [label, schema, initial, rule] of cases) {
        const declaration = c.machine("mixed", { state: schema, command: c.boolean(), initial: [initial as never], update: state => ({ state }) });
        const specification = v.specifyMachine(declaration, { invariants: [c.invariant<Terms>("mixed", rule as never)] });
        const report = await v.checkMachineTla(specification);
        expect([label, report.status]).toStrictEqual([label, "undetermined"]);
        expect([label, report.reason]).toStrictEqual([label, expect.stringContaining("an object whose fields may all be left out with an array")]);
      }
    });

    it("answers undetermined, not held or broken, where the literal {} is compared with the state", async () => {
      const specification = adding([c.invariant<StateValue>("empty", state => (state as never as { $ne(v: unknown): never }).$ne({}))]);
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "undetermined" });
    });

    it("still explains a read of a field of the state that holds none", async () => {
      const specification = adding([c.invariant<StateValue>("flag", state => state.b.$eq(false))]);
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("a field that may be left out was read where it is absent") });
    });
  });

  describe("a field that may be left out, in an object with a field that is always there", () => {
    const State = c.object({ phase: c.enum(["open", "closed"] as const), note: c.enum(["a"] as const).optional() });
    const initial = [{ phase: "open" as const, note: "a" as const }, { phase: "open" as const }];
    const invariants = [c.invariant<c.Infer<typeof State>>("a phase", state => state.phase.$eq("open").$or(state.phase.$eq("closed")))];

    it("checks a transition that leaves the field out, against every state with and without it", async () => {
      const declaration = c.machine("optional dropped", { state: State, command: c.enum(["close"] as const), initial, update: () => ({ state: { phase: "closed" as const } }) });
      const specification = v.specifyMachine(declaration, { invariants });
      expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held", validation: { status: "validated", pairs: 3 } });
    });

    it("checks a transition that carries the whole state, with the field or without it", async () => {
      const declaration = c.machine("optional carried", { state: State, command: c.enum(["go"] as const), initial, update: state => ({ state }) });
      const specification = v.specifyMachine(declaration, { invariants: [c.invariant<c.Infer<typeof State>>("open", state => state.phase.$eq("open"))] });
      expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held", validation: { status: "validated" } });
    });

    it("explains a read of the field where it is absent instead of answering", async () => {
      const declaration = c.machine("optional read", { state: State, command: c.enum(["go"] as const), initial,
        update: state => ({ state: { phase: state.phase, note: state.note } }) as never });
      const specification = v.specifyMachine(declaration, { invariants });
      expect(v.checkMachine(specification)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(specification)).toMatchObject({ status: "undetermined", reason: expect.stringContaining("a field that may be left out was read where it is absent") });
    });
  });

  it("does not erase invalid local bind and constructor schemas", async () => {
    const state = c.int().min(0).max(1);
    const command = c.boolean();
    const bound = c.machine("invalid bind", { state, command, initial: [0],
      update: current => c.bind<number, { state: number }>(c.int().min(1), 0, () => ({ state: current })),
    });
    const constructed = c.machine("invalid construction", { state, command, initial: [0],
      update: () => ({ state: c.construct(c.int().min(1), 0) }),
    });
    expect(await v.checkMachineTla(v.specifyMachine(bound))).toMatchObject({ status: "undetermined" });
    expect(await v.checkMachineTla(v.specifyMachine(constructed))).toMatchObject({ status: "undetermined" });
    expect((await v.proveMachine(v.specifyMachine(bound))).status).toBe("undetermined");
    expect((await v.proveMachine(v.specifyMachine(constructed))).status).toBe("undetermined");
  });

  it("binds nested invariant choices to the checked state", async () => {
    const declaration = c.machine("choice invariant", { state: c.boolean(), command: c.boolean(), initial: [false],
      update: state => ({ state }),
    });
    const specification = v.specifyMachine(declaration, {
      invariants: [c.invariant<boolean>("off", state => c.choose(state.$eq(false), true, false))],
    });
    expect(v.toTla(specification).source).toContain("Inv0 == (IF (state = FALSE)");
    expect(await v.checkMachineTla(specification)).toMatchObject({ status: "held" });
  });

  it("refuses a mapped output schema that the runtime would reject", async () => {
    const Item = c.int().min(0).max(1);
    const Output = c.int().min(1);
    const State = c.array(Item).max(1);
    const declaration = c.machine("bad map", { state: State, command: c.boolean(), initial: [[0]],
      update: state => ({ state: c.map(Item, Output, state, element => element) }),
    });
    expect(() => c.runMachine(declaration, [0], true)).toThrow("Invalid local construction");
    expect(await v.checkMachineTla(v.specifyMachine(declaration))).toMatchObject({ status: "undetermined" });
    expect((await v.proveMachine(v.specifyMachine(declaration))).status).toBe("undetermined");
  });

  it("checks command preconditions in TLA+ and names the one that disagrees with the state change", async () => {
    const wrong = v.specifyMachine(orderSpecification.machine, { requires: { allocate: state => state.phase.$ne("issued") } });
    expect(await v.checkMachineTla(wrong)).toMatchObject({
      status: "broken", reason: "allocate: its precondition disagrees with whether it changes the state",
    });
  });

  it("proves each command precondition as two obligations", async () => {
    const proof = await v.proveMachine(orderSpecification);
    const named = proof.obligations.filter(item => item.name.includes("precondition"));
    expect(named.map(item => item.name)).toStrictEqual([
      "allocate precondition allows the change", "allocate precondition forces the change",
      "receive precondition allows the change", "receive precondition forces the change",
    ]);
    expect(proof.status).toBe("proved");
    const wrong = await v.proveMachine(v.specifyMachine(orderSpecification.machine, { requires: { allocate: state => state.phase.$ne("issued") } }));
    expect(wrong.status).toBe("undetermined");
    expect(wrong.obligations.find(item => item.name === "allocate precondition forces the change")?.status).toBe("undetermined");
  }, 60000);

  it("adds the last-command variable only when a precondition is declared", () => {
    expect(v.toTla(v.specifyMachine(orderSpecification.machine)).source).not.toContain("last");
    expect(v.toTla(orderSpecification).source).toContain("last");
  });

  describe("effects", () => {
    const Label = c.enum(["none", "in-progress", "checkpoint"] as const);
    const State = c.object({ label: Label, migrated: c.boolean() });
    const Command = c.variants("type", { deploy: c.object({}), resolve: c.object({}) });
    type Deploy = c.Infer<typeof State>;
    const deploy = c.machine("tla deploy", {
      state: State, command: Command, initial: [{ label: "none", migrated: false }],
      update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
        deploy: () => ({
          effects: [
            c.effect<Deploy>("writeLabel", { label: "in-progress" as const, migrated: state.migrated }),
            c.effect<Deploy>("runScript", { label: "in-progress" as const, migrated: true }),
            c.effect<Deploy>("writeLabel", { label: "checkpoint" as const, migrated: true }),
          ],
        }),
        resolve: () => ({ state: { label: "none" as const, migrated: state.migrated } }),
      } as never),
    });
    const finished = c.invariant<Deploy>("checkpoint means migrated", state => state.label.$ne("checkpoint").$or(state.migrated.$eq(true)));
    const stable = c.invariant<Deploy>("no half-finished deploy", state => state.label.$ne("in-progress"));

    it("explores the failure of every effect", async () => {
      expect(await v.checkMachineTla(v.specifyMachine(deploy, { invariants: [finished] }))).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(v.specifyMachine(deploy, { invariants: [stable] }))).toMatchObject({
        status: "broken", reason: "no half-finished deploy",
      });
    });

    it("holds the whole plan of a command to the domain, as TypeScript does, even where the validation only sampled", async () => {
      const Counter = c.object({ n: c.int().min(0).max(2) });
      type CounterState = c.Infer<typeof Counter>;
      // The state the first effect leaves is outside the domain, and no outcome ends in it: the second effect declares its own failure state,
      // so TypeOK of the outcome TLC chooses holds while TypeScript refuses the plan.
      const plan = (first: number) => c.machine("tla plan", {
        state: Counter, command: c.enum(["go"] as const), initial: [{ n: 0 }],
        update: () => ({
          effects: [
            c.effect<CounterState>("first", { n: first }),
            c.effect<CounterState>("second", { n: 2 }, { failure: { n: 0 } }),
          ],
        }),
      });
      const sampled = { validate: async () => ({ kind: "agrees" as const, validation: { status: "sampled" as const, pairs: 0, of: 1 } }) };
      expect(v.toTla(v.specifyMachine(plan(1))).config).toContain("INVARIANT Plans");
      expect(await v.checkMachineTla(v.specifyMachine(plan(1)), sampled)).toMatchObject({ status: "held" });
      expect(await v.checkMachineTla(v.specifyMachine(plan(7)), sampled)).toMatchObject({
        status: "broken", reason: "Plans",
      });
    });

    it("agrees with the native checker about preconditions after a failure", { timeout: 60000 }, async () => {
      const guarded = c.machine("tla guarded deploy", {
        state: State, command: Command, initial: [{ label: "none", migrated: false }],
        update: (state, command) => c.matchValue<typeof Command, never>(Command, command, {
          deploy: () => ({
            effects: c.choose<readonly c.Effect<Deploy>[]>(state.label.$eq("none"), [
              c.effect<Deploy>("writeLabel", { label: "in-progress" as const, migrated: state.migrated }),
              c.effect<Deploy>("writeLabel", { label: "checkpoint" as const, migrated: state.migrated }),
            ], []),
          }),
          resolve: () => ({ state: { label: "none" as const, migrated: state.migrated } }),
        } as never),
      });
      const right = v.specifyMachine(guarded, { requires: { deploy: state => state.label.$eq("none"), resolve: state => state.label.$ne("none") } });
      expect(v.checkMachine(right).status).toBe("held");
      expect((await v.checkMachineTla(right)).status).toBe("held");
      expect((await v.proveMachine(right)).status).toBe("proved");
      const wrong = v.specifyMachine(guarded, { requires: { deploy: state => state.label.$ne("none") } });
      expect(v.checkMachine(wrong).status).toBe("broken");
      expect((await v.checkMachineTla(wrong)).status).toBe("broken");
    });

    it("proves an invariant over every outcome of the effects", async () => {
      const proof = await v.proveMachine(v.specifyMachine(deploy, { invariants: [finished] }));
      expect(proof.status).toBe("proved");
      const broken = await v.proveMachine(v.specifyMachine(deploy, { invariants: [stable] }));
      expect(broken.status).toBe("undetermined");
      expect(broken.obligations.find(item => item.name === "no half-finished deploy")?.status).toBe("undetermined");
    }, 60000);
  });

  describe("a process dying between effects", () => {
    const State = c.object({ reserved: c.boolean(), charged: c.boolean() });
    type Checkout = c.Infer<typeof State>;
    const checkout = c.machine("tla checkout", {
      state: State, command: c.enum(["checkout"] as const), initial: [{ reserved: false, charged: false }],
      update: state => ({
        effects: [
          c.effect<Checkout>("reserve", { reserved: true, charged: state.charged }, { failure: state }),
          c.effect<Checkout>("charge", { reserved: true, charged: true }, { failure: state }),
        ],
      }),
    });
    const leak = c.invariant<Checkout>("a reservation is never left unpaid", state => state.reserved.$eq(false).$or(state.charged.$eq(true)));
    const paid = c.invariant<Checkout>("a charge implies a reservation", state => state.charged.$eq(false).$or(state.reserved.$eq(true)));

    it("finds what a death leaves only when the specification asks for it", async () => {
      expect((await v.checkMachineTla(v.specifyMachine(checkout, { invariants: [leak] }))).status).toBe("held");
      expect(await v.checkMachineTla(v.specifyMachine(checkout, { invariants: [leak], crashes: true }))).toMatchObject({
        status: "broken", reason: "a reservation is never left unpaid",
      });
    });

    // `Outcomes` of the module is evaluated on its own and compared with the outcomes `outcomesOf` in lean/ChiselTla/Run.lean defines
    // (its hand-worked cases): the Lean theorems share that definition between the two sides, so this is what ties it to the text.
    const outcomesAre = async (specification: v.MachineSpecification<any, any>, state: string, command: string, expected: string[]) => {
      const module = v.toTla(specification);
      const source = module.source.replace(/\n====\s*$/, `\nOutcomesNow == Outcomes(${state}, ${command})\nOutcomesExpected == {${expected.join(", ")}}\nOutcomesAre == OutcomesNow = OutcomesExpected\n====\n`);
      const result = await check({ source, config: `${module.config}\nINVARIANT OutcomesAre\n` });
      return result.status;
    };
    const record = (state: string, stopped: boolean, died: boolean, commands = "<<>>") =>
      `[state |-> ${state}, commands |-> ${commands}, stopped |-> ${stopped ? "TRUE" : "FALSE"}, died |-> ${died ? "TRUE" : "FALSE"}]`;
    const zero = "[reserved |-> FALSE, charged |-> FALSE]";
    const one = "[reserved |-> TRUE, charged |-> FALSE]";
    const two = "[reserved |-> TRUE, charged |-> TRUE]";

    it("lists the outcomes of the effects as the model of the proof defines them", async () => {
      expect(await outcomesAre(v.specifyMachine(checkout, { crashes: true }), zero, `"checkout"`,
        [record(two, false, false), record(zero, true, false), record(zero, true, false), record(zero, true, true), record(one, true, true), record(two, true, true)]))
        .toBe("success");
      expect(await outcomesAre(v.specifyMachine(checkout), zero, `"checkout"`,
        [record(two, false, false), record(zero, true, false)])).toBe("success");
      // a set that is not the outcomes is refused, so the comparison is not vacuous
      await expect(outcomesAre(v.specifyMachine(checkout), zero, `"checkout"`, [record(two, false, false)])).resolves.toBe("error");
    });

    it("leaves the state before an effect that declares no failure state, and indexes the failure of the effect that does", async () => {
      const Pair = c.object({ reserved: c.boolean(), charged: c.boolean() });
      type PairState = c.Infer<typeof Pair>;
      const partial = c.machine("tla partial", {
        state: Pair, command: c.enum(["checkout"] as const), initial: [{ reserved: false, charged: false }],
        update: state => ({
          effects: [
            c.effect<PairState>("reserve", { reserved: true, charged: state.charged }),
            c.effect<PairState>("charge", { reserved: true, charged: true }, { failure: { reserved: false, charged: true } }),
          ],
        }),
      });
      expect(await outcomesAre(v.specifyMachine(partial), zero, `"checkout"`,
        [record(two, false, false), record(zero, true, false), record("[reserved |-> FALSE, charged |-> TRUE]", true, false)])).toBe("success");
    });

    it("makes no death point of a command whose effects list is empty", async () => {
      const Mixed = c.object({ n: c.int().min(0).max(1) });
      const mixed = c.machine("tla mixed", {
        state: Mixed, command: c.enum(["write", "skip"] as const), initial: [{ n: 0 }],
        update: (_state, command) => ({
          effects: c.choose<readonly c.Effect<c.Infer<typeof Mixed>>[]>(command.$eq("write"), [c.effect<c.Infer<typeof Mixed>>("write", { n: 1 })], []),
        }),
      });
      const specification = v.specifyMachine(mixed, { crashes: true });
      expect(v.toTla(specification).source).toContain("IF Len(r.effects) = 0 THEN {} ELSE 0..Len(r.effects)");
      expect((await v.checkMachineTla(specification)).status).toBe("held");
    });

    it("starts commands from the state a death leaves, since the queued commands die with the process", async () => {
      const Phase = c.enum(["idle", "starting", "busy", "corrupt"] as const);
      const Cascade = c.object({ phase: Phase });
      type Cascading = c.Infer<typeof Cascade>;
      const cascade = c.machine("tla cascade", {
        state: Cascade, command: c.enum(["start", "work", "cleanup", "poke"] as const), initial: [{ phase: "idle" }],
        update: ((state: c.TermOf<Cascading>, command: c.TermOf<"start" | "work" | "cleanup" | "poke">) => c.choose(command.$eq("start"),
          { state: { phase: "starting" }, commands: ["work", "cleanup"] } as never,
          c.choose(command.$eq("work"),
            { effects: c.choose<readonly c.Effect<Cascading>[]>(state.phase.$eq("starting"), [c.effect<Cascading>("mark", { phase: "busy" })], []) } as never,
            c.choose(command.$eq("cleanup"),
              { state: { phase: "idle" } } as never,
              { state: { phase: c.choose<Cascading["phase"]>(state.phase.$eq("busy"), "corrupt", state.phase) } } as never)))) as never,
      });
      const healthy = c.invariant<Cascading>("never corrupt", state => state.phase.$ne("corrupt"));
      expect((await v.checkMachineTla(v.specifyMachine(cascade, { invariants: [healthy] }))).status).toBe("held");
      expect(await v.checkMachineTla(v.specifyMachine(cascade, { invariants: [healthy], crashes: true }))).toMatchObject({ status: "broken" });
    });

    it("proves an invariant over the states a death leaves", { timeout: 60000 }, async () => {
      expect((await v.proveMachine(v.specifyMachine(checkout, { invariants: [paid], crashes: true }))).status).toBe("proved");
      expect((await v.proveMachine(v.specifyMachine(checkout, { invariants: [leak], crashes: true }))).status).toBe("undetermined");
    });
  });
  it("refuses a bind of a command field that may be left out, since its absence fails the bind and TLA+ has no absent field", () => {
    const B = c.boolean();
    const Command = c.object({ maybe: B.optional() });
    const machine = c.machine("optional command", { state: c.boolean(), command: Command, initial: [false],
      update: (_state, command) => c.bind(B, (command as never as { maybe: never }).maybe, () => ({ state: false })) as never });
    expect(() => v.toTla(v.specifyMachine(machine))).toThrow("cannot preserve bind schema validation");
  });
});
