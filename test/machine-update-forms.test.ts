import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

const State = c.object({ a: c.int().min(0).max(3), b: c.boolean(), step: c.enum(["x", "y"] as const) });
type S = c.Infer<typeof State>;
const Command = c.variants("type", { go: c.object({}), bump: c.object({}) });
type Cmd = c.Infer<typeof Command>;
const start: S = { a: 1, b: true, step: "x" };

// The same machine, once with the unchanged fields kept by a spread and once with every field listed.
const kept = c.machine("kept", {
  state: State, command: Command, initial: [start],
  update: (state, command) => c.matchValue<typeof Command, { state: S }>(Command, command, {
    go: () => ({ state: { ...state, step: "y" as const } }),
    bump: () => ({ state: { ...state, a: c.choose(state.a.$lt(3), state.a.$plus(1), state.a) } }),
  } as never),
});
const listed = c.machine("kept", {
  state: State, command: Command, initial: [start],
  update: (state, command) => c.matchValue<typeof Command, { state: S }>(Command, command, {
    go: () => ({ state: { a: state.a, b: state.b, step: "y" as const } }),
    bump: () => ({ state: { a: c.choose(state.a.$lt(3), state.a.$plus(1), state.a), b: state.b, step: state.step } }),
  } as never),
});

describe("an update that spreads the state", () => {
  it("keeps the fields it does not name", () => {
    expect(c.runMachine(kept, start, { type: "go" }).state).toStrictEqual({ a: 1, b: true, step: "y" });
  });

  it("lets a later field replace the one the spread brought", () => {
    expect(c.runMachine(kept, start, { type: "bump" }).state).toStrictEqual({ a: 2, b: true, step: "x" });
  });

  it("is checked as the update that lists every field", () => {
    const options = {};
    const report = (machine: typeof kept) => v.checkMachine(v.specifyMachine(machine, {
      invariants: [v.invariant<S>("a stays low", state => state.a.$lte(3))],
    }), options);
    expect(report(kept)).toStrictEqual(report(listed));
  });

  it("is drawn and translated as the update that lists every field", () => {
    const specified = (machine: typeof kept) => v.specifyMachine(machine, {});
    expect(v.diagramMachine(specified(kept))).toStrictEqual(v.diagramMachine(specified(listed)));
    expect(v.toTla(specified(kept))).toStrictEqual(v.toTla(specified(listed)));
  });

  it("refuses a field the state does not declare", () => {
    const stray = c.machine("stray", {
      state: State, command: Command, initial: [start],
      update: state => ({ state: { ...state, extra: 1 } }) as never,
    });
    expect(() => c.runMachine(stray, start, { type: "go" })).toThrow(/extra/);
  });

  it("is refused for a state that is a sum, whose fields depend on the case", () => {
    const Sum = c.variants("kind", { on: c.object({ n: c.int().min(0).max(1) }), off: c.object({}) });
    expect(() => c.machine("sum", {
      state: Sum, command: Command, initial: [{ kind: "off" }],
      update: state => ({ state: { ...state } }) as never,
    })).toThrow(/spread.*sum|sum.*spread/i);
  });
});

describe("an update that gives a boolean field a condition", () => {
  const Flag = c.object({ a: c.int().min(0).max(3), big: c.boolean() });
  type F = c.Infer<typeof Flag>;
  const Tick = c.enum(["tick"] as const);
  const flagged = (wrap: (condition: ReturnType<ReturnType<typeof c.object>["parse"]> extends never ? never : any) => unknown) => c.machine("flag", {
    state: Flag, command: Tick, initial: [{ a: 0, big: false }],
    update: state => ({ state: { a: c.choose(state.a.$lt(3), state.a.$plus(1), state.a), big: wrap(state.a.$gte(1)) } }) as never,
  });
  const written = flagged(condition => condition);
  const wrapped = flagged(condition => c.choose(condition, true, false));

  it("reads the condition as the boolean it is", () => {
    expect(c.runMachine(written, { a: 0, big: false }, "tick").state).toStrictEqual({ a: 1, big: false });
    expect(c.runMachine(written, { a: 1, big: false }, "tick").state).toStrictEqual({ a: 2, big: true });
  });

  it("reads one inside a choice between whole states, where a schema is not at hand", () => {
    const machine = c.machine("inside", {
      state: Flag, command: Tick, initial: [{ a: 0, big: false }],
      update: state => ({ state: c.choose(state.a.$lt(3), { a: state.a.$plus(1), big: state.a.$gte(1) }, state) }) as never,
    });
    expect(c.runMachine(machine, { a: 1, big: false }, "tick").state).toStrictEqual({ a: 2, big: true });
  });

  it("is checked on both branches, as the choice between true and false is", () => {
    const report = (machine: typeof written) => v.checkMachine(v.specifyMachine(machine, {
      invariants: [v.invariant<F>("big from two", state => c.iff(state.big.$eq(true), state.a.$gte(2)) as never)],
    }));
    expect(report(written)).toStrictEqual(report(wrapped));
    expect(report(written).status).toBe("held");
  });

  it("still refuses a condition given to a field that is not a boolean", () => {
    const wrong = c.machine("wrong", {
      state: Flag, command: Tick, initial: [{ a: 0, big: false }],
      update: state => ({ state: { a: state.a.$gte(2), big: false } }) as never,
    });
    expect(() => c.runMachine(wrong, { a: 0, big: false }, "tick")).toThrow(/Expected an integer/);
  });
});

describe("a boolean field given to the combinators", () => {
  const Flags = c.variants("type", { go: c.object({ x: c.boolean(), y: c.boolean() }) });
  const Answer = c.object({ answer: c.enum(["yes", "no"] as const) });
  const answered = (condition: (flags: { x: never; y: never }) => unknown) => c.machine("flags", {
    state: Answer, command: Flags, initial: [{ answer: "no" }],
    update: (_state, command) => ({
      state: { answer: c.choose(condition(command as never) as never, "yes" as const, "no" as const) },
    }) as never,
  });
  const run = (machine: ReturnType<typeof answered>, x: boolean, y: boolean) =>
    (c.runMachine(machine, { answer: "no" }, { type: "go", x, y }).state as { answer: string }).answer;
  const table = (machine: ReturnType<typeof answered>) =>
    [[true, true], [true, false], [false, true], [false, false]].map(([x, y]) => run(machine, x!, y!));

  it("reads c.not(x) as not x", () => {
    expect(table(answered(f => c.not(f.x)))).toStrictEqual(["no", "no", "yes", "yes"]);
  });

  it("reads c.or(x, y) as x or y", () => {
    expect(table(answered(f => c.or(f.x, f.y)))).toStrictEqual(["yes", "yes", "yes", "no"]);
  });

  it("reads c.and(x, y) as x and y", () => {
    expect(table(answered(f => c.and(f.x, f.y)))).toStrictEqual(["yes", "no", "no", "no"]);
  });

  it("reads implies, iff and ite the same way", () => {
    expect(table(answered(f => c.implies(f.x, f.y)))).toStrictEqual(["yes", "no", "yes", "yes"]);
    expect(table(answered(f => c.iff(f.x, f.y)))).toStrictEqual(["yes", "no", "no", "yes"]);
    expect(table(answered(f => c.ite(f.x, f.y, c.not(f.y))))).toStrictEqual(["yes", "no", "no", "yes"]);
  });

  it("keeps x.$eq(true) as it was", () => {
    expect(table(answered(f => (f.x as { $eq(value: boolean): never }).$eq(true)))).toStrictEqual(["yes", "yes", "no", "no"]);
  });

  it("reads a boolean field of the state as an invariant does", () => {
    const Pair = c.object({ x: c.boolean(), y: c.boolean() });
    const machine = c.machine("pair", {
      state: Pair, command: c.enum(["flip"] as const), initial: [{ x: true, y: false }],
      update: state => ({ state: { x: state.y, y: state.x } }) as never,
    });
    const report = v.checkMachine(v.specifyMachine(machine, {
      invariants: [v.invariant<c.Infer<typeof Pair>>("one of them", state => c.or(state.x, state.y) as never)],
    }));
    expect(report.status).toBe("held");
  });
});

describe("what the types accept", () => {
  const Flags = c.object({ a: c.int(), big: c.boolean(), note: c.string().optional() });
  it("takes a condition for a boolean field, and a boolean field for choose, without a cast", () => {
    const machine = c.machine("typed", {
      state: Flags, command: c.enum(["go"] as const), initial: [{ a: 1, big: false }],
      update: state => ({ state: { a: state.a, big: state.a.$gte(2), ...{} } }),
    });
    const chosen = c.machine("typed-choose", {
      state: Flags, command: c.enum(["go"] as const), initial: [{ a: 1, big: true }],
      update: state => ({ state: { a: c.choose(state.big, 1, 0), big: state.big } }),
    });
    expect(c.runMachine(machine, { a: 3, big: false }, "go").state).toStrictEqual({ a: 3, big: true });
    expect(c.runMachine(chosen, { a: 5, big: false }, "go").state).toStrictEqual({ a: 0, big: false });
  });
});

describe("a condition inside an effect", () => {
  const Flags = c.object({ a: c.int().min(0).max(3), big: c.boolean() });
  const build = (written: boolean) => c.machine("effected", {
    state: Flags, command: c.enum(["go"] as const), initial: [{ a: 1, big: false }],
    update: state => ({
      effects: [c.effect("store", { a: state.a, big: written ? c.choose(state.a.$gte(2), true, false) : state.a.$gte(2) })],
    }),
  });
  it("is still an effect, so the TLA+ translation reads it as the written choose does", async () => {
    const [short, written] = [build(false), build(true)];
    const verdict = async (machine: typeof short) => (await v.checkMachineTla(v.specifyMachine(machine, { invariants: [] }))).status;
    expect(await verdict(written)).toBe("held");
    expect(await verdict(short)).toBe("held");
  });
});

describe("what a spread refuses and what an effect literal takes", () => {
  it("refuses to spread a state with a field named like a term operator", () => {
    const Odd = c.object({ $length: c.int(), n: c.int() });
    expect(() => c.machine("odd", {
      state: Odd, command: c.enum(["go"] as const), initial: [{ $length: 1, n: 1 }],
      // @ts-expect-error a spread brings no field that a term reads as an operator
      update: state => ({ state: { ...state, n: 1 } }),
    })).toThrow(/\$length/);
  });

  it("types a condition in the state of a literal effect without a cast", () => {
    const Flags = c.object({ n: c.int().min(0).max(3), flag: c.boolean() });
    const literal = c.machine("literal", {
      state: Flags, command: c.enum(["go"] as const), initial: [{ n: 0, flag: false }],
      update: state => ({ effects: [{ kind: "effect" as const, name: "store", state: { n: state.n, flag: state.n.$gte(2) } }] }),
    });
    expect(literal.name).toBe("literal");
  });
});

describe("a copied rule written for a boolean field", () => {
  const Flags = c.object({ n: c.int().min(0).max(3), flag: c.boolean() });
  it("is read as the condition it copies, as the rule itself is", () => {
    const machine = c.machine("copied", {
      state: Flags, command: c.enum(["go"] as const), initial: [{ n: 0, flag: false }],
      update: state => ({ state: { n: state.n, flag: { ...state.n.$gte(2) } as c.Rule } }),
    });
    expect(c.runMachine(machine, { n: 3, flag: false }, "go").state).toStrictEqual({ n: 3, flag: true });
    expect(c.runMachine(machine, { n: 1, flag: true }, "go").state).toStrictEqual({ n: 1, flag: false });
  });
});
