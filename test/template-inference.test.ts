import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import type { Chosen, Expression, Template } from "../src/model.js";
import { selfTerm } from "../src/rule.js";

type Equal<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false;
const same = <A, B>(_: Equal<A, B>) => undefined;

describe("a machine's state type", () => {
  const State = c.object({ status: c.enum(["unset", "value"]), n: c.int().min(0).max(3) });
  const Command = c.variants("type", { set: c.object({}) });
  type StateValue = c.Infer<typeof State>;
  type CommandValue = c.Infer<typeof Command>;

  it("comes from the state schema, not from the starts written, so the machine fits a subject typed by the schema", async () => {
    const machine = c.machine("state from the schema", {
      state: State,
      command: Command,
      initial: [{ status: "unset", n: 0 }],
      update: state => ({ state: { status: "value", n: state.n } }),
    });
    const next = c.runMachine(machine, { status: "unset", n: 0 }, { type: "set" }).state;
    same<typeof next.status, "unset" | "value">(true);
    let held: StateValue = { status: "unset", n: 0 };
    const subject = {
      reset: (state: StateValue) => { held = state; },
      run: async (_command: CommandValue) => { held = { status: "value", n: held.n }; },
      read: (): StateValue => held,
    };
    expect((await v.replayMachine(machine, subject, { faults: false })).status).toBe("passed");
  });

  it("reads a value written into an enum field as that value, alone, chosen or spread around", () => {
    const Lamp = c.object({ on: c.boolean(), colour: c.enum(["red", "green", "none"]) });
    const start = { on: false, colour: "none" } as const;
    const written = c.machine("written", { state: Lamp, command: c.enum(["go"]), initial: [start], update: state => ({ state: { on: state.on, colour: "red" } }) });
    const chosen = c.machine("chosen", { state: Lamp, command: c.enum(["go"]), initial: [start], update: state => ({ state: { on: state.on, colour: c.choose(state.on, "red", "green") } }) });
    const first = c.machine("first", { state: Lamp, command: c.enum(["go"]), initial: [start], update: state => ({ state: { ...state, colour: c.cond([[state.on.$eq(true), "red"]], "green") } }) });
    expect(c.runMachine(written, start, "go").state.colour).toBe("red");
    expect(c.runMachine(chosen, start, "go").state.colour).toBe("green");
    expect(c.runMachine(first, { on: true, colour: "none" }, "go").state.colour).toBe("red");
  });

  it("reads a value a start derives for an enum field as that value", () => {
    const Lamp = c.object({ on: c.boolean(), colour: c.enum(["red", "green", "none"]) });
    const derived = c.machine("derived", {
      state: Lamp, command: c.enum(["go"]),
      initialFrom: { schema: Lamp, where: state => state.on.$eq(true), derive: { colour: _drawn => "green" } },
      update: state => ({ state }),
    });
    expect(v.checkMachine(v.specifyMachine(derived, { invariants: [c.invariant<c.Infer<typeof Lamp>>("green", state => state.colour.$eq("green"))] })).status).toBe("held");
    expect(() => c.machine("refused", {
      state: Lamp, command: c.enum(["go"]),
      // @ts-expect-error "blue" is no colour
      initialFrom: { schema: Lamp, derive: { colour: _drawn => "blue" } },
      update: state => ({ state }),
    })).not.toThrow();
  });

  it("takes the README's order flow as it is written, and a service typed by the schema", async () => {
    const Order = c.object({ status: c.enum(["new", "paid", "shipped"]), paid: c.boolean() });
    const Step = c.variants("type", { pay: c.object({}), ship: c.object({}) });
    const flow = c.machine("order", {
      state: Order, command: Step, initial: [{ status: "new", paid: false }],
      update: (state, command) => c.matchValue(Step, command, {
        pay: () => ({ state: { status: "paid", paid: true } }),
        ship: () => ({ effects: [c.effect("ship", { status: "shipped", paid: state.paid }, { failure: state })] }),
      }),
    });
    let state: c.Infer<typeof Order> = { status: "new", paid: false };
    const service = {
      reset: (start: c.Infer<typeof Order>) => { state = { ...start }; },
      run: async (step: c.Infer<typeof Step>) => { state = step.type === "pay" ? { status: "paid", paid: true } : { status: "shipped", paid: state.paid }; },
      read: () => state,
    };
    expect((await v.replayMachine(flow, service, { faults: false })).status).toBe("passed");
  });

  it("reads the commands an update emits as commands of the schema, with no `as const`", () => {
    const workflow = c.machine("two steps", {
      state: c.int().min(0).max(2),
      command: c.enum(["go", "finish"]),
      initial: [0],
      update: (state, command) => ({
        state: c.choose(state.$lt(2), state.$plus(1), state),
        commands: c.choose(command.$eq("go"), ["finish"], []),
      }),
    });
    expect(c.runMachine(workflow, 0, "go").state).toBe(2);
    expect(() => c.machine("refused command", {
      state: c.int().min(0).max(2),
      command: c.enum(["go", "finish"]),
      initial: [0],
      // @ts-expect-error "stop" is no command
      update: (state, command) => ({ state, commands: c.choose(command.$eq("go"), ["stop"], []) }),
    })).not.toThrow();
  });

  it("still refuses a start and an update the schema does not take", () => {
    expect(() => c.machine("refused start", {
      state: State,
      command: Command,
      // @ts-expect-error "other" is no status
      initial: [{ status: "other", n: 0 }],
      update: state => ({ state }),
    })).toThrow("Initial state 1");
    expect(() => c.machine("refused update", {
      state: State,
      command: Command,
      initial: [{ status: "unset", n: 0 }],
      // @ts-expect-error "other" is no status
      update: state => ({ state: { status: "other", n: state.n } }),
    })).not.toThrow();
    const wide: string = "value";
    expect(() => c.machine("refused text", {
      state: State,
      command: Command,
      initial: [{ status: "unset", n: 0 }],
      // @ts-expect-error a string is no status
      update: state => ({ state: { status: wide, n: state.n } }),
    })).not.toThrow();
  });
});

describe("choose and cond between records holding places of the input", () => {
  const Input = c.variants("limit", { given: c.object({ n: c.int().min(0).max(2), total: c.int().min(0).max(2) }) });
  const Shown = c.object({ shown: c.int(), truncated: c.boolean() });
  const listing = c.behavior("listing", { input: Input, result: Shown, effects: c.variants("type", { none: c.object({}) }) });

  it("is a model's result", () => {
    const implementation = c.implement(listing, {
      cases: {
        given: c.model("given", input => ({
          result: c.choose(input.total.$gt(input.n), { shown: input.n, truncated: true }, { shown: input.total, truncated: false }),
          effects: [],
        })),
      },
      controls: {},
    });
    expect(c.performSync(implementation, { limit: "given", n: 1, total: 2 }).result).toStrictEqual({ shown: 1, truncated: true });
    expect(c.performSync(implementation, { limit: "given", n: 2, total: 1 }).result).toStrictEqual({ shown: 1, truncated: false });
  });

  const echo = c.behavior("echo", {
    input: c.object({ flag: c.boolean(), kind: c.enum(["x", "y"]) }),
    result: c.object({ kind: c.enum(["x", "y"]), flag: c.boolean() }),
  });

  it("is a model written as an answer, through cond and through choose", () => {
    const viaCond = c.implement(echo, {
      model: input => c.cond([[input.kind.$eq("x"), { kind: "x", flag: input.flag }]], { kind: "y", flag: input.flag }),
    });
    const viaChoose = c.implement(echo, {
      model: input => c.choose(input.kind.$eq("x"), { kind: "x", flag: input.flag }, { kind: "y", flag: input.flag }),
    });
    const viaIs = c.implement(echo, {
      model: input => c.choose(c.is({ kind: "x" }), { kind: "x", flag: input.flag }, { kind: "y", flag: input.flag }),
    });
    for (const implementation of [viaCond, viaChoose, viaIs]) {
      expect(c.performSync(implementation, { flag: true, kind: "x" })).toStrictEqual({ kind: "x", flag: true });
      expect(c.performSync(implementation, { flag: false, kind: "y" })).toStrictEqual({ kind: "y", flag: false });
    }
  });

  it("is typed by the place it is written for, and by a type argument", () => {
    const written = c.model<{ n: number; total: number }, { shown: number; truncated: boolean }, never>("written", input => {
      const placed: Template<{ shown: number }> = c.choose(input.total.$gt(input.n), { shown: input.n }, { shown: input.total });
      const first: Template<{ shown: number }> = c.cond([[input.total.$gt(input.n), { shown: input.n }]], { shown: 2 });
      const named = c.choose<{ shown: number; truncated: boolean }>(input.total.$gt(input.n), { shown: input.n, truncated: true }, { shown: input.total, truncated: false });
      same<typeof named, Chosen<{ shown: number; truncated: boolean }>>(true);
      expect([placed, first]).toHaveLength(2);
      return { result: named };
    });
    expect(written.kind).toBe("model");
  });

  it("keeps the type its branches have where nothing expects one", () => {
    const n = selfTerm<{ n: number }>().n;
    const rule = n.$gt(1);
    const plain = c.choose(rule, { shown: 1, truncated: true }, { shown: 2, truncated: false });
    same<typeof plain, Chosen<{ shown: number; truncated: boolean }>>(true);
    const terms = c.choose(rule, n, 3);
    same<typeof terms, Chosen<number>>(true);
    const first = c.cond([[rule, 1]], 2);
    same<typeof first, Chosen<number>>(true);
    const settled = c.cond([[true, 1]], 2);
    same<typeof settled, Template<number>>(true);
    const bound = c.bind(c.int(), n, value => c.choose(value.$gt(1), value, 0));
    same<typeof bound, Expression<number>>(true);
    const pick = <T>(a: Template<T>, b: Template<T>): Expression<T> => c.choose(rule, a, b);
    const firstOf = <T>(a: Template<T>, b: Template<T>): Template<T> => c.cond([[rule, a]], b);
    expect([plain, terms, first, settled, bound, pick(1, 2), firstOf(1, 2)]).toHaveLength(7);
  });

  it("answers `any` for branches typed `any`, as it did, where nothing expects a type", () => {
    type IsAny<T> = 0 extends 1 & T ? true : false;
    type Chosen<T> = T extends Expression<infer Output> ? Output : never;
    const untyped: any = selfTerm<{ on: boolean; left: number; right: number }>();
    const side = c.choose(untyped.on, untyped.left, untyped.right);
    same<IsAny<Chosen<typeof side>>, true>(true);
    const first = c.cond([[untyped.on, untyped.left]], untyped.right);
    same<IsAny<typeof first>, true>(true);
    const placed: Template<{ n: number }> = { n: side };
    expect([first, placed]).toHaveLength(2);
  });

  it("still refuses a branch of another type", () => {
    expect(() => c.implement(echo, {
      // @ts-expect-error flag is a boolean, not the kind
      model: input => c.choose(input.kind.$eq("x"), { kind: "x", flag: input.kind }, { kind: "y", flag: input.flag }),
    })).not.toThrow();
    expect(() => c.implement(echo, {
      // @ts-expect-error "z" is no kind
      model: input => c.cond([[input.kind.$eq("x"), { kind: "z", flag: input.flag }]], { kind: "y", flag: input.flag }),
    })).not.toThrow();
  });
});

describe("choose and cond between whole updates of a machine", () => {
  const State = c.object({ n: c.int().min(0).max(3) });
  const Command = c.variants("type", { up: c.object({}), down: c.object({}) });

  it("takes a branch holding a term", () => {
    const counter = c.machine("counter", {
      state: State,
      command: Command,
      initial: [{ n: 0 }],
      update: (state, command) =>
        c.matchValue(Command, command, {
          up: () => c.choose(state.n.$lt(3), { state: { n: state.n.$plus(1) } }, { state }),
          down: () => c.cond([[state.n.$gt(0), { state: { n: state.n.$minus(1) } }]], { state }),
        }),
    });
    const report = v.checkMachine(v.specifyMachine(counter, {}));
    expect(report.status).toBe("held");
    expect(report.states).toBe(4);
  });

  const Done = c.object({ done: c.boolean(), tried: c.boolean() });
  type S = c.Infer<typeof Done>;
  const Go = c.variants("type", { go: c.object({}) });
  const start: S = { done: false, tried: false };
  const call = () => c.effect<S>("call", { done: true, tried: true }, { failure: { done: false, tried: true } });

  it("takes a state in one branch and effects in the other, through choose", () => {
    const machine = c.machine("choose", {
      state: Done,
      command: Go,
      initial: [start],
      update: state => c.choose(state.done.$eq(false), { effects: [call()] }, { state: { done: true, tried: true } }),
    });
    expect(c.runMachine(machine, start, { type: "go" }).state).toStrictEqual({ done: true, tried: true });
    expect(c.runMachine(machine, start, { type: "go" }, { fails: effect => effect.name === "call" }).state).toStrictEqual({ done: false, tried: true });
  });

  it("takes a state in one branch and effects in the other, through cond", () => {
    const machine = c.machine("cond", {
      state: Done,
      command: Go,
      initial: [start],
      update: state => c.cond([[state.done.$eq(false), { effects: [call()] }]], { state: { done: true, tried: true } }),
    });
    expect(c.runMachine(machine, start, { type: "go" }).state).toStrictEqual({ done: true, tried: true });
  });

  it("takes effects that read the state and name no type, a state that reads it, and a condition as a boolean field", () => {
    const machine = c.machine("unchanged or two writes", {
      state: c.object({ remote: c.boolean(), stored: c.boolean() }),
      command: c.enum(["deploy"]),
      initial: [{ remote: false, stored: false }],
      update: s => c.choose(
        s.stored.$eq(true),
        { state: { remote: s.remote.$eq(true), stored: s.stored } },
        { effects: [c.effect("write", { remote: true, stored: s.stored }), c.effect("save", { remote: true, stored: true })] },
      ),
    });
    expect(v.checkMachine(v.specifyMachine(machine)).status).toBe("held");
    expect(c.runMachine(machine, { remote: false, stored: false }, "deploy").state).toStrictEqual({ remote: true, stored: true });
  });

  it("takes a choose inside a choose", () => {
    const machine = c.machine("nested", {
      state: Done,
      command: Go,
      initial: [start],
      update: state => c.choose(state.done, { state }, c.choose(state.tried, { state: { done: state.tried, tried: state.tried } }, { effects: [call()] })),
    });
    expect(c.runMachine(machine, { done: false, tried: true }, { type: "go" }).state).toStrictEqual({ done: true, tried: true });
  });

  it("still refuses an update that writes another state", () => {
    expect(() => c.machine("refused", {
      state: Done,
      command: Go,
      initial: [start],
      // @ts-expect-error done is a boolean
      update: state => c.choose(state.done.$eq(false), { state: { done: "no", tried: true } }, { state }),
    })).not.toThrow();
  });
});

describe("bind as a machine's next state", () => {
  const State = c.object({ light: c.enum(["red", "green"]), on: c.boolean() });
  const Command = c.variants("type", { flip: c.object({}) });

  it("is typed by the state it is written for", () => {
    const machine = c.machine("bound", {
      state: State,
      command: Command,
      initial: [{ light: "red", on: true }],
      update: state => ({ state: c.bind(c.boolean(), state.on, flag => ({ light: state.light, on: flag })) }),
    });
    expect(c.runMachine(machine, { light: "green", on: false }, { type: "flip" }).state).toStrictEqual({ light: "green", on: false });
  });

  it("is typed by the update it is written for, around a choose", () => {
    const machine = c.machine("bound update", {
      state: State,
      command: Command,
      initial: [{ light: "red", on: true }],
      update: state => c.bind(c.boolean(), state.on, flag => c.choose(flag, { state: { light: "green", on: flag } }, { state })),
    });
    expect(c.runMachine(machine, { light: "red", on: true }, { type: "flip" }).state).toStrictEqual({ light: "green", on: true });
  });

  it("still refuses a body that writes another state", () => {
    expect(() => c.machine("refused", {
      state: State,
      command: Command,
      initial: [{ light: "red", on: true }],
      // @ts-expect-error light is no boolean
      update: state => ({ state: c.bind(c.boolean(), state.on, flag => ({ light: flag, on: flag })) }),
    })).not.toThrow();
  });
});
