import { Decimal } from "decimal.js";
import { spawnSync } from "node:child_process";
import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { childrenOf, inlineInputBindings, interpret, nodeOf, translationOf } from "../src/model.js";
import type { Chosen, Expression } from "../src/model.js";
import { describeRule, holds, selfTerm } from "../src/rule.js";
import type { Condition, Rule } from "../src/rule.js";

type Equal<A, B> = [A] extends [B] ? ([B] extends [A] ? true : false) : false;
const same = <A, B>(_: Equal<A, B>) => undefined;

const Id = c.enum(["none", "lower", "upper"] as const);
const State = c.object({ lock: Id, config: Id, deployed: c.boolean() });
const Command = c.variants("type", { deploy: c.object({}) });

describe("a value chosen with choose, compared", () => {
  it("is the choice between the comparisons of its branches, in a machine's update", () => {
    const machine = c.machine("id resolution", {
      state: State, command: Command, initial: [{ lock: "none", config: "none", deployed: false }],
      update: state => {
        const resolved = c.choose(state.lock.$ne("none"), state.lock, state.config);
        same<typeof resolved, Chosen<"none" | "lower" | "upper">>(true);
        return { state: { lock: state.lock, config: state.config, deployed: resolved.$ne("none") } };
      },
    });
    const run = (lock: c.Infer<typeof Id>, config: c.Infer<typeof Id>) => c.runMachine(machine, { lock, config, deployed: false }, { type: "deploy" }).state.deployed;
    expect([run("none", "none"), run("none", "upper"), run("lower", "none"), run("upper", "lower")]).toStrictEqual([false, true, true, true]);
    expect(v.checkMachine(v.specifyMachine(machine)).status).toBe("held");
  });

  it("answers a rule, which takes $and, $or and $not and is read as any other condition", () => {
    const term = selfTerm<c.Infer<typeof State>>();
    const resolved = c.choose(term.lock.$ne("none"), term.lock, term.config);
    const rule = resolved.$eq("upper");
    same<typeof rule, Rule & Condition>(true);
    expect(describeRule(rule)).toBe('or(and($.lock != "none", $.lock == "upper"), and(not($.lock != "none"), $.config == "upper"))');
    expect(holds(rule.$and(term.deployed), { lock: "none", config: "upper", deployed: true })).toBe(true);
    expect(holds(rule.$not(), { lock: "lower", config: "upper", deployed: true })).toBe(true);
  });

  it("settles a branch that is a value written there, so only the comparisons of places are left", () => {
    const term = selfTerm<{ slot: "a" | "b" | "c"; a: number }>();
    const status = c.cond([[term.slot.$eq("a"), term.a], [term.slot.$eq("b"), 7]], 0);
    expect(describeRule(status.$gt(5))).toBe('or(and($.slot == "a", $.a > 5), and(not($.slot == "a"), $.slot == "b"))');
    const scopes = [{ slot: "a", a: 6 }, { slot: "a", a: 5 }, { slot: "b", a: 0 }, { slot: "c", a: 9 }] as const;
    expect(scopes.map(scope => holds(status.$gt(5), scope))).toStrictEqual([true, false, true, false]);
    expect(scopes.map(scope => holds(status.$lte(5), scope))).toStrictEqual([false, true, false, true]);
  });

  it("keeps the comparison interface when a chosen condition settles", () => {
    const term = selfTerm<{ on: boolean }>();
    const settled = c.choose(term.on.$eq(true), false, false);
    const value = c.cond<number>([[settled, 1]], 2);
    same<typeof value, Chosen<number>>(true);
    const node = nodeOf(value);
    expect(node?.kind === "choose" ? node.condition : undefined).toStrictEqual({ kind: "or", rules: [] });
    const rule = value.$eq(2);
    expect([holds(rule, { on: false }), holds(rule, { on: true })]).toStrictEqual([true, true]);
  });

  it.each([true, false])("translates a settled %s choice in TLA+ and Lean", async settled => {
    const machine = c.machine("settled choice", {
      state: c.int().min(0).max(1), command: c.boolean(), initial: [1],
      update: (_state, command) => ({
        state: c.choose(c.choose(command.$eq(true), settled, settled), settled ? 1 : 0, settled ? 0 : 1),
      }),
    });
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<number>("one", state => state.$eq(1))] });
    expect(v.checkMachine(spec).status).toBe("held");
    expect(await v.checkMachineTla(spec)).toMatchObject({ status: "held" });
    const lean = process.env.CHISEL_LEAN ?? "lean";
    if (spawnSync(lean, ["--version"]).status === 0) {
      expect(await v.proveMachine(spec, { backend: "lean", lean, search: false })).toMatchObject({ status: "proved", backend: "lean" });
    }
  }, 60_000);

  it("is still a rule where every branch is a value written there", () => {
    const term = selfTerm<{ on: boolean }>();
    const never = c.choose(term.on, 1, 2).$gt(5);
    const always = c.choose(term.on, 1, 2).$lt(5);
    expect([holds(never, { on: true }), holds(always, { on: false })]).toStrictEqual([false, true]);
    expect(holds(always.$and(term.on), { on: true })).toBe(true);
  });

  it("is compared with a place, with another chosen value and with a decimal", () => {
    const term = selfTerm<{ on: boolean; left: number; right: number; price: Decimal }>();
    const side = c.choose(term.on, term.left, term.right);
    expect(describeRule(side.$lt(term.right))).toBe("or(and($.on == true, $.left < $.right), and(not($.on == true), $.right < $.right))");
    const other = c.choose(term.left.$gt(0), 1, term.right);
    const both = side.$eq(other);
    expect([{ on: true, left: 1, right: 5 }, { on: true, left: 2, right: 5 }, { on: false, left: 0, right: 5 }, { on: true, left: -1, right: 5 }].map(scope => holds(both, scope)))
      .toStrictEqual([true, false, true, false]);
    const price = c.choose(term.on, term.price, new Decimal("1.50"));
    expect(holds(price.$eq(new Decimal("1.5")), { on: false, left: 0, right: 0, price: new Decimal(9) })).toBe(true);
  });

  it("is what a place compared with it reads too", () => {
    const term = selfTerm<{ on: boolean; left: number; right: number }>();
    const side = c.choose(term.on, term.left, 3);
    const rule = term.right.$gte(side);
    expect(describeRule(rule)).toBe("or(and($.on == true, $.right >= $.left), and(not($.on == true), $.right >= 3))");
    expect(describeRule(term.left.$plus(1).$eq(side))).toBe("or(and($.on == true, $.left + 1 == $.left), and(not($.on == true), $.left + 1 == 3))");
  });

  it("is a condition a choose and a law take", () => {
    const Side = c.enum(["x", "y"] as const);
    const Sides = c.object({ left: Side, right: Side, useLeft: c.boolean(), hit: c.boolean() });
    const machine = c.machine("chosen", {
      state: Sides, command: c.variants("type", { go: c.object({}) }), initial: [{ left: "x", right: "y", useLeft: true, hit: false }],
      // typed loosely, as a helper taking "a term or a literal" is
      // eslint-disable-next-line @typescript-eslint/no-explicit-any
      update: (state: any) => {
        const side = c.choose(state.useLeft, state.left, state.right);
        return { state: { ...state, hit: c.choose(side.$eq("x"), true, false) } };
      },
    });
    expect(c.runMachine(machine, { left: "x", right: "y", useLeft: true, hit: false }, { type: "go" }).state.hit).toBe(true);
    expect(c.runMachine(machine, { left: "x", right: "y", useLeft: false, hit: false }, { type: "go" }).state.hit).toBe(false);
    const specification = v.specifyMachine(machine, {
      invariants: [c.invariant<c.Infer<typeof Sides>>("hit is the side chosen", state => state.hit.$eq(false).$or(c.choose(state.useLeft, state.left, state.right).$eq("x")))],
    });
    expect(v.checkMachine(specification).status).toBe("held");
  });

  it("is what cond answers too, typed by the fields it chooses among", () => {
    const Status = c.enum(["none", "RUNNING"] as const);
    const Slots = c.object({ a: Status, b: Status, k: Status, found: c.boolean() });
    const Get = c.variants("type", { get: c.object({ slot: c.enum(["a", "b", "k"] as const) }) });
    const machine = c.machine("typed slots", {
      state: Slots, command: Get, initial: [{ a: "none", b: "RUNNING", k: "none", found: false }],
      update: (state, command) => c.matchValue(Get, command, {
        get: input => {
          const status = c.cond([[input.slot.$eq("a"), state.a], [input.slot.$eq("b"), state.b]], state.k);
          same<typeof status, Chosen<"none" | "RUNNING">>(true);
          // @ts-expect-error a status the enum does not hold
          status.$eq("STOPPED");
          return { state: { ...state, found: status.$ne("none") } };
        },
      }),
    });
    const found = (slot: "a" | "b" | "k") => c.runMachine(machine, { a: "none", b: "RUNNING", k: "none", found: false }, { type: "get", slot }).state.found;
    expect([found("a"), found("b"), found("k")]).toStrictEqual([false, true, false]);
  });

  it("is compared inside a matchValue handler of an update typed loosely, with the runtime entry alone", async () => {
    const runtime = await import("../src/runtime.js");
    const Status = runtime.enum(["none", "RUNNING"] as const);
    const Slots = runtime.object({ a: Status, b: Status, k: Status, found: runtime.boolean() });
    const Get = runtime.variants("type", { get: runtime.object({ slot: runtime.enum(["a", "b", "k"] as const) }) });
    const machine = runtime.machine("slots", {
      state: Slots, command: Get, initial: [{ a: "none", b: "RUNNING", k: "none", found: false }],
      // eslint-disable-next-line @typescript-eslint/no-explicit-any
      update: (state: any, command: any) => runtime.matchValue<any, any>(Get, command, {
        // eslint-disable-next-line @typescript-eslint/no-explicit-any
        get: (input: any) => ({ state: { ...state, found: runtime.cond([[input.slot.$eq("a"), state.a], [input.slot.$eq("b"), state.b]], state.k).$ne("none") } }),
      } as never) as never,
    });
    const found = (slot: "a" | "b" | "k") => runtime.runMachine(machine, { a: "none", b: "RUNNING", k: "none", found: false }, { type: "get", slot }).state.found;
    expect([found("a"), found("b"), found("k")]).toStrictEqual([false, true, false]);
  });

  it("compares a cond with 64 branches", () => {
    const term = selfTerm<{ n: number; value: number }>();
    const cases = Array.from({ length: 63 }, (_, index) => [term.n.$eq(index + 1), term.value] as const);
    const rule = c.cond<number>([[term.n.$eq(0), term.value], ...cases], 0).$eq(2);
    expect(holds(rule, { n: 63, value: 2 })).toBe(true);
    expect(holds(rule, { n: 64, value: 2 })).toBe(false);
  });

  it("refuses a detached comparison", () => {
    const term = selfTerm<{ n: number }>();
    const { $eq } = c.choose(term.n.$eq(0), 1, 0);
    expect(() => $eq(1)).toThrow("Call $eq on the expression it compares");
  });

  it("refuses expression operands for term operations without comparison support", () => {
    const term = selfTerm<{ on: boolean; n: number; label: string; values: readonly number[] }>();
    const number = c.choose(term.on, 1, 0) as never;
    const label = c.choose(term.on, "on", "off") as never;
    expect(() => term.n.$plus(number)).toThrow("$plus takes a place or a written value");
    expect(() => term.n.$minus(number)).toThrow("$minus takes a place or a written value");
    expect(() => term.values.$includes(number)).toThrow("$includes takes a place or a written value");
    expect(() => term.label.$startsWith(label)).toThrow("$startsWith takes a place or a written value");
    expect(() => term.values.$at(number)).toThrow("$at takes a place or a written value");
  });

  it("refuses a nesting that would hold more comparisons than a condition may", () => {
    const term = selfTerm<{ n: number }>();
    let chosen: Chosen<number> = c.choose(term.n.$eq(0), term.n, 0);
    for (let index = 1; index < 200; index++) chosen = c.choose(term.n.$eq(index), chosen, index);
    expect(() => chosen.$eq(1)).toThrow(/^A chosen value is compared branch by branch, which here would hold \d+ comparisons \(at most 256\): bind it/);
  });
});

describe("a condition whose premise stands in both of its halves, under a bind", () => {
  const Input = c.variants("kind", { go: c.object({ n: c.int().min(0).max(3), a: c.int().min(0).max(3), b: c.int().min(0).max(3) }) });
  const Result = c.variants("level", { low: c.object({}), high: c.object({}) });
  type Given = c.Infer<typeof Input>;
  type Level = c.Infer<typeof Result>;
  const low: Level = { level: "low" }, high: Level = { level: "high" };

  // Every input is an answered row, so each way and each border point some input takes has a row.
  async function measured(name: string, build: (input: c.TermOf<Given>) => c.Template<Level>, answer: (given: Given) => Level) {
    const definition = c.behavior(name, { input: Input, result: Result, effects: c.variants("kind", {}) });
    const implementation = c.implement(definition, { cases: { go: c.model(name, input => ({ result: build(input as never), effects: [] })) }, controls: {} });
    const rows = Object.fromEntries(c.inputsOf(definition).map((given, index) => [`row ${index}`, { given, expect: { result: answer(given), effects: [] } }]));
    const report = await c.check(c.spec(name, { examples: c.examples(definition, rows as never), implementation }));
    const rules = report.measures.rules;
    return { verdict: report.verdict, failures: report.failures.length, ways: "rules" in rules ? rules.rules.map(way => way.status) : [],
      points: report.borders.flatMap(border => border.points.map(point => point.status)) };
  }

  it("is measured as the same model is without the bind, where a chosen value is compared", async () => {
    const answer = (given: Given) => ((given.n > 1 ? given.a : given.b) < 2 ? low : high);
    const plain = await measured("chosen", input => c.choose(c.choose(input.n.$gt(1), input.a, input.b).$lt(2), low, high), answer);
    const bound = await measured("chosen under a bind", input => c.bind(c.int(), input.a, a => c.choose(c.choose(input.n.$gt(1), a, input.b).$lt(2), low, high)), answer);
    expect(plain).toMatchObject({ verdict: "satisfied", failures: 0 });
    expect(plain.ways.filter(status => status === "met")).toHaveLength(4);
    expect(bound).toStrictEqual(plain);
  });

  it("is measured as the same model is without the bind, where a choose is between conditions", async () => {
    const answer = (given: Given) => ((given.n > 1 ? given.a < 2 : given.b < 2) ? low : high);
    const plain = await measured("between", input => c.choose(c.choose(input.n.$gt(1), input.a.$lt(2), input.b.$lt(2)), low, high), answer);
    const bound = await measured("between under a bind", input => c.bind(c.int(), input.a, a => c.choose(c.choose(input.n.$gt(1), a.$lt(2), input.b.$lt(2)), low, high)), answer);
    expect(plain).toMatchObject({ verdict: "satisfied", failures: 0 });
    expect(plain.ways.filter(status => status === "met")).toHaveLength(4);
    expect(bound).toStrictEqual(plain);
  });

  it("is rewritten to one rule wherever it stands, beside a part the field cannot stand in for", () => {
    const input = selfTerm<{ name: string; n: number }>();
    const written = c.bind(c.string(), input.name, name => {
      const premise = name.$eq("x");
      const lengthPlusOne = (name.$length() as unknown as c.TermOf<number>).$plus(1).$gt(2);
      return c.choose(premise, c.choose(premise.$and(lengthPlusOne), 1, 2), c.choose(input.n.$gt(1).$or(premise.$not()), 3, 4));
    });
    const rewritten = inlineInputBindings(written, () => undefined);
    const { rules } = translationOf(written, rewritten);
    const conditions: string[] = [], astray: string[] = [];
    const pair = (a: Rule, b: Rule): void => {
      if ((rules.get(a) ?? a) !== b) astray.push(describeRule(a));
      if ((a.kind === "and" || a.kind === "or") && (b.kind === "and" || b.kind === "or")) a.rules.forEach((part, index) => pair(part, b.rules[index]!));
      if (a.kind === "not" && b.kind === "not") pair(a.rule, b.rule);
    };
    const walk = (a: unknown, b: unknown): void => {
      const [left, right] = [nodeOf(a), nodeOf(b)];
      if (left?.kind === "choose" && right?.kind === "choose") {
        conditions.push(describeRule(right.condition));
        pair(left.condition, right.condition);
      }
      childrenOf(a).forEach((child, index) => walk(child, childrenOf(b)[index]));
    };
    walk(written, rewritten);
    expect(conditions[0]).toBe('$.name == "x"');
    expect(conditions[1]).toMatch(/^and\(\$\.name == "x", length\(.+\) \+ 1 > 2\)$/);
    expect(conditions[1]).not.toContain("length($.name)");
    expect(conditions[2]).toBe('or($.n > 1, not($.name == "x"))');
    expect(astray).toStrictEqual([]);
  });
});

describe("a value a model computes, compared", () => {
  const term = selfTerm<{ a: number; b: number; name: string }>();

  it("is refused where it is written, naming what computes it and bind", () => {
    const sum = c.arithmetic("add", term.a, term.b);
    // @ts-expect-error a computed value is no place: only what choose and cond answer is compared as it stands
    const compare = () => sum.$eq(3);
    expect(compare).toThrow("What add answers is a value the model computes, not a place, so it is not compared as it stands: bind it and compare what is bound, c.bind(schema, value, bound => … bound.$eq(…) …)");
    expect(() => (c.concat(term.name, "!") as unknown as Chosen<string>).$ne("x!")).toThrow(/^What concat answers is a value the model computes/);
    expect(() => (c.bind(c.int(), term.a, a => a) as unknown as Chosen<number>).$lt(1)).toThrow(/^What bind answers is a value the model computes/);
  });

  it("is refused as a branch of a chosen value and as what a place is compared with", () => {
    const chosen = c.choose(term.a.$gt(0), c.arithmetic("add", term.a, 1), term.b);
    expect(() => chosen.$eq(3)).toThrow(/^What add answers is a value the model computes/);
    // @ts-expect-error a place is compared with a value, a place or a chosen value
    expect(() => term.b.$eq(c.arithmetic("add", term.a, 1))).toThrow(/^What add answers is a value the model computes/);
    const refused = "A chosen value is compared where each of its branches is a place or a value written there, not a condition, an object or a list holding places";
    expect(() => c.choose(term.a.$gt(0), { n: term.a }, { n: 1 }).$eq({ n: 1 })).toThrow(refused);
    expect(() => (term.b as unknown as { $eq(value: unknown): Rule }).$eq(c.choose(term.a.$gt(0), { n: term.a }, { n: 1 }))).toThrow(refused);
    // @ts-expect-error a choice between conditions is read as a condition where one is taken (c.and, c.or, choose), never compared
    expect(() => c.choose(term.a.$gt(0), term.a.$gt(1), term.b.$gt(1)).$eq(true)).toThrow(refused);
  });

  it("compares a branch that is an object or a list written there by what it holds", () => {
    const pair = c.choose(term.a.$gt(0), { n: 1 }, { n: 2 });
    expect([holds(pair.$eq({ n: 1 }), { a: 1 }), holds(pair.$eq({ n: 1 }), { a: 0 }), holds(pair.$ne({ n: 2 }), { a: 0 })]).toStrictEqual([true, false, false]);
  });

  it("works once bound, as the message says", () => {
    const bound = c.bind(c.int(), c.arithmetic("add", term.a, term.b), sum => c.choose(sum.$eq(3), "three", "other"));
    expect(interpret(bound, { a: 1, b: 2, name: "" })).toBe("three");
  });
});

describe("the types of a chosen value", () => {
  const term = selfTerm<{ on: boolean; n: number; name: "a" | "b"; flag: boolean }>();

  it("take a value of the type chosen, a place of it and another chosen value of it", () => {
    const name = c.choose<"a" | "b">(term.on, term.name, "b");
    name.$eq("a");
    name.$ne(term.name);
    name.$eq(c.choose(term.flag, "a", term.name));
    // @ts-expect-error a value the enum does not hold
    name.$eq("c");
    const n = c.cond([[term.on.$eq(true), term.n]], 0);
    n.$lt(3);
    n.$gte(term.n);
    // @ts-expect-error a number is not ordered against a string
    n.$lt("3");
  });

  it("order what a place of the type orders, and only that", () => {
    const flag = c.choose(term.on, term.flag, false);
    flag.$eq(true);
    const ordered = () => {
      // @ts-expect-error a boolean is equal or not, never less
      flag.$lt(true);
    };
    expect(ordered).toBeTypeOf("function");
  });

  it("stay assignable to a template and an expression of the type", () => {
    const chosen = c.choose(term.on, term.n, 1);
    const expression: Expression<number> = chosen;
    const template: c.Template<number> = chosen;
    expect([expression, template]).toHaveLength(2);
  });
});
