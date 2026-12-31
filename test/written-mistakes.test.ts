import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as lean from "../src/lean/index.js";
import * as v from "../src/verification.js";
import { describeRule, holds } from "../src/rule.js";

// Each of these was a mistake that type-checks or that a test run does not type-check, and that came back as a wrong answer or as an error about something else.

describe("a boolean field given as it stands to $and, $or, $all and $any", () => {
  const State = c.object({ exists: c.boolean(), owned: c.boolean(), deleted: c.boolean(), steps: c.array(c.object({ done: c.boolean() })) });
  type S = c.Infer<typeof State>;
  const start: S = { exists: true, owned: true, deleted: false, steps: [{ done: true }, { done: false }] };
  const deleted = (condition: (state: c.TermOf<S>) => c.Rule, from: S = start) => c.runMachine(c.machine("delete", {
    state: State, command: c.enum(["go"] as const), initial: [start],
    update: state => ({ state: { ...state, deleted: c.choose(condition(state), true, false) } }),
  }), from, "go").state.deleted;

  it("is the condition that it is true, as c.and and c.or read it", () => {
    expect(deleted(state => state.exists.$eq(true).$and(state.owned))).toBe(true);
    expect(deleted(state => state.exists.$eq(true).$and(state.owned), { ...start, owned: false })).toBe(false);
    expect(deleted(state => state.exists.$eq(false).$or(state.owned))).toBe(true);
    expect(deleted(state => state.exists.$eq(false).$or(state.owned), { ...start, owned: false })).toBe(false);
    expect(deleted(state => state.exists.$eq(true).$and(state.owned))).toBe(deleted(state => c.and(state.exists, state.owned)));
  });

  it("is the condition each element is held to", () => {
    expect(deleted(state => state.steps.$all(step => step.done))).toBe(false);
    expect(deleted(state => state.steps.$any(step => step.done))).toBe(true);
    expect(deleted(state => state.steps.$all(step => step.done), { ...start, steps: [{ done: true }] })).toBe(true);
    expect(deleted(state => state.steps.$any(step => step.done), { ...start, steps: [{ done: false }] })).toBe(false);
  });

  it("writes the comparison it is read as", () => {
    const rule = c.object({ a: c.boolean(), b: c.boolean() }).refine(self => self.a.$eq(true).$and(self.b)).invariants[0]!;
    expect(describeRule(rule)).toBe(describeRule(c.object({ a: c.boolean(), b: c.boolean() }).refine(self => self.a.$eq(true).$and(self.b.$eq(true))).invariants[0]!));
  });

  it("holds an invariant and a guard that were silently false", async () => {
    const machine = c.machine("kept", { state: State, command: c.enum(["go"] as const), initial: [start], update: state => ({ state: { ...state } }) });
    const report = v.checkMachine(v.specifyMachine(machine, { invariants: [v.invariant<S>("owned while it exists", state => state.exists.$eq(true).$and(state.owned))] }));
    expect(report.status).toBe("held");

    const decide = c.behavior("decide", {
      input: c.variants("kind", { file: c.object({ n: c.int(), ok: c.boolean() }) }),
      result: c.variants("verdict", { yes: c.object({}), no: c.object({}) }),
      effects: c.variants("type", {}),
    });
    const implementation = c.implement(decide, {
      cases: { file: c.action("file", {
        guards: file => [file.n.$eq(1).$and(file.ok).$else(() => ({ result: { verdict: "no" as const }, effects: [] }))],
        run: () => ({ result: { verdict: "yes" as const }, effects: [] }),
      }) },
      controls: {},
    });
    expect((await c.perform(implementation, { kind: "file", n: 1, ok: true })).result.verdict).toBe("yes");
    expect((await c.perform(implementation, { kind: "file", n: 1, ok: false })).result.verdict).toBe("no");
  });

  it("type-checks where a condition is taken, and a field of another type does not", () => {
    const written = (state: c.TermOf<S>) => [
      state.exists.$eq(true).$and(state.owned),
      state.exists.$eq(true).$or(state.owned),
      state.steps.$all(step => step.done),
      // @ts-expect-error a list is no condition
      state.exists.$eq(true).$and(state.steps),
      // @ts-expect-error a boolean is not taken by the method: c.and folds it
      state.exists.$eq(true).$or(true),
    ];
    expect(written).toBeTypeOf("function");
  });
});

describe("a value that is no condition, written where one is taken", () => {
  const Flags = c.object({ a: c.boolean(), n: c.int() });

  it.each([
    ["a boolean", true, "$and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not true: c.and, c.or and c.not also take a boolean and a choose between conditions"],
    ["nothing", undefined, "$and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not undefined"],
    ["a number", 3, "$and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not 3"],
  ])("is refused by $and where it is written: %s", (_name, value, message) => {
    expect(() => Flags.refine(self => self.a.$eq(true).$and(value as never))).toThrow(message);
  });

  it("is refused by $or, $all, $any, refine, choose and an ensures clause alike", () => {
    expect(() => Flags.refine(self => self.a.$eq(true).$or(c.choose(self.a, self.n.$eq(1), false) as never))).toThrow("$or takes a condition");
    expect(() => c.array(Flags).refine(self => self.$all(() => true as never))).toThrow("$all takes a condition");
    expect(() => c.array(Flags).refine(self => self.$any(() => "yes" as never))).toThrow('$any takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not "yes"');
    expect(() => Flags.refine(() => true as never)).toThrow("refine takes a condition");
    expect(() => c.choose(3 as never, 1, 2)).toThrow("choose takes a condition");
    expect(() => Flags.refine(self => c.and(self.a, 5 as never))).toThrow("and takes a condition, such as $.paid.$eq(true), or a boolean field as it stands, not 5");
    expect(() => Flags.refine(self => c.or(self.a, { state: "paid" } as never))).toThrow("or takes a condition");
    expect(() => Flags.refine(self => c.implies(self.a, undefined as never))).toThrow("or takes a condition");
    expect(() => c.behavior("answered", {
      input: c.variants("kind", { given: Flags }), result: c.variants("verdict", { yes: Flags }), effects: c.variants("type", {}),
      ensures: clause => [clause.always("answers", () => 1 as never)],
    })).toThrow("Ensures answers takes a condition");
  });

  it("reads a boolean field that refine or an ensures clause answers as the condition that it is true", () => {
    const Checked = Flags.refine(self => self.a as never);
    expect(Checked.parse({ a: true, n: 0 }).success).toBe(true);
    expect(Checked.parse({ a: false, n: 0 })).toMatchObject({ success: false, issues: [{ message: "Invariant violated: $.a == true" }] });
    const shape = { input: Flags, result: Flags };
    expect(() => c.behavior("answered", { ...shape,
      ensures: clause => [clause.always("both", (input, value) => input.a.$eq(true).$and(value.a))],
    })).not.toThrow();
    expect(() => c.behavior("answered", { ...shape,
      ensures: clause => [clause.always("only answer", (_input, value) => value.a as never)],
    })).toThrow("must relate the input to the answer");
    expect(() => Flags.refine(() => ({ kind: "and" } as never))).toThrow("refine takes a condition");
    expect(() => Flags.refine(() => ({ kind: "not", rule: { kind: "compare" } } as never))).toThrow("refine takes a condition");
  });

  it("is refused when it is held, should it be put into a rule by hand", () => {
    const place = (Flags.refine(self => self.a.$eq(true)).invariants[0] as { left: c.Rule }).left;
    expect(() => holds({ kind: "and", rules: [place] }, { a: true, n: 0 })).toThrow("$.a is a place, not a condition: write .$eq(true) on it");
    expect(() => holds({ kind: "not", rule: { state: "paid" } as never }, {})).toThrow("A value that is no condition stands where one is held");
  });

  it("is refused by the function-based runtime when the rule is first held", () => {
    type Held = { ok: boolean; n: number; xs: { done: boolean }[] };
    const Leaned = (rule: unknown) => lean.pipe(lean.object({ ok: lean.boolean(), n: lean.int(), xs: lean.array(lean.object({ done: lean.boolean() })) }), rule as lean.Rule);
    const self = lean.self as unknown as lean.Terms<Held>;
    const ok = self.ok as unknown as lean.Rule;
    const value: Held = { ok: true, n: 1, xs: [{ done: true }] };
    const place = "$.ok is a place, not a condition: write eq(place, true)";
    expect(() => Leaned(lean.and(lean.eq(self.n, 1), ok)).parse(value)).toThrow(place);
    expect(() => Leaned(lean.or(lean.eq(self.n, 2), ok)).parse(value)).toThrow(place);
    expect(() => Leaned(lean.not(ok)).parse(value)).toThrow(place);
    expect(() => Leaned(lean.implies(ok, lean.eq(self.n, 1))).parse(value)).toThrow(place);
    expect(() => Leaned(lean.check(() => ok)).parse(value)).toThrow(place);
    expect(() => Leaned(lean.all(self.xs, step => step.done as unknown as lean.Rule)).parse(value)).toThrow("is a place, not a condition");
    expect(Leaned(lean.and(lean.eq(self.n, 1), lean.eq(self.ok, true))).parse(value).success).toBe(true);
    const decide = lean.behavior("leaned", { input: lean.variants("k", { r: lean.object({ ok: lean.boolean() }) }), result: lean.variants("o", { yes: lean.object({}), no: lean.object({}) }), effects: lean.variants("t", {}) });
    expect(() => lean.implement(decide, { cases: { r: lean.model("chosen", input => ({ result: lean.choose(input.ok as unknown as lean.Rule, { o: "yes" as const }, { o: "no" as const }), effects: [] })) } })).toThrow(place);
  });
});

describe("a state field named kind", () => {
  it.each([
    [["unset", "value"]],
    [["and", "or"]],
    [["toString", "constructor"]],
  ] as const)("takes a term or a choose as its next value: %j", kinds => {
    const State = c.object({ kind: c.enum(kinds) });
    const Command = c.variants("type", { keep: c.object({}), flip: c.object({}) });
    const machine = c.machine("kind", {
      state: State, command: Command, initial: [{ kind: kinds[0] }],
      update: (state, command) => c.matchValue(Command, command, {
        keep: () => ({ state: { kind: state.kind } }),
        flip: () => ({ state: { kind: c.choose(state.kind.$eq(kinds[0]), kinds[1], kinds[0]) } }),
      }),
    });
    expect(c.runMachine(machine, { kind: kinds[0] }, { type: "keep" }).state).toStrictEqual({ kind: kinds[0] });
    expect(c.runMachine(machine, { kind: kinds[0] }, { type: "flip" }).state).toStrictEqual({ kind: kinds[1] });
    expect(v.checkMachine(v.specifyMachine(machine, {}))).toMatchObject({ status: "held", states: 2 });
  });

  it("takes a constant that names what a rule's kind would hold", () => {
    const State = c.object({ kind: c.enum(["toString", "compare"] as const), n: c.int() });
    const machine = c.machine("constant", {
      state: State, command: c.enum(["go"] as const), initial: [{ kind: "compare", n: 0 }],
      update: state => ({ state: { kind: "toString" as const, n: state.n } }),
    });
    expect(c.runMachine(machine, { kind: "compare", n: 0 }, "go").state).toStrictEqual({ kind: "toString", n: 0 });
  });
});

describe("a spread of an object the state holds", () => {
  const One = c.object({ cfg: c.boolean(), remote: c.boolean() });
  const State = c.object({
    a: One, b: One, n: c.int().min(0).max(1), byName: c.record(c.int()), maybe: One.optional(), list: c.array(One),
    sum: c.variants("t", { x: c.object({ q: c.int() }), y: c.object({}) }), deep: c.object({ inner: One }),
  });
  type S = c.Infer<typeof State>;
  const start: S = { a: { cfg: true, remote: false }, b: { cfg: false, remote: false }, n: 1, byName: { k: 1 }, list: [], sum: { t: "y" }, deep: { inner: { cfg: true, remote: true } } };
  const Go = c.enum(["go"] as const);
  const built = (update: (state: c.TermOf<S>) => unknown) => c.machine("nested", { state: State, command: Go, initial: [start], update: update as never });

  it("brings the fields the object declares, as a spread of the state does", () => {
    expect(c.runMachine(built(state => ({ state: { ...state, a: { ...state.a, remote: state.a.cfg } } })), start, "go").state.a).toStrictEqual({ cfg: true, remote: true });
    expect(c.runMachine(built(state => ({ state: { ...state, b: { ...state.a } } })), start, "go").state.b).toStrictEqual({ cfg: true, remote: false });
    expect(c.runMachine(built(state => ({ state: { ...state, deep: { inner: { ...state.deep.inner, cfg: false } } } })), start, "go").state.deep).toStrictEqual({ inner: { cfg: false, remote: true } });
    expect(c.runMachine(built(state => ({ effects: [c.effect<S>("write", { ...state, a: { ...state.a, remote: true } })] })), start, "go").state.a).toStrictEqual({ cfg: true, remote: true });
  });

  it("is checked, drawn and translated as the update that writes the fields out", () => {
    const Names = ["A", "B"] as const;
    const Declared = c.object({ declared: c.fields(Names, c.boolean()), fresh: c.boolean() });
    type D = c.Infer<typeof Declared>;
    const Command = c.variants("type", { toggle_A: c.object({}), deploy: c.object({}) });
    const machine = (declared: (state: c.TermOf<D>) => { A: c.Expression<boolean>; B: c.TermOf<boolean> }) => c.machine("declared", {
      state: Declared, command: Command, initial: [{ declared: { A: false, B: false }, fresh: true }],
      update: (state, command) => c.matchValue(Command, command, {
        toggle_A: () => ({ state: { ...state, fresh: false, declared: declared(state) } }),
        deploy: () => ({ state: { ...state, fresh: true } }),
      }),
    });
    const flipped = (state: c.TermOf<D>) => c.choose(state.declared.A.$eq(true), false, true);
    const spread = v.specifyMachine(machine(state => ({ ...state.declared, A: flipped(state) })), {});
    const listed = v.specifyMachine(machine(state => ({ A: flipped(state), B: state.declared.B })), {});
    expect(v.checkMachine(spread)).toMatchObject({ status: "held", states: 4 });
    expect(v.checkMachine(spread)).toStrictEqual(v.checkMachine(listed));
    expect(v.diagramMachine(spread)).toStrictEqual(v.diagramMachine(listed));
    expect(v.toTla(spread)).toStrictEqual(v.toTla(listed));
  });

  it.each([
    ["a record", (state: c.TermOf<S>) => ({ ...state.byName, z: 1 }), "Machine nested spreads state.byName, but it is a record, whose keys are not fixed: a spread brings only the fields an object declares, so write out what it should hold"],
    ["a sum", (state: c.TermOf<S>) => ({ ...state.sum }), "Machine nested spreads state.sum, but it is a sum, whose fields depend on the case"],
    ["a value that may be left out", (state: c.TermOf<S>) => ({ ...state.maybe }), "Machine nested spreads state.maybe, but it is a value that may be left out"],
    ["a list", (state: c.TermOf<S>) => ({ ...state.list }), "Machine nested spreads state.list, but it is a list"],
    ["a number", (state: c.TermOf<S>) => ({ ...state.n }), "Machine nested spreads state.n, but it is not an object"],
    ["a field of a sum's case", (state: c.TermOf<S>) => ({ ...(state.sum as unknown as { q: object }).q }), "Machine nested spreads state.sum.q, but state.sum is a sum, whose fields depend on the case"],
    ["a field nothing declares", (state: c.TermOf<S>) => ({ ...(state as unknown as { nope: object }).nope }), "Machine nested spreads state.nope, but state declares no field nope"],
  ])("is refused where it is written for %s", (_name, spread, message) => {
    expect(() => built(state => ({ state: { ...state, a: spread(state) } }))).toThrow(message);
    expect(() => built(state => ({ state: { ...state, a: spread(state) } }))).toThrow(c.SpecificationError);
  });

  it("refuses an object with a field named like a term operator, as the state itself", () => {
    const Odd = c.object({ inner: c.object({ $length: c.int(), n: c.int() }) });
    expect(() => c.machine("odd", {
      state: Odd, command: Go, initial: [{ inner: { $length: 1, n: 1 } }],
      // @ts-expect-error a spread brings no field that a term reads as an operator
      update: state => ({ state: { inner: { ...state.inner, n: 2 } } }),
    })).toThrow("Machine odd spreads state.inner, which has a field named $length");
  });

  it("spreads a command that is an object, and refuses one that is a sum", () => {
    const copied = c.machine("copied", {
      state: c.object({ last: One }), command: One, initial: [{ last: { cfg: false, remote: false } }],
      update: (_state, command) => ({ state: { last: { ...command } } }),
    });
    expect(c.runMachine(copied, { last: { cfg: false, remote: false } }, { cfg: true, remote: true }).state).toStrictEqual({ last: { cfg: true, remote: true } });
    const Sum = c.variants("type", { set: One });
    expect(() => c.machine("sum", {
      state: c.object({ last: One }), command: Sum, initial: [{ last: { cfg: false, remote: false } }],
      update: (_state, command) => ({ state: { last: { ...command } } }) as never,
    })).toThrow("Machine sum spreads its command, which is a sum or not an object");
  });

  it("names no field of a term once the machine is written, so printing or comparing one does not throw", () => {
    const machine = built(state => ({ state: { ...state, n: 1 } }));
    const kept = (machine.update as { state: Record<string, object> }).state;
    expect(Object.keys(kept.a!)).toStrictEqual(["cfg", "remote"]);
    expect(Object.keys(kept.byName!)).toStrictEqual([]);
    expect(() => JSON.stringify(machine.update)).not.toThrow();
  });
});

describe("a value of another kind handed to an entry point", () => {
  const decide = c.behavior("disposition", {
    input: c.variants("kind", { file: c.object({ junk: c.boolean() }) }),
    result: c.variants("disposition", { ignored: c.object({}), uploaded: c.object({}) }),
    effects: c.variants("type", { none: c.object({}) }),
  });
  const intended = c.implement(decide, {
    cases: { file: c.model("file", file => ({ result: c.choose(file.junk.$eq(true), { disposition: "ignored" as const }, { disposition: "uploaded" as const }), effects: [] })) },
    controls: {},
  });
  const examples = c.examples(decide, {});
  const specification = c.spec("disposition", { examples, implementation: intended });

  it("verify says it takes an implementation, not the specification check takes", () => {
    expect(c.verify(intended).status).toBe("verified");
    const message = "verify takes an implementation (what implement returns; of a specification, its implementation), not a specification";
    expect(() => c.verify(specification as never)).toThrow(message);
    expect(() => c.verify(specification as never)).toThrow(c.SpecificationError);
    expect(() => c.verify(decide as never)).toThrow("not a behavior");
    expect(() => c.verify(examples as never)).toThrow("not an example set");
    expect(() => c.verify(undefined as never)).toThrow("not undefined");
  });

  it("check, generate, test, evaluate and perform say what they take", async () => {
    await expect(c.check(intended as never)).rejects.toThrow("check takes a specification (what spec returns), not an implementation");
    await expect(c.check(decide as never)).rejects.toThrow("check takes a specification (what spec returns), not a behavior");
    expect(() => c.generate(intended as never)).toThrow("generate takes a behavior or an example set (what behavior or examples returns), and the implementation after it, not an implementation");
    expect(() => c.generate(decide, specification as never)).toThrow("generate takes an implementation (what implement returns) as its second argument, not a specification");
    await expect(c.test(intended as never, () => ({}) as never)).rejects.toThrow("test takes an example set (what examples returns), not an implementation");
    await expect(c.evaluate(specification as never, "row", () => ({}) as never)).rejects.toThrow("evaluate takes an example set (what examples returns), not a specification");
    await expect(c.perform(specification as never, { kind: "file", junk: true } as never)).rejects.toThrow("perform takes an implementation (what implement returns), not a specification");
    expect(() => c.performSync(decide as never, { kind: "file", junk: true } as never)).toThrow("perform takes an implementation (what implement returns), not a behavior");
    expect((await c.check(specification)).verdict).toBeTypeOf("string");
  });
});

it("validates a shared rule graph once per object while still rejecting cycles", () => {
  const flag = v.selfTerm<boolean>().$eq(true);
  let shared: c.Rule = flag;
  for (let depth = 0; depth < 30; depth++) shared = { kind: "and", rules: [shared, shared] };
  expect(() => c.and(shared)).not.toThrow();
  const cyclic: { kind: "not"; rule?: c.Rule } = { kind: "not" };
  cyclic.rule = cyclic as c.Rule;
  expect(() => c.and(cyclic as c.Rule)).toThrow("and takes a condition");
});

describe("a spread of a value a builder is handed", () => {
  const Line = c.object({ item: c.string(), count: c.int() });
  const Doc = c.variants("is", { none: c.object({}), some: c.object({ line: Line, lines: c.array(Line), sum: c.variants("t", { x: c.object({}) }) }) });
  const State = c.object({ doc: Doc, at: c.int().min(0).max(1), line: Line });
  type S = c.Infer<typeof State>;
  const line = { item: "a", count: 1 };
  const start: S = { doc: { is: "some", line, lines: [line, { item: "b", count: 2 }], sum: { t: "x" } }, at: 1, line };
  const run = (update: (state: c.TermOf<S>) => unknown, from = start) =>
    c.runMachine(c.machine("handed", { state: State, command: c.enum(["go"] as const), initial: [from], update: update as never }), from, "go").state;

  it("brings the fields of a matched case, its discriminant with them", () => {
    const update = (state: c.TermOf<S>) => c.matchValue<typeof Doc, unknown>(Doc, state.doc, {
      none: none => ({ state: { ...state, at: 0, doc: { ...none } } }),
      some: some => ({ state: { ...state, doc: { ...some, line: { ...some.line, count: 5 } } } }),
    });
    expect(run(update)).toStrictEqual({ ...start, doc: { ...start.doc, line: { item: "a", count: 5 } } });
    expect(run(update, { ...start, doc: { is: "none" } })).toStrictEqual({ ...start, at: 0, doc: { is: "none" } });
  });

  it("brings the fields of a bound value, an element, an accumulator and an element picked by an index", () => {
    expect(run(state => ({ state: { ...state, line: c.bind(Line, state.line, bound => ({ ...bound, count: 7 })) } })).line).toStrictEqual({ item: "a", count: 7 });
    const some = (then: (doc: any) => unknown) => (state: c.TermOf<S>) => c.matchValue<typeof Doc, unknown>(Doc, state.doc, { none: () => ({ state }), some: doc => ({ state: { ...state, ...then(doc) as object } }) });
    expect((run(some(doc => ({ doc: { ...doc, lines: c.map(Line, Line, doc.lines, each => ({ ...each, count: 0 })) } }))).doc as any).lines).toStrictEqual([{ item: "a", count: 0 }, { item: "b", count: 0 }]);
    expect(run(some(doc => ({ line: c.fold(Line, Line, doc.lines, line, (sum, each) => ({ ...sum, count: c.arithmetic("add", sum.count, each.count) })) }))).line).toStrictEqual({ item: "a", count: 4 });
    expect(run(some(doc => ({ line: { ...doc.lines.$at(0), count: 9 } }))).line).toStrictEqual({ item: "a", count: 9 });
    expect(run(state => c.matchValue<typeof Doc, unknown>(Doc, state.doc, { none: () => ({ state }), some: doc => ({ state: { ...state, line: { ...doc.lines.$at(state.at as never), count: 9 } } }) })).line).toStrictEqual({ item: "b", count: 9 });
  });

  it("is refused where the value has no fixed fields, and names no field once written", () => {
    const some = (then: (doc: any) => unknown) => () => run(state => c.matchValue<typeof Doc, unknown>(Doc, state.doc, { none: () => ({ state }), some: doc => ({ state: { ...state, line: then(doc) } }) }));
    expect(some(doc => ({ ...doc.sum }))).toThrow("matchValue spreads some.sum, but it is a sum, whose fields depend on the case: a spread brings only the fields an object declares, so write out what it should hold");
    expect(some(doc => ({ ...doc.lines }))).toThrow("matchValue spreads some.lines, but it is a list");
    expect(some(doc => ({ ...doc.lines.$at(0).item }))).toThrow("matchValue spreads some.lines[0].item, but it is not an object");
    expect(() => run(state => ({ state: c.bind(Doc, state.doc, doc => ({ ...doc })) }))).toThrow("bind spreads the value it binds, which is a sum or not an object");
    let kept: object = {};
    run(state => ({ state: { ...state, line: c.matchValue(Doc, state.doc, { none: () => state.line, some: doc => { kept = doc.lines; return doc.line; } }) } }));
    expect(Object.keys(kept)).toStrictEqual([]);
  });
});
