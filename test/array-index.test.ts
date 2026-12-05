import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";
import { pathsRead, describeRule } from "../src/rule.js";
import { proveMachineWithLean } from "../src/lean-machine.js";

const Step = c.object({ name: c.enum(["a", "b"] as const), done: c.boolean() });
const State = c.object({ steps: c.array(Step).max(3), i: c.int().min(0).max(3) });
type S = c.Infer<typeof State>;
const step = (name: "a" | "b", done: boolean) => ({ name, done });
const starts = [
  { steps: [step("a", true), step("b", true), step("a", false)], i: 0 },
  { steps: [step("a", true)], i: 0 },
  { steps: [step("a", true), step("b", false)], i: 1 },
  { steps: [step("a", true)], i: 3 },
];
const Command = c.enum(["advance"] as const);

// Advance past a step once it is done: written with the position the state holds, and written with one branch per index.
const indexed = c.machine("indexed", {
  state: State, command: Command, initial: starts,
  update: state => ({ state: { steps: state.steps, i: c.choose(state.steps.$at(state.i).done.$eq(true), c.choose(state.i.$lt(3), state.i.$plus(1), state.i), state.i) } }),
});
const branched = c.machine("branched", {
  state: State, command: Command, initial: starts,
  update: state => {
    const next = (at: number) => c.choose((state.steps as never as Record<number, c.TermOf<c.Infer<typeof Step>>>)[at]!.done.$eq(true), c.choose(state.i.$lt(3), state.i.$plus(1), state.i), state.i);
    return { state: { steps: state.steps, i: c.choose(state.i.$eq(0), next(0), c.choose(state.i.$eq(1), next(1), c.choose(state.i.$eq(2), next(2), state.i))) } };
  },
});

const current = {
  indexed: c.invariant<S>("current step is done", state => state.steps.$at(state.i).done.$eq(true)),
  branched: c.invariant<S>("current step is done", state => {
    const at = (k: number) => state.i.$ne(k).$or((state.steps as never as Record<number, c.TermOf<c.Infer<typeof Step>>>)[k]!.done.$eq(true));
    return at(0).$and(at(1)).$and(at(2));
  }),
};
const specs = (invariants: readonly (keyof typeof current)[] | "none") => ({
  indexed: v.specifyMachine(indexed, { invariants: invariants === "none" ? [] : invariants.map(name => current[name === "branched" ? "indexed" : name]) }),
  branched: v.specifyMachine(branched, { invariants: invariants === "none" ? [] : invariants.map(name => current[name === "indexed" ? "branched" : name]) }),
});
const shape = (result: unknown) => {
  const found = result as { status: string; states?: number; counterexample?: { commands: unknown[]; start: unknown; reason: string } };
  return { status: found.status, states: found.states, commands: found.counterexample?.commands, start: found.counterexample?.start };
};

describe("an array indexed by a value of the state", () => {
  it("fails today to build with the index operator, naming the way to write it", () => {
    expect(() => c.machine("operator", { state: State, command: Command, initial: starts,
      update: state => ({ state: { steps: state.steps, i: c.choose((state.steps as never as Record<string, c.TermOf<boolean>>)[state.i as never]!.$eq(true), 1, 0) } }) })).toThrow("$at(index)");
  });
  it("reads the element, the same as a constant index does, and an index outside the list as absent", () => {
    const run = (given: unknown) => (c.runMachine(indexed, given as never, "advance").state as S).i;
    expect(run(starts[0])).toBe(1);
    expect(run(starts[2])).toBe(1);
    expect(run({ ...starts[0], i: 2 })).toBe(2);
    expect(run({ steps: [step("a", false)], i: 3 })).toBe(3);
  });
  it("is checked to the same answer as the machine written with one branch per index", () => {
    const written = specs("none");
    expect(shape(v.checkMachine(written.indexed))).toStrictEqual(shape(v.checkMachine(written.branched)));
    expect(v.checkMachine(written.indexed)).toMatchObject({ status: "held" });
    const kept = specs(["indexed"]);
    const [a, b] = [v.checkMachine(kept.indexed), v.checkMachine(kept.branched)];
    expect(a).toMatchObject({ status: "broken" });
    expect(shape(a)).toStrictEqual(shape(b));
  });
  it("agrees with the same machine written per index in every state it reaches", () => {
    for (const start of starts) for (const at of [0, 1, 2, 3]) {
      const given = { ...start, i: at };
      expect(c.runMachine(indexed, given as never, "advance").state).toStrictEqual(c.runMachine(branched, given as never, "advance").state);
    }
  });
  it("answers the failure a value out of range gives, not an exception while building", async () => {
    const State2 = c.object({ list: c.array(c.boolean()).max(2), i: c.int().min(0).max(2), flag: c.boolean() });
    const copying = c.machine("copy", { state: State2, command: Command, initial: [{ list: [true], i: 0, flag: false }],
      update: state => ({ state: { list: state.list, i: c.choose(state.i.$lt(2), state.i.$plus(1), state.i), flag: state.list.$at(state.i) } }) });
    expect(() => c.runMachine(copying, { list: [true], i: 0, flag: false }, "advance")).not.toThrow();
    expect(() => c.runMachine(copying, { list: [true], i: 1, flag: false }, "advance")).toThrow("Expected a boolean");
    const constant = c.machine("constant", { state: State2, command: Command, initial: [{ list: [true], i: 0, flag: false }],
      update: state => ({ state: { list: state.list, i: state.i, flag: (state.list as never as Record<number, c.TermOf<boolean>>)[1]! } }) });
    expect(() => c.runMachine(constant, { list: [true], i: 0, flag: false }, "advance")).toThrow("Expected a boolean");
    const result = v.checkMachine(v.specifyMachine(copying, { invariants: [] }));
    expect(result).toMatchObject({ status: "broken" });
    expect((result as { counterexample: { reason: string } }).counterexample.reason).toContain("Expected a boolean");
    // TLC cannot select past the end of a sequence: an evaluation error, which is undetermined and never a different answer.
    expect((await v.checkMachineTla(v.specifyMachine(copying, { invariants: [] }))).status).toBe("undetermined");
  });
  it("is translated to TLA+, which agrees", async () => {
    const written = specs("none");
    expect(await v.checkMachineTla(written.indexed)).toMatchObject({ status: "held" });
    const kept = specs(["indexed"]);
    const tla = await v.checkMachineTla(kept.indexed);
    expect(tla).toMatchObject({ status: "broken" });
  });
});

describe("what the back ends do with an index", () => {
  it("the TLA+ proof engine proves what holds and a Lean proof names the construct it does not read", async () => {
    const written = specs("none");
    const proof = await v.proveMachine(written.indexed);
    const plain = c.machine("plain", { state: State, command: Command, initial: starts, update: state => ({ state: { steps: state.steps, i: c.choose(state.i.$lt(3), state.i.$plus(1), state.i) } }) });
    const control = await v.proveMachine(v.specifyMachine(plain, { invariants: [] }));
    expect(JSON.stringify([proof.status, proof.obligations.map(item => item.reason)])).toBe(JSON.stringify([control.status, control.obligations.map(item => item.reason)]));
    const lean = await proveMachineWithLean(written.indexed);
    expect(lean.status).toBe("undetermined");
    expect(JSON.stringify(lean)).toContain("picked by an index");
    expect(JSON.stringify(proof)).not.toContain("broken");
  }, 60_000);
});

describe("what an indexed term reads", () => {
  it("names the list and the index it reads, so an analysis that asks what a law reads is not told less", () => {
    const rule = c.invariant<S>("current", state => state.steps.$at(state.i).done.$eq(true)).holds as never;
    expect(pathsRead(rule)).toStrictEqual([["steps"], ["i"]]);
    expect(describeRule(rule)).toBe("$.steps[$.i].done == true");
  });
});

describe("an index the translation must not misread", () => {
  it("is registered by invariant(), declared before any machine", () => {
    const law = c.invariant<S>("early", state => state.steps.$at(state.i).done.$eq(true));
    expect((law.holds as { kind: string }).kind).toBe("compare");
  });
  it("is refused by TLA+ where the index may be left out, and guarded to whole numbers", async () => {
    const Maybe = c.object({ steps: c.array(c.boolean()).max(2), i: c.int().min(0).max(1).optional() });
    const machine = c.machine("maybe", { state: Maybe, command: Command, initial: [{ steps: [true], i: 0 }], update: state => ({ state: { steps: state.steps, i: state.i } }) as never });
    const spec = v.specifyMachine(machine as never, { invariants: [c.invariant<c.Infer<typeof Maybe>>("done", state => state.steps.$at(state.i as never).$eq(true))] });
    const result = await v.checkMachineTla(spec);
    expect(result.status).toBe("undetermined");
    expect(JSON.stringify(result)).toContain("index that is always present");
  });
});

describe("an indexed comparison in the analyses of a behavior", () => {
  it("is classed runtime only by report.ensures instead of throwing from the form of a difference", async () => {
    c.invariant<S>("registers $at", state => state.steps.$at(state.i).done.$eq(true));
    const behavior = c.behavior("indexed", {
      input: c.variants("kind", { go: c.object({ i: c.int().min(0).max(1) }) }),
      result: c.variants("kind", { done: c.object({ xs: c.array(c.int().min(0).max(5)).max(2) }) }),
      effects: c.variants("kind", {}),
      ensures: (clause: any) => [clause.always("small", (input: any, value: any) => value.xs.$at(input.i).$lt(3))],
    } as never);
    const specification = c.spec("indexed", { examples: c.examples(behavior as never, {} as never) } as never);
    const report = await c.check(specification as never) as { ensures: { rules: { classification: string }[] } };
    expect(report.ensures.rules.map(rule => rule.classification)).toStrictEqual(["runtime only"]);
  });
});
