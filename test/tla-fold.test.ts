import { describe, expect, it } from "vitest";
import * as c from "../src/index.js";
import * as v from "../src/verification.js";

// `fold` in a machine update is written as a recursive operator inside a LET (`LET RECURSIVE F(_, _) …`), so that the body reads whatever
// names are in scope where the fold stands. Every test here checks the machine twice, in TypeScript and through the translation.
const Item = c.int().min(0).max(2);
const State = c.object({ xs: c.array(Item).max(3), base: c.int().min(0).max(3), total: c.int().min(-6).max(12), seen: c.boolean() });
type S = c.Infer<typeof State>;
type Term = { $lte(other: unknown): never; $eq(other: unknown): never };
const starts = [{ xs: [], base: 0, total: 0, seen: false }, { xs: [1, 2], base: 1, total: 0, seen: false }, { xs: [2, 0, 1], base: 3, total: 0, seen: false }];

const machineWith = (name: string, total: (state: never) => unknown, seen?: (state: never) => unknown) =>
  c.machine(name, { state: State, command: c.boolean(), initial: starts,
    update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs, base: (state as { base: unknown }).base, total: total(state), seen: seen === undefined ? false : seen(state) } })) as never });
const sum = (accumulator: unknown, element: unknown) => c.arithmetic("add", accumulator as never, element as never);
const folded = (state: never, step: (accumulator: never, element: never) => unknown, seed: unknown = 0) =>
  c.fold(Item, c.int(), (state as { xs: never }).xs, seed as never, step as never);

const agree = async (spec: ReturnType<typeof v.specifyMachine>, status: "held" | "broken") => {
  expect(v.checkMachine(spec)).toMatchObject({ status });
  const report = await v.checkMachineTla(spec);
  expect(report, report.reason).toMatchObject({ status });
  return report;
};

describe("fold in a machine update", { timeout: 60_000 }, () => {
  it("sums the elements of an array of the state, and finds a state where the sum is too big", async () => {
    const machine = machineWith("sum", state => folded(state, sum));
    const small = (limit: number) => v.specifyMachine(machine, { invariants: [c.invariant<S>(`total at most ${limit}`, state => (state.total as unknown as Term).$lte(limit))] });
    const report = await agree(small(2), "broken");
    expect(report.module?.source).toContain("LET RECURSIVE");
    expect(report.validation).toMatchObject({ status: "validated" });
    await agree(small(3), "held");
  });
  it("reads the elements in order: a step that is not commutative gives the same value in TypeScript and in TLA+", async () => {
    // ((0 * 2 + 2) * 2 + 0) * 2 + 1 = 9 for <<2, 0, 1>> and 4 for <<1, 2>>; read from the end they would be 6 and 5.
    const machine = machineWith("positional", state => folded(state, (acc, x) => sum(c.arithmetic("multiply", acc as never, 2 as never), x)));
    const spec = (limit: number) => v.specifyMachine(machine, { invariants: [c.invariant<S>(`total at most ${limit}`, state => (state.total as unknown as Term).$lte(limit))] });
    await agree(spec(8), "broken");
    await agree(spec(9), "held");
  });
  it("chooses inside a step: the greatest element", async () => {
    const machine = machineWith("greatest", state => folded(state, (acc, x) => c.choose((x as never as { $gt(o: unknown): never }).$gt(acc), x, acc)));
    const spec = (limit: number) => v.specifyMachine(machine, { invariants: [c.invariant<S>(`total at most ${limit}`, state => (state.total as unknown as Term).$lte(limit))] });
    await agree(spec(1), "broken");
    await agree(spec(2), "held");
  });
  it("starts from a field of the state and from a literal other than zero", async () => {
    const machine = machineWith("seeded", state => folded(state, sum, (state as unknown as { base: unknown }).base));
    const seeded = (limit: number) => v.specifyMachine(machine, { invariants: [c.invariant<S>(`total at most ${limit}`, state => (state.total as unknown as Term).$lte(limit))] });
    await agree(seeded(5), "broken");
    await agree(seeded(6), "held");
    const negative = machineWith("negative seed", state => folded(state, sum, -5));
    const above = (limit: number) => v.specifyMachine(negative, { invariants: [c.invariant<S>(`total at least ${limit}`,
      state => (state.total as unknown as { $lt(o: unknown): { $not(): never } }).$lt(limit).$not())] });
    await agree(above(-4), "broken");
    await agree(above(-5), "held");
  });
  it("folds a boolean: whether any element is 2", async () => {
    const machine = machineWith("any two", () => 0, state => c.fold(Item, c.boolean(), (state as { xs: never }).xs, false as never,
      ((seen: never, x: never) => c.choose((x as unknown as Term).$eq(2), true, seen)) as never));
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<S>("never seen", state => (state.seen as unknown as Term).$eq(false))] });
    await agree(spec, "broken");
  });
  it("reads the names around it: a fold inside a bind", async () => {
    const machine = c.machine("inside a bind", { state: State, command: c.boolean(), initial: starts,
      update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs,
        base: (state as { base: unknown }).base,
        total: c.bind(State.shape.base, (state as { base: never }).base, base => c.fold(Item, c.int(), (state as { xs: never }).xs, base as never, sum as never)),
        seen: false } })) as never });
    const spec = (limit: number) => v.specifyMachine(machine, { invariants: [c.invariant<S>(`total at most ${limit}`, state => (state.total as unknown as Term).$lte(limit))] });
    await agree(spec(5), "broken");
    await agree(spec(6), "held");
  });
  const withAccumulator = (name: string, schema: ReturnType<typeof c.int>, xs: number[][], step = sum) =>
    c.machine(name, { state: State, command: c.boolean(), initial: xs.map(list => ({ xs: list, base: 0, total: 0, seen: false })),
      update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs, base: 0, total: c.fold(Item, schema, (state as { xs: never }).xs, 0 as never, step as never), seen: false } })) as never });
  it("holds a fold whose accumulator has a range the steps stay in", async () => {
    const machine = withAccumulator("ranged accumulator", c.int().min(0).max(100), [[], [1, 2], [2, 0, 1]]);
    await agree(v.specifyMachine(machine), "held");
  });
  it("reports a step that leaves the range as TypeScript refuses it, though the last total would fit: undetermined, never held", async () => {
    // The steps go 2, 4, 6 against a range of 0 to 5: TypeScript refuses at the third. A translation that checked only the final value would
    // accept a sum of 6 under a limit of 6, and one that skipped the check would call this held.
    const machine = withAccumulator("leaves the range", c.int().min(0).max(5), [[2, 2, 2]]);
    const spec = v.specifyMachine(machine);
    expect(v.checkMachine(spec).status).toBe("broken");
    const report = await v.checkMachineTla(spec);
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("could not be validated");
  });
  it("meets a step the next step ignores: the range is checked on every value the operator is handed", async () => {
    // The step answers the element and never reads the accumulator, so a lazily evaluated argument would never be forced; 2 is out of 0..1 and the last step answers 0.
    const machine = withAccumulator("ignored step", c.int().min(0).max(1), [[1, 2, 0]], (_accumulator, element) => element as never);
    const spec = v.specifyMachine(machine);
    expect(v.checkMachine(spec).status).toBe("broken");
    const report = await v.checkMachineTla(spec);
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("could not be validated");
  });
  it("checks the seed against the range too", async () => {
    const machine = c.machine("seed out of range", { state: State, command: c.boolean(), initial: [{ xs: [1], base: 0, total: 0, seen: false }],
      update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs, base: 0, total: c.fold(Item, c.int().min(0).max(5), (state as { xs: never }).xs, 7 as never, sum as never), seen: false } })) as never });
    const spec = v.specifyMachine(machine);
    expect(v.checkMachine(spec).status).toBe("broken");
    const report = await v.checkMachineTla(spec);
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("could not be validated");
  });
  it("checks the invariant of a boolean accumulator", async () => {
    const Never = c.boolean().refine(v => (v as unknown as { $eq(o: unknown): never }).$eq(false));
    const machine = (elements: number[]) => c.machine("boolean accumulator", { state: State, command: c.boolean(), initial: [{ xs: elements, base: 0, total: 0, seen: false }],
      update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs, base: 0, total: 0, seen: c.fold(Item, Never, (state as { xs: never }).xs, false as never,
        ((_accumulator: unknown, element: unknown) => c.choose((element as { $eq(o: unknown): never }).$eq(2), true, false)) as never) } })) as never });
    await agree(v.specifyMachine(machine([0, 1])), "held");
    const refused = v.specifyMachine(machine([0, 2]));
    expect(v.checkMachine(refused).status).toBe("broken");
    const report = await v.checkMachineTla(refused);
    expect(report.status, report.reason).toBe("undetermined");
    expect(report.reason).toContain("could not be validated");
  });
  it("is read by the interleaving check too", async () => {
    const machine = machineWith("interleaved", state => folded(state, sum));
    const spec = v.specifyMachine(machine, { invariants: [c.invariant<S>("total at most 3", state => (state.total as unknown as Term).$lte(3))] });
    const report = await v.checkInterleavingsTla(spec, { copies: [true, false] } as never);
    expect(report.status).toBe("held");
    expect(report.module?.source).toContain("LET RECURSIVE");
  });
  it("is left out of the inductive proof, which TLAPS cannot do for a recursive operator", async () => {
    const machine = machineWith("proved", state => folded(state, sum));
    const proof = await v.proveMachine(v.specifyMachine(machine));
    expect(proof.status).toBe("undetermined");
    expect(proof.reason).toContain("Recursive operators not supported by TLAPS");
  });
  it("refuses a fold over something that is not a field of the state", async () => {
    const machine = c.machine("literal list", { state: State, command: c.boolean(), initial: starts,
      update: ((state: never) => ({ state: { xs: (state as { xs: unknown }).xs, base: 0, total: c.fold(Item, c.int(), [1, 2] as never, 0 as never, sum as never), seen: false } })) as never });
    const report = await v.checkMachineTla(v.specifyMachine(machine));
    expect(report.status).toBe("undetermined");
    expect(report.reason).toContain("fold element and accumulator schema validation");
  });
});
